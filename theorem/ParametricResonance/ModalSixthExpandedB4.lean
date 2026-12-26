import theorem.ParametricResonance.ModalSixthConjugates
import theorem.Dynamics.PolyIdentityField

/-! # Block cores at sixth order: part 4 of the pump `b₆` as an expanded sum of path words

`ModalSixthOrder.resB6` states the sixth-order pump `b₆` of a block core in resolvent form
as the pair projection `(X c₅(m))_q` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand
sides, each split into the critical rows (`X_{qp} c₅(m)_p`, `X_{qq} c₅(m)_q`) and the stable
row (`X_{q·} c₅(m)_y`). This file is part 4 of that expansion (4809 monomials): each group
is one polynomial in the critical entries `X_ab` (`X = C, A₊, A₋`), the critical unit `(jν)⁻¹`
and the path words `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`,
`ModalFourthOrder.pathW`) through at most five resolvents `R(m) = (jmν − A_s)⁻¹`.

* `resB6x4a`, `resB6x4b`, `resB6x4c`, `resB6x4d`, `resB6x4e`, `resB6x4f`: the groups of monomials
  (definitions).
* `resB6x4a_eq`, `resB6x4b_eq`, `resB6x4c_eq`, `resB6x4d_eq`, `resB6x4e_eq`, `resB6x4f_eq`: each
  group is the sum of its contributions (proof: the harmonics in resolvent form,
  the conjugated harmonics `ModalSixthConjugates.cjS_…`, the solve by parts, distribution of
  `mulVec` and `dotProduct`, and `ring`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal
  matrices `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`b₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); symbolic evaluation of the harmonic
recursion with non-commuting path words (checked numerically outside the library against a direct
recursion, `|Y| = 3`, random real harmonic data; proved here by `ring`);
`ModalSixthOrder.resB6`, `ModalSixthConjugates.solveR_p1`, `ModalThirdOrder.mulVec_elim`
(`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalSixthConjugates.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`).

Results.
* `resB6x4a`, `resB6x4b`, `resB6x4c`, `resB6x4d`, `resB6x4e`, `resB6x4f` — groups of monomials of
  `b₆` (definitions).
* `resB6x4a_eq`, `resB6x4b_eq`, `resB6x4c_eq`, `resB6x4d_eq`, `resB6x4e_eq`, `resB6x4f_eq` — each
  group is the sum of its contributions.

Corrections.
None: an expansion of `ModalSixthOrder.resB6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedB4

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (pathW resA4 resB4)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthHarmonics (resC4m5 resC4p5)
open ModalSixthOrder
open ModalSixthConjugates

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (382 + 382): the contributions listed in
`resB6x4a_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C iq ip * P ip iq * P iq ip * M ip ip ^ (3 : ℕ) / 768 - 3 * C iq ip *
    P ip iq * P iq ip * M iq iq ^ (3 : ℕ) / 256 + C ip ip * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    M iq ip / 512 - 7 * C ip ip * P ip iq * P iq ip * M iq ip * M iq iq ^ (2 : ℕ) / 512 + C ip iq *
    P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * M iq ip / 1152 + C ip iq * P ip ip * P iq ip * M ip iq *
    M iq ip ^ (2 : ℕ) / 72 + 11 * C ip iq * P ip ip * P iq ip * M iq ip * M iq iq ^ (2 : ℕ) / 2304 +
    C ip iq * P ip iq * P iq ip * M ip ip * M iq ip ^ (2 : ℕ) / 256 + 7 * C ip iq * P ip iq *
    P iq ip * M iq ip ^ (2 : ℕ) * M iq iq / 256 + 5 * C iq ip * P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * M ip iq / 2304 + 23 * C iq ip * P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    M iq ip / 2304 - C iq ip * P ip ip * P iq ip * M ip iq * M iq iq ^ (2 : ℕ) / 144 - C iq ip *
    P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq iq / 256 + 3 * C iq ip * P ip iq * P iq ip *
    M ip ip * M iq iq ^ (2 : ℕ) / 256 - C iq iq * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    M iq ip / 512 + 7 * C iq iq * P ip iq * P iq ip * M iq ip * M iq iq ^ (2 : ℕ) / 512 + 91 *
    C ip ip * P ip ip * P iq ip * M ip ip * M ip iq * M iq ip / 13824 - C ip ip * P ip ip *
    P iq ip * M ip iq * M iq ip * M iq iq / 216 + 3 * C ip ip * P ip iq * P iq ip * M ip ip *
    M iq ip * M iq iq / 256 + 5 * C ip iq * P ip ip * P iq ip * M ip ip * M iq ip * M iq iq / 2304 +
    11 * C iq ip * P ip ip * P iq ip * M ip ip * M ip iq * M iq iq / 2304 + C iq ip * P ip iq *
    P iq ip * M ip ip * M ip iq * M iq ip / 144 + 19 * C iq ip * P ip iq * P iq ip * M ip iq *
    M iq ip * M iq iq / 1152 - 91 * C iq iq * P ip ip * P iq ip * M ip ip * M ip iq *
    M iq ip / 13824 + C iq iq * P ip ip * P iq ip * M ip iq * M iq ip * M iq iq / 216 - 3 *
    C iq iq * P ip iq * P iq ip * M ip ip * M iq ip * M iq iq / 256) + ci ν ^ (4 : ℕ) * (P iq ip *
    M ip ip ^ (3 : ℕ) * path1 R (-5) (rowS P 0) (colS C 0) / 192 - C ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) * path1 R (-5) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-5) (rowS P 0) (colS M 1) / 64 + C iq ip * P iq ip *
    M iq iq ^ (2 : ℕ) * path1 R (-5) (rowS P 0) (colS M 1) / 32 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 0) / 192 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS M 0) / 192 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-5) (rowS C 0) (colS M 0) / 192 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) / 192 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS C 0) / 192 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS M 0) (colS C 0) / 192 + P ip iq * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-5) (rowS C 1) (colS M 0) / 128 + P ip iq * P iq ip *
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS M 1) (colS C 0) / 128 - P ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS M 1) / 128 - P ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS C 1) / 128 - 3 * P ip iq * P iq ip *
    M iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) / 128 - 3 * P ip iq * P iq ip *
    M iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 1) (colS C 0) / 128 + P iq ip * M ip ip ^ (2 : ℕ) *
    M iq ip * path1 R (-5) (rowS P 0) (colS C 1) / 128 - P iq ip * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 0) (colS C 1) / 128 - 3 * P iq ip * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-5) (rowS P 0) (colS C 1) / 128 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 - C ip ip * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 864 - C ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 128 - C ip ip * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 256 + C ip ip * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 256 - 3 * C ip ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 128 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 256 + C ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 + C ip iq * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 192 + C ip iq * P ip ip * P iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 192 + C ip iq * P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 384 - C ip iq * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 72 - 5 * C ip iq * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 1152 + C ip iq * P ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 192 + C ip iq * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 128 - 3 * C ip iq * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 128 - C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 - 3 * C ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 - C iq ip * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 192 - C iq ip * P ip ip * P iq ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 288 + C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 192 - C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R (-3) (rowS M 0) (colS M 0) / 96 - C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 96 + C iq ip * P ip ip * P iq ip * M iq iq *
    path1 R (-3) (rowS M 0) (colS M 1) / 288 + C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 384 + C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 192 - C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 128 + C iq ip * P ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 192 - C iq ip * P ip iq * P iq ip * M ip iq *
    path1 R (-3) (rowS M 1) (colS M 0) / 64 - C iq ip * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 128 - 5 * C iq ip * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 1152 + C iq ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 128 - C iq ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 64 + C iq ip * P ip iq * P iq ip * M iq iq *
    path1 R (-3) (rowS M 1) (colS M 1) / 128 - 3 * C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 - C iq ip * P iq ip * M ip ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 - 7 * C iq ip * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) / 128 + C iq ip * P iq ip * M ip iq * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 + C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 + C iq iq * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 864 + C iq iq * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 128 + C iq iq * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 256 - C iq iq * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 256 + 3 * C iq iq * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 128 + C iq iq * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 + C iq iq * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 256 - C iq iq * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 - 5 * P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 1152 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 96 - 5 * P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 1152 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 96 - 5 * P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 1152 + P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 1) / 96 - 5 * P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 1152 + P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS C 1) / 96 + P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 96 - 5 * P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 0) / 1152 - P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 72 + P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 96 - 5 * P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS C 0) / 1152 - P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 72 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 72 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 72 - P ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS C 0) (colS M 1) / 72 - P ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-3) (rowS M 0) (colS C 1) / 72 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 128 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 128 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS C 1) (colS M 1) / 64 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 128 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 128 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS C 1) / 64 + P ip iq * P iq ip * M ip ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 64 + P ip iq * P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 64 - P ip iq * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 - P ip iq * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS C 1) (colS M 0) / 128 - P ip iq * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 128 - P ip iq * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS C 0) / 128 + P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 - 3 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) / 128 - 3 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS C 1) (colS M 1) / 128 + P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64 - 3 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) / 128 - 3 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-3) (rowS M 1) (colS C 1) / 128 + 7 * P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS C 0) / 1152 + P iq ip * M ip ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS C 1) / 64 - P iq ip * M ip iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS C 0) / 72) + ci ν ^ (3 : ℕ) * (-P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 32 + C ip ip * P ip iq * P iq ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 64 + C ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-5) (rowS P 0) (colS M 0) / 32 + C ip ip * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 - C ip iq *
    P ip ip * P iq ip * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 96 + C ip iq *
    P iq ip * M iq ip ^ (2 : ℕ) * pathSq R (-5) (rowS P 0) (colS M 1) / 16 + C ip iq * P iq ip *
    M iq ip * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 + C iq ip *
    P ip ip * P iq ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 1) / 48 - C iq ip *
    P ip iq * P iq ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 96 + C iq ip *
    P ip iq * P iq ip * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 1) / 32 + C iq ip *
    P iq ip * M ip iq * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 - C iq ip *
    P iq ip * M iq iq ^ (2 : ℕ) * pathSq R (-5) (rowS P 0) (colS M 1) / 16 - C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 32 + C iq ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-5) (rowS P 0) (colS M 0) / 32 +
    C iq ip * P iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 - C iq iq * P ip iq * P iq ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 64 - C iq iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 - P ip ip *
    P iq ip * M ip ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 96 - P ip ip *
    P iq ip * M ip ip * path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 48 - P ip ip *
    P iq ip * M ip ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 96 - P ip ip *
    P iq ip * M ip ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 96 - P ip ip * P iq ip *
    M ip ip * path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 48 - P ip ip * P iq ip *
    M ip ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 0) / 48 - P ip ip * P iq ip *
    M ip iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 48 - P ip ip * P iq ip *
    M ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 48 - P ip ip * P iq ip *
    M ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 48 + P ip ip * P iq ip * M iq ip *
    path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 144 + P ip ip * P iq ip * M iq ip *
    path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 144 + P ip ip * P iq ip * M iq ip *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) / 144 - P ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 0) / 48 - P ip ip *
    P iq ip * path1 R (-5) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 0) / 96 -
    P ip ip * P iq ip * path1 R (-5) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 48 + P ip ip * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 1) / 144 - P ip ip *
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 0) (colS M 0) / 48 - P ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS C 0) / 96 -
    P ip ip * P iq ip * path1 R (-3) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 48 + P ip ip * P iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 144 - P ip iq * P iq ip *
    M ip ip * path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 32 - P ip iq * P iq ip *
    M ip ip * path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 32 - P ip iq * P iq ip *
    M ip ip * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 0) / 32 + P ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS C 0) (colS M 1) / 64 + P ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS C 1) / 64 - P ip iq * P iq ip * M iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 64 + P ip iq * P iq ip * M iq ip *
    path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 64 - P ip iq * P iq ip * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 64 - P ip iq * P iq ip * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 64 + P ip iq * P iq ip * M iq ip *
    path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 64 + P ip iq * P iq ip * M iq ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) / 64 - P ip iq * P iq ip * M iq iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 32 - P ip iq * P iq ip * M iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 32 - P ip iq * P iq ip * M iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 32 - P ip iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 0) / 32 + P ip iq *
    P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 1) / 64 -
    P ip iq * P iq ip * path1 R (-5) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - P ip iq * P iq ip *
    path1 R (-5) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 0) / 32 - P ip iq *
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 0) / 32 - P ip iq *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 0) / 64 +
    P ip iq * P iq ip * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 1) / 64 -
    P ip iq * P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS M 1) (colS C 1) / 32 - P iq ip * M ip ip * M iq ip *
    path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 16 - P iq ip * M ip ip * M iq ip *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 - P iq ip *
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 -
    P iq ip * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 - P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-5) (rowS P 0) (colS M 0) / 32 - P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 - P iq ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS C 0) / 96 -
    P iq ip * M ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS C 0) / 48 - P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 - P iq ip *
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS C 1) / 32 +
    P iq ip * M ip iq * M iq ip ^ (2 : ℕ) * pathSq R (-5) (rowS P 0) (colS C 1) / 64 + P iq ip *
    M ip iq * M iq ip * path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 64 + P iq ip *
    M ip iq * M iq ip * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 64 + P iq ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 0) / 64 +
    P iq ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-5) (rowS P 0) (colS M 0) / 64 -
    P iq ip * M ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS C 0) / 48 + P iq ip * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-5) (rowS P 0) (colS C 1) / 32 + P iq ip * M iq ip * M iq iq *
    path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip * M iq ip * M iq iq *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 + P iq ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-5) (rowS P 0) (colS M 0) / 64 +
    P iq ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 - P iq ip * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 + P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-5) (rowS P 0) (colS M 0) / 64 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 0) (colS C 1) / 64 +
    P iq ip * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    path1 R (-5) (rowS P 0) (colS C 0) / 144 + P iq ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-5) (rowS P 0) (colS M 1) / 16 + P iq ip *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-5) (rowS P 0) (colS C 1) / 64 +
    P iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 + P iq ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS C 1) / 32 + C ip ip *
    P ip ip * P iq ip * M ip ip * pathSq R (-1) (rowS M 0) (colS M 0) / 96 + C ip ip * P ip ip *
    P iq ip * M ip ip * pathSq R (-3) (rowS M 0) (colS M 0) / 48 + C ip ip * P ip ip * P iq ip *
    M ip iq * pathSq R (-1) (rowS M 1) (colS M 0) / 48 + C ip ip * P ip iq * P iq ip * M ip ip *
    pathSq R (-3) (rowS M 1) (colS M 0) / 32 + C ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 64 - C ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 64 + C ip ip * P ip iq * P iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-5) (rowS P 0) (colS M 1) / 16 - C ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 1) / 16 + C ip iq * P ip ip * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 0) / 48 + C ip iq * P ip ip * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 96 + C ip iq * P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 0) / 32 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-5) (rowS P 0) (colS M 0) / 32 + C ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 0) / 32 + C iq ip * P ip ip * P iq ip * M ip ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 48 - C iq ip * P ip ip * P iq ip * M iq iq *
    pathSq R (-3) (rowS M 0) (colS M 1) / 48 + C iq ip * P ip iq * P iq ip * M ip ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 32 + C iq ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 96 - C iq ip * P ip iq * P iq ip * M iq iq *
    pathSq R (-3) (rowS M 1) (colS M 1) / 32 + C iq ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-5) (rowS P 0) (colS M 0) / 32 + C iq ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 0) (colS M 1) / 32 - C iq ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 0) / 32 - C iq iq * P ip ip * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 144 - C iq iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 0) (colS M 0) / 64 + P ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 96 + P ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 96 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS C 0) (colS M 0) / 96 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 48 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS M 0) (colS C 0) / 96 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 48 + P ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-5) (rowS C 0) (colS M 1) / 48 + P ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS M 0) (colS C 1) / 48 + P ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS C 1) (colS M 0) / 64 + P ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS M 1) (colS C 0) / 64 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS C 1) (colS M 1) / 32 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-5) (rowS C 1) (colS M 1) / 32 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 32 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS M 1) (colS C 1) / 32 + P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 0) (colS C 0) / 96 + P iq ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS C 0) / 48) + ci ν ^ (2 : ℕ) * (-C iq ip * P iq ip *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 8 + P ip ip *
    P iq ip * pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 24 + P ip ip * P iq ip * pathW (rowS M 0) [R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 24 + P ip ip * P iq ip * pathW (rowS M 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 24 + P ip ip * P iq ip *
    pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 24 + P ip iq *
    P iq ip * pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 16 + P ip iq * P iq ip * pathW (rowS M 1) [R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 16 + P ip iq * P iq ip * pathW (rowS M 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 16 + P ip iq * P iq ip *
    pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 + P iq ip *
    M ip ip * pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 8 +
    P iq ip * M ip ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 8 + P iq ip * M ip ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 16 + P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 16 +
    P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-5) (-5) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 +
    P iq ip * path1 R (-5) (rowS P 0) (colS C 0) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 + P iq ip *
    path1 R (-5) (rowS P 0) (colS C 1) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 +
    P iq ip * path1 R (-5) (rowS P 0) (colS M 0) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 + P iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 +
    P iq ip * path1 R (-5) (rowS P 0) (colS M 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + P iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-5) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + P iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 -
    C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 24 - C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 24 - C ip ip * P ip iq * P iq ip * pathW (rowS M 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 - C ip ip * P ip iq * P iq ip * pathW (rowS M 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 16 - C ip ip * P iq ip * M ip ip *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 8 - C ip ip * P iq ip *
    M ip ip * pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 8 - C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-5) (rowS P 0) (colS M 0) / 16 -
    C ip ip * P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-5) (rowS P 0) (colS M 1) / 8 - C ip ip * P iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip *
    P iq ip * path1 R (-5) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 -
    C ip iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 8 - C ip iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 0) / 8 - C iq ip * P iq ip * M ip ip * pathW (rowS P 0) [R (-5),
    M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 - C iq ip * P iq ip * M ip ip * pathW (rowS P 0)
    [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 8 + C iq ip * P iq ip * M iq iq *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 + C iq ip * P iq ip *
    M iq iq * pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P ip ip *
    P iq ip * M iq ip * pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 24 -
    P ip ip * P iq ip * M iq ip * pathW (rowS C 0) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 24 - P ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 24 - P ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 24 - P ip ip * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 24 - P ip ip * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 24 - P ip ip * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 24 - P ip ip *
    P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 24 - P ip iq *
    P iq ip * M iq ip * pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 16 -
    P ip iq * P iq ip * M iq ip * pathW (rowS C 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 16 - P ip iq * P iq ip * M iq ip * pathW (rowS M 1) [R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 16 - P ip iq * P iq ip * M iq ip * pathW (rowS M 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 16 - P ip iq * P iq ip * M iq ip * pathW (rowS M 1)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 16 - P ip iq * P iq ip * M iq ip *
    pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 16 - P ip iq * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS M 1) (colS M 1) / 16 - P ip iq *
    P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS M 1) (colS M 1) / 16 - P iq ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 16 -
    P iq ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 16 - P iq ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-5), R (-5),
    C.toBlocks₂₂, R (-5)] (colS M 0) / 16 - P iq ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS C 0) / 16 - P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-5) (rowS P 0) (colS M 0) / 16 - P iq ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-5) (rowS P 0) (colS M 0) / 16 - P iq ip *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 8 -
    P iq ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 8 - P iq ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-5), R (-5),
    C.toBlocks₂₂, R (-5)] (colS M 1) / 8 - P iq ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS C 1) / 8 - P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-5) (rowS P 0) (colS M 0) / 16 - P iq ip *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-5) (rowS P 0) (colS M 1) / 8 -
    P iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-5) (rowS P 0) (colS M 0) / 16 - P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathSq R (-5) (rowS P 0) (colS C 0) / 24 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-5) (rowS P 0) (colS M 1) / 8 -
    P iq ip * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) *
    pathSq R (-5) (rowS P 0) (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS C 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 24 - P iq ip *
    M iq ip * path1 R (-5) (rowS P 0) (colS C 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 16 -
    P iq ip * M iq ip * path1 R (-5) (rowS P 0) (colS M 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 - P iq ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P iq ip *
    M iq ip * path1 R (-5) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 8 -
    P iq ip * M iq ip * path1 R (-5) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-5) (rowS P 0) (colS M 1) / 8 - P iq ip *
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-5) (rowS P 0) (colS M 1) / 8 + C ip ip *
    P ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-3), R (-3), R (-3)] (colS M 1) / 24 +
    C ip ip * P ip iq * P iq ip * M iq ip * pathW (rowS M 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 16 + C ip ip * P iq ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-5),
    R (-5), R (-5)] (colS M 0) / 16 + C ip ip * P iq ip * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-5), R (-5), R (-5)] (colS M 1) / 8 + C iq iq * P ip ip * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-3), R (-3), R (-3)] (colS M 1) / 24 + C iq iq * P ip iq * P iq ip *
    M iq ip * pathW (rowS M 1) [R (-3), R (-3), R (-3)] (colS M 1) / 16 + C iq iq * P iq ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-5), R (-5), R (-5)] (colS M 0) / 16 + C iq iq *
    P iq ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-5), R (-5), R (-5)] (colS M 1) / 8) + ci ν *
    (-P iq ip * pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS P 0)
    [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 +
    C ip ip * P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip * M iq ip *
    pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 +
    P iq ip * M iq ip * pathW (rowS P 0) [R (-5), C.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-5),
    M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 +
    P iq ip * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-5), R (-5), C.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M iq ip *
    pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS P 0)
    [R (-5), M.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * P iq ip * M iq ip *
    pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip ip *
    P iq ip * M iq ip * pathW (rowS P 0) [R (-5), R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-5),
    R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip *
    pathW (rowS P 0) [R (-5), R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4)) +
  (ci ν ^ (5 : ℕ) * (-C iq ip * P iq iq ^ (2 : ℕ) * M ip ip ^ (3 : ℕ) / 384 - 3 * C iq ip *
    P iq iq ^ (2 : ℕ) * M iq iq ^ (3 : ℕ) / 128 + C ip ip * P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    M iq ip / 256 - 7 * C ip ip * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq ^ (2 : ℕ) / 256 + C ip iq *
    P iq iq ^ (2 : ℕ) * M ip ip * M iq ip ^ (2 : ℕ) / 128 + 7 * C ip iq * P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * M iq iq / 128 - C iq ip * P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    M iq iq / 128 + 3 * C iq ip * P iq iq ^ (2 : ℕ) * M ip ip * M iq iq ^ (2 : ℕ) / 128 - C iq iq *
    P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M iq ip / 256 + 7 * C iq iq * P iq iq ^ (2 : ℕ) *
    M iq ip * M iq iq ^ (2 : ℕ) / 256 + 3 * C ip ip * P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    M iq iq / 128 + C ip iq * P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 576 + C ip iq *
    P iq ip * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 36 + 11 * C ip iq * P iq ip * P iq iq *
    M iq ip * M iq iq ^ (2 : ℕ) / 1152 + 5 * C iq ip * P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    M ip iq / 1152 + 23 * C iq ip * P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * M iq ip / 1152 -
    C iq ip * P iq ip * P iq iq * M ip iq * M iq iq ^ (2 : ℕ) / 72 + C iq ip * P iq iq ^ (2 : ℕ) *
    M ip ip * M ip iq * M iq ip / 72 + 19 * C iq ip * P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    M iq iq / 576 - 3 * C iq iq * P iq iq ^ (2 : ℕ) * M ip ip * M iq ip * M iq iq / 128 + 91 *
    C ip ip * P iq ip * P iq iq * M ip ip * M ip iq * M iq ip / 6912 - C ip ip * P iq ip * P iq iq *
    M ip iq * M iq ip * M iq iq / 108 + 5 * C ip iq * P iq ip * P iq iq * M ip ip * M iq ip *
    M iq iq / 1152 + 11 * C iq ip * P iq ip * P iq iq * M ip ip * M ip iq * M iq iq / 1152 - 91 *
    C iq iq * P iq ip * P iq iq * M ip ip * M ip iq * M iq ip / 6912 + C iq iq * P iq ip * P iq iq *
    M ip iq * M iq ip * M iq iq / 108) + ci ν ^ (4 : ℕ) * (P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS C 1) (colS M 0) / 64 + P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS M 1) (colS C 0) / 64 + P iq iq * M ip ip ^ (3 : ℕ) *
    path1 R (-5) (rowS P 1) (colS C 0) / 96 - P iq iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - P iq iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - C ip ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 64 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 128 + C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 128 - 3 * C ip ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 + C ip iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 - 3 * C ip iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 64 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 + C iq ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 192 + C iq ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 96 - C iq ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 + C iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS M 1) / 32 + C iq ip * P iq iq ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 - C iq ip * P iq iq ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS M 1) (colS M 0) / 32 - C iq ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - 5 * C iq ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 576 + C iq ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - C iq ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C iq ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 + C iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 + C iq iq * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 64 + C iq iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 128 - C iq iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 128 + 3 * C iq iq * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) / 96 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 0) / 96 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS C 0) (colS M 0) / 96 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) / 96 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 0) / 96 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS M 0) (colS C 0) / 96 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-5) (rowS C 1) (colS M 1) / 32 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS C 1) / 32 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-5) (rowS P 1) (colS C 1) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 32 + P iq iq ^ (2 : ℕ) * M ip ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 - P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-5) (rowS C 1) (colS M 0) / 64 - P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS C 0) / 64 - P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS C 1) / 64 + P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-5) (rowS C 1) (colS M 1) / 64 + P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-3) (rowS M 1) (colS C 1) / 64 - 3 * P iq iq * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS C 1) / 64 - C ip ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 48 - C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 432 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 128 + C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 + C ip iq * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 + C ip iq * P iq ip * P iq iq * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 96 + C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 192 - C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 36 - 5 * C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 576 + C ip iq * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 - 3 * C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 - C iq ip * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 96 - C iq ip * P iq ip * P iq iq * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 144 + C iq ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 96 - C iq ip * P iq ip * P iq iq * M ip iq *
    path1 R (-3) (rowS M 0) (colS M 0) / 48 - C iq ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 48 + C iq ip * P iq ip * P iq iq * M iq iq *
    path1 R (-3) (rowS M 0) (colS M 1) / 144 - 3 * C iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 - C iq ip * P iq iq * M ip ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 - 7 * C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) / 64 + C iq ip * P iq iq * M ip iq * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 + C iq iq * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 48 + C iq iq * P iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 432 + C iq iq * P iq iq * M ip ip * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 + C iq iq * P iq iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 128 - C iq iq * P iq iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 - 5 * P iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 576 + P iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 48 - 5 * P iq ip * P iq iq * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 576 + P iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 48 - 5 * P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 576 + P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 1) / 48 - 5 * P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 576 + P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS C 1) / 48 + P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 48 - 5 * P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 0) / 576 - P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 36 + P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 48 - 5 * P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS C 0) / 576 - P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 36 - P iq ip * P iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 36 - P iq ip * P iq iq * M ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 36 - P iq ip * P iq iq * M iq ip * M iq iq *
    path1 R (-5) (rowS C 0) (colS M 1) / 36 - P iq ip * P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS M 0) (colS C 1) / 36 + 7 * P iq iq * M ip ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS C 0) / 576 + P iq iq * M ip ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS C 1) / 32 - P iq iq * M ip iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS C 0) / 36) + ci ν ^ (3 : ℕ) * (C ip ip * P iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 32 - C iq ip * P iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 48 + C iq ip * P iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 1) / 16 - C iq iq * P iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 32 - P iq iq ^ (2 : ℕ) * M ip ip *
    path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 16 - P iq iq ^ (2 : ℕ) * M ip ip *
    path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 16 - P iq iq ^ (2 : ℕ) * M ip ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
    path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 + P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS C 0) (colS M 1) / 32 + P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS C 1) / 32 - P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 32 + P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 32 - P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 32 - P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 32 + P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 32 + P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) / 32 - P iq iq ^ (2 : ℕ) * M iq iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 16 - P iq iq ^ (2 : ℕ) * M iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 16 - P iq iq ^ (2 : ℕ) * M iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 16 - P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 0) / 16 +
    P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS M 1) (colS M 1) / 32 - P iq iq ^ (2 : ℕ) *
    path1 R (-5) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 0) / 32 -
    P iq iq ^ (2 : ℕ) * path1 R (-5) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS M 1) (colS M 0) / 16 - P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 0) / 32 +
    P iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 1) / 32 -
    P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS M 1) (colS C 1) / 16 + C ip ip * P iq iq ^ (2 : ℕ) * M ip ip *
    pathSq R (-3) (rowS M 1) (colS M 0) / 16 + C ip ip * P iq iq * M ip ip ^ (2 : ℕ) *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 32 + C ip ip * P iq iq ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 8 - C ip iq *
    P iq ip * P iq iq * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 48 + C ip iq *
    P iq iq ^ (2 : ℕ) * M iq ip * pathSq R (-3) (rowS M 1) (colS M 0) / 16 + C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-5) (rowS P 1) (colS M 1) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 + C iq ip *
    P iq ip * P iq iq * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 1) / 24 + C iq ip *
    P iq iq ^ (2 : ℕ) * M ip ip * pathSq R (-3) (rowS M 1) (colS M 1) / 16 + C iq ip * P iq iq *
    M ip iq * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + C iq ip *
    P iq iq ^ (2 : ℕ) * M iq ip * pathSq R (-3) (rowS M 0) (colS M 1) / 48 - C iq ip *
    P iq iq ^ (2 : ℕ) * M iq iq * pathSq R (-3) (rowS M 1) (colS M 1) / 16 - C iq ip * P iq iq *
    M iq iq ^ (2 : ℕ) * pathSq R (-5) (rowS P 1) (colS M 1) / 8 - C iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 16 + C iq ip *
    P iq iq * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-5) (rowS P 1) (colS M 0) / 16 +
    C iq ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 - C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 8 - P iq ip *
    P iq iq * M ip ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 48 - P iq ip *
    P iq iq * M ip ip * path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 24 - P iq ip *
    P iq iq * M ip ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 48 - P iq ip *
    P iq iq * M ip ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 48 - P iq ip * P iq iq *
    M ip ip * path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 24 - P iq ip * P iq iq *
    M ip ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 0) / 24 - P iq ip * P iq iq *
    M ip iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 24 - P iq ip * P iq iq *
    M ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 24 - P iq ip * P iq iq *
    M ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 24 + P iq ip * P iq iq * M iq ip *
    path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 72 + P iq ip * P iq iq * M iq ip *
    path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 72 + P iq ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) / 72 - P iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 0) / 24 - P iq ip *
    P iq iq * path1 R (-5) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 0) / 48 -
    P iq ip * P iq iq * path1 R (-5) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 24 + P iq ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 0) (colS M 1) / 72 - P iq ip *
    P iq iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 0) (colS M 0) / 24 - P iq ip *
    P iq iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 0) (colS C 0) / 48 -
    P iq ip * P iq iq * path1 R (-3) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 24 + P iq ip * P iq iq *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 72 - P iq iq * M ip ip *
    M iq ip * path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 - P iq iq * M ip ip *
    M iq ip * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 - P iq iq *
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 -
    P iq iq * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 - P iq iq * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-5) (rowS P 1) (colS M 0) / 16 - P iq iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 - P iq iq *
    M ip ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS C 0) / 48 -
    P iq iq * M ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
    path1 R (-5) (rowS P 1) (colS C 0) / 24 - P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-5) (rowS P 1) (colS M 1) / 8 - P iq iq *
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS C 1) / 16 +
    P iq iq ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-5) (rowS C 1) (colS M 0) / 32 +
    P iq iq ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-3) (rowS M 1) (colS C 0) / 32 + P iq iq *
    M ip iq * M iq ip ^ (2 : ℕ) * pathSq R (-5) (rowS P 1) (colS C 1) / 32 + P iq iq * M ip iq *
    M iq ip * path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 32 + P iq iq * M ip iq *
    M iq ip * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 32 + P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 32 + P iq iq *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-5) (rowS P 1) (colS M 0) / 32 - P iq iq *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS C 0) / 24 +
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq * pathSq R (-3) (rowS C 1) (colS M 1) / 16 +
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq * pathSq R (-5) (rowS C 1) (colS M 1) / 16 +
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq * pathSq R (-1) (rowS M 1) (colS C 1) / 16 +
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq * pathSq R (-3) (rowS M 1) (colS C 1) / 16 + P iq iq *
    M iq ip * M iq iq ^ (2 : ℕ) * pathSq R (-5) (rowS P 1) (colS C 1) / 16 + P iq iq * M iq ip *
    M iq iq * path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip *
    M iq iq * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 8 + P iq iq *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-5) (rowS P 1) (colS M 0) / 32 +
    P iq iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 - P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-5) (rowS P 1) (colS M 0) / 32 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS C 1) / 32 +
    P iq iq * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    path1 R (-5) (rowS P 1) (colS C 0) / 72 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-5) (rowS P 1) (colS M 1) / 8 + P iq iq *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-5) (rowS P 1) (colS C 1) / 32 +
    P iq iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 + P iq iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 - P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS C 1) / 16 + C ip ip *
    P iq ip * P iq iq * M ip ip * pathSq R (-1) (rowS M 0) (colS M 0) / 48 + C ip ip * P iq ip *
    P iq iq * M ip ip * pathSq R (-3) (rowS M 0) (colS M 0) / 24 + C ip ip * P iq ip * P iq iq *
    M ip iq * pathSq R (-1) (rowS M 1) (colS M 0) / 24 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 1) / 8 + C ip iq * P iq ip * P iq iq * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 0) / 24 + C ip iq * P iq ip * P iq iq * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 48 + C ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 + C iq ip * P iq ip * P iq iq * M ip ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 - C iq ip * P iq ip * P iq iq * M iq iq *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 + C iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 + C iq ip * P iq iq * M ip ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 1) / 8 + C iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 1) / 16 - C iq ip * P iq iq * M ip iq * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 - C iq iq * P iq ip * P iq iq * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 72 - C iq iq * P iq iq * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 0) / 32 + P iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 48 + P iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 48 + P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-5) (rowS C 0) (colS M 0) / 48 + P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 24 + P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS M 0) (colS C 0) / 48 + P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 24 + P iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS C 0) (colS M 1) / 24 + P iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS M 0) (colS C 1) / 24 + P iq iq * M ip ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 1) (colS C 0) / 48 + P iq iq * M ip iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS C 0) / 24) + ci ν ^ (2 : ℕ) * (P iq iq ^ (2 : ℕ) *
    pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 +
    P iq iq ^ (2 : ℕ) * pathW (rowS M 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 + P iq iq ^ (2 : ℕ) * pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq iq ^ (2 : ℕ) * pathW (rowS M 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 - C ip ip * P iq iq ^ (2 : ℕ) *
    pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C ip ip *
    P iq iq ^ (2 : ℕ) * pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 -
    C iq ip * P iq iq * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 4 + P iq ip * P iq iq * pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 12 + P iq ip * P iq iq * pathW (rowS M 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 12 + P iq ip * P iq iq *
    pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 12 +
    P iq ip * P iq iq * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 12 + P iq iq * M ip ip * pathW (rowS P 1) [R (-5), C.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 0) / 4 + P iq iq * M ip ip * pathW (rowS P 1) [R (-5),
    M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 + P iq iq * M ip ip *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 -
    P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 8 - P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 - P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 - P iq iq ^ (2 : ℕ) * M iq ip *
    pathW (rowS M 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P iq iq ^ (2 : ℕ) *
    M iq ip * pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 8 + P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 -
    P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS M 1) (colS M 1) / 8 + P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 +
    P iq iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 - P iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 + P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-5) (-5) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 + P iq iq *
    path1 R (-5) (rowS P 1) (colS C 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 12 +
    P iq iq * path1 R (-5) (rowS P 1) (colS C 1) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 + P iq iq *
    path1 R (-5) (rowS P 1) (colS M 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 +
    P iq iq * path1 R (-5) (rowS P 1) (colS M 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + P iq iq *
    path1 R (-5) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 +
    P iq iq * path1 R (-5) (rowS P 1) (colS M 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-5) (rowS P 1) (colS M 1) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip ip * P iq ip * P iq iq *
    pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 12 - C ip ip * P iq ip *
    P iq iq * pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 12 - C ip ip *
    P iq iq * M ip ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 -
    C ip ip * P iq iq * M ip ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 0) / 4 + C ip ip * P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-3),
    R (-3), R (-3)] (colS M 1) / 8 - C ip ip * P iq iq * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-5) (rowS P 1) (colS M 0) / 8 - C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-5) (rowS P 1) (colS M 1) / 4 - C ip ip *
    P iq iq * path1 R (-5) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 -
    C ip ip * P iq iq * path1 R (-5) (rowS P 1) (colS M 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip iq * P iq iq * M iq ip * pathW (rowS P 1)
    [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 - C ip iq * P iq iq * M iq ip *
    pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C iq ip * P iq iq *
    M ip ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq ip *
    P iq iq * M ip ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 +
    C iq ip * P iq iq * M iq iq * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + C iq ip * P iq iq * M iq iq * pathW (rowS P 1) [R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq iq * P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1)
    [R (-3), R (-3), R (-3)] (colS M 1) / 8 - P iq ip * P iq iq * M iq ip * pathW (rowS C 0)
    [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 12 - P iq ip * P iq iq * M iq ip *
    pathW (rowS C 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 12 - P iq ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 12 - P iq ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 12 -
    P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) / 12 - P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 1) / 12 - P iq ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 12 - P iq ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 12 - P iq iq * M ip iq * M iq ip * pathW (rowS P 1)
    [R (-5), C.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 8 - P iq iq * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 8 - P iq iq * M ip iq *
    M iq ip * pathW (rowS P 1) [R (-5), R (-5), C.toBlocks₂₂, R (-5)] (colS M 0) / 8 - P iq iq *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS C 0) / 8 -
    P iq iq * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-5) (rowS P 1) (colS M 0) / 8 - P iq iq * M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-5) (rowS P 1) (colS M 0) / 8 - P iq iq * M iq ip * M iq iq * pathW (rowS P 1)
    [R (-5), C.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 4 - P iq iq * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 - P iq iq * M iq ip *
    M iq iq * pathW (rowS P 1) [R (-5), R (-5), C.toBlocks₂₂, R (-5)] (colS M 1) / 4 - P iq iq *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS C 1) / 4 -
    P iq iq * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    pathSq R (-5) (rowS P 1) (colS M 0) / 8 - P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-5) (rowS P 1) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-5) (rowS P 1) (colS M 0) / 8 -
    P iq iq * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    pathSq R (-5) (rowS P 1) (colS C 0) / 12 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-5) (rowS P 1) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-5) (rowS P 1) (colS C 1) / 8 -
    P iq iq * M iq ip * path1 R (-5) (rowS P 1) (colS C 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 12 - P iq iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS C 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 - P iq iq *
    M iq ip * path1 R (-5) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 -
    P iq iq * M iq ip * path1 R (-5) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-5) (rowS P 1) (colS M 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P iq iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-5) (rowS P 1) (colS M 1) / 4 - P iq iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-5) (rowS P 1) (colS M 1) / 4 + C ip ip * P iq ip * P iq iq * M iq ip *
    pathW (rowS M 0) [R (-3), R (-3), R (-3)] (colS M 1) / 12 + C ip ip * P iq iq * M ip iq *
    M iq ip * pathW (rowS P 1) [R (-5), R (-5), R (-5)] (colS M 0) / 8 + C ip ip * P iq iq *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-5), R (-5), R (-5)] (colS M 1) / 4 + C iq iq *
    P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-3), R (-3), R (-3)] (colS M 1) / 12 +
    C iq iq * P iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5),
    R (-5)] (colS M 0) / 8 + C iq iq * P iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-5),
    R (-5), R (-5)] (colS M 1) / 4) + ci ν * (-P iq iq * pathW (rowS P 1) [R (-5), C.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS P 1)
    [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    P iq iq * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P iq iq * pathW (rowS P 1) [R (-5),
    M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip ip * P iq iq * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + P iq iq * M iq ip * pathW (rowS P 1) [R (-5), C.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS P 1) [R (-5),
    C.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq * M iq ip *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 +
    P iq iq * M iq ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS P 1) [R (-5),
    M.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq * M iq ip *
    pathW (rowS P 1) [R (-5), R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    P iq iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-5),
    M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C ip ip * P iq iq *
    M iq ip * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    C ip ip * P iq iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * P iq iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS P 1) [R (-5),
    M.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip *
    pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq iq *
    P iq iq * M iq ip * pathW (rowS P 1) [R (-5), R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4a` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4a ν R C P M =
      P iq ip * solveR ν R (-3) (P *ᵥ resC4m5 ν R C P M) ip + P iq iq * solveR ν R (-3) (P *ᵥ
      resC4m5 ν R C P M) iq := by
  rw [resB6x4a]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [resC4m5, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field
  · rw [resC4m5, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (382): the contributions listed in
`resB6x4b_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (C iq ip * M ip ip ^ (3 : ℕ) * path1 R (-3) (rowS P 1) (colS P 1) / 192 + 3 *
    C iq ip * M iq iq ^ (3 : ℕ) * path1 R (-3) (rowS P 1) (colS P 1) / 64 - C ip ip *
    M ip ip ^ (2 : ℕ) * M iq ip * path1 R (-3) (rowS P 1) (colS P 1) / 128 + 7 * C ip ip * M iq ip *
    M iq iq ^ (2 : ℕ) * path1 R (-3) (rowS P 1) (colS P 1) / 128 - C ip iq * M ip ip ^ (2 : ℕ) *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 0) / 288 - C ip iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 - C ip iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 0) / 18 - 11 * C ip iq * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 0) / 576 - 7 * C ip iq * M iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 - 5 * C iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS P 1) (colS P 0) / 576 - 3 * C iq ip * M ip ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 + C iq ip * M ip ip ^ (2 : ℕ) * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 - 23 * C iq ip * M ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) / 576 + C iq ip * M ip iq * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 0) / 36 + C iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) / 128 - 7 * C iq iq * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 1) / 128 - 91 * C ip ip * M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) / 3456 - 3 * C ip ip * M ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 + C ip ip * M ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) / 54 - 5 * C ip iq * M ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) / 576 - C iq ip * M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) / 36 - 11 * C iq ip * M ip ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) / 576 - 19 * C iq ip * M ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) / 288 + 91 * C iq iq * M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) / 3456 + 3 * C iq iq * M ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 - C iq iq * M ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) / 54) + ci ν ^ (3 : ℕ) * (-M ip ip ^ (3 : ℕ) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 48 + C ip iq * M iq ip ^ (2 : ℕ) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 - M ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 32 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 -
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 48 - M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 -
    M ip ip ^ (2 : ℕ) * path1 R (-5) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 - M ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 48 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 -
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 48 - M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + M ip iq *
    M iq ip ^ (2 : ℕ) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 32 + 3 * M iq ip *
    M iq iq ^ (2 : ℕ) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 32 +
    M iq ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 *
    M iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + C ip ip * M ip ip *
    M iq ip * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 + C ip ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + C ip ip *
    M ip iq * M iq ip * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 64 + C ip ip *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 -
    C ip ip * M iq ip * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 +
    C ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 + C ip ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 216 - C ip ip *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 64 + 3 *
    C ip ip * M iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + C ip iq * M ip ip * M iq ip *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 - C ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 - C ip iq *
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 + 3 *
    C ip iq * M iq ip * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 -
    C ip iq * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 96 + C ip iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 18 - C ip iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 *
    C ip iq * M iq ip * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + 5 * C ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 288 - C ip iq *
    M iq iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 + 3 *
    C iq ip * M ip ip * M ip iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 +
    C iq ip * M ip ip * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 96 + C iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 48 - C iq ip *
    M ip ip * path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 48 +
    C iq ip * M ip ip * path1 R (-3) (rowS M 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 0) / 72 + C iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + 7 * C iq ip *
    M ip iq * M iq ip * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 32 - C iq ip *
    M ip iq * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 - C iq ip *
    M ip iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 48 +
    C iq ip * M ip iq * path1 R (-3) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 24 - C iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 48 + C iq ip *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 24 +
    C iq ip * M ip iq * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 16 + C iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + 5 * C iq ip *
    M iq ip * path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 288 -
    C iq ip * M iq iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 - C iq ip * M iq iq *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 72 + C iq ip *
    M iq iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 16 -
    C iq ip * M iq iq * path1 R (-3) (rowS M 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 - C iq iq * M ip ip * M iq ip *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 - C iq iq * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 - C iq iq *
    M ip iq * M iq ip * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 64 - C iq iq *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 +
    C iq iq * M iq ip * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 -
    C iq iq * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 64 - C iq iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 216 + C iq iq *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 64 - 3 *
    C iq iq * M iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 - 7 * M ip ip * M ip iq * M iq ip *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 288 + 5 * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 288 - M ip ip *
    M ip iq * path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 + 5 *
    M ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 0) / 288 -
    M ip ip * M ip iq * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 24 - M ip ip * M iq ip * M iq iq *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 16 - M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 - M ip ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 + 5 *
    M ip ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 0) / 288 - M ip ip * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 24 - M ip ip *
    M iq ip * path1 R (-5) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 16 -
    M ip ip * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 -
    M ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + 5 * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 0) / 288 - M ip ip *
    M iq ip * path1 R (-3) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 0) / 24 -
    M ip ip * M iq ip * path1 R (-3) (rowS M 1) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 16 - M ip ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 - M ip ip *
    M iq iq * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 +
    M ip iq * M iq ip * M iq iq * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 18 -
    M ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 24 + 5 * M ip iq * M iq ip *
    path1 R (-5) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 288 + M ip iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 +
    M ip iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 0) / 18 + M ip iq * M iq ip *
    path1 R (-5) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 - M ip iq *
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 + 5 *
    M ip iq * M iq ip * path1 R (-3) (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 288 + M ip iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 0) / 18 + M ip iq *
    M iq ip * path1 R (-3) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 32 +
    M ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 18 + M ip iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 18 - M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 + M iq ip *
    M iq iq * path1 R (-5) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 18 + 3 *
    M iq ip * M iq iq * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 * M iq ip * M iq iq *
    path1 R (-5) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 32 - M iq ip *
    M iq iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 + M iq ip *
    M iq iq * path1 R (-3) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 0) / 18 + 3 *
    M iq ip * M iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 32 + 3 * M iq ip * M iq iq *
    path1 R (-3) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS P 1) / 32) + ci ν ^ (2 : ℕ) *
    (M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂,
    R (-5)] (colS M 0) / 8 + M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3)] (colS C 0) / 8 - C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 8 - C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - C ip ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 -
    C ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 24 -
    C iq ip * M ip iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 0) / 4 + C iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂,
    R (-5), R (-5)] (colS M 1) / 4 + C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 - C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 -
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 1) / 12 +
    C iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 - C iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 1) / 8 +
    C iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + C iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 +
    M ip ip * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂,
    R (-5)] (colS M 1) / 4 + M ip ip * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3)] (colS C 1) / 4 + M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 +
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 +
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 24 +
    M ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 12 + M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 +
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 8 + M ip ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 24 +
    M ip ip * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 12 + M ip ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 24 +
    M ip ip * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 24 + M ip ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 12 +
    M ip ip * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 0) / 12 + M ip ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 +
    M ip ip * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 -
    M ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS C 1) / 16 - M ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    C.toBlocks₂₂, R (-5)] (colS M 0) / 16 - M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS C 0) / 16 - M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 -
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 + M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 12 +
    M ip iq * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 12 + M ip iq *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 12 +
    M ip iq * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 12 - M iq ip * M iq iq ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS C 1) / 8 - M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂, R (-5)] (colS M 1) / 4 - M iq ip *
    M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS C 1) / 4 +
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 -
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 + M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 16 -
    M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 36 - M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 16 - M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-5) (-3) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 36 -
    M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    path2 R (-3) (-3) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 36 - M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS C 1) / 36 -
    M iq ip ^ (2 : ℕ) * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 - M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 -
    M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-5) (-3) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 16 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 +
    M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 - M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-3) (-3) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 16 -
    M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS C 1) / 16 - M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 -
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 8 +
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 +
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 12 +
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 8 + path1 R (-5) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 +
    path1 R (-5) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 12 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 0) / 36 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS M 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 16 + path1 R (-5) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) / 16 +
    path1 R (-5) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 8 + path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 12 +
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 8 + path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 0) / 24 +
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 1) / 16 + path1 R (-3) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 0) / 12 -
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) / 36 - path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS P 1) / 16 +
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS M 1) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS P 1) / 8 - C ip ip * M ip ip * M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 4 - C ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 24 - C ip ip *
    M ip ip * path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS M 0) / 12 -
    C ip ip * M ip ip * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS M 1) (colS M 0) / 8 - C ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 12 + C ip ip *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 4 -
    C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 16 - C ip ip *
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 -
    C ip iq * M ip ip * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 8 - C ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂,
    R (-5), R (-5)] (colS M 0) / 8 - C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-3) (rowS M 0) (colS M 0) / 12 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 1) (colS M 1) / 24 - C ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 0) / 8 -
    C iq ip * M ip ip * M ip iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 8 - C iq ip * M ip ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂,
    R (-5), R (-5)] (colS M 1) / 4 - C iq ip * M ip ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 12 - C iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 - C iq ip *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 8 +
    C iq ip * M ip iq * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 8 - C iq ip * M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 + C iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 12 + C iq ip *
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 +
    C iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 16 + C iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 36 - M ip ip * M ip iq * M iq ip * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS C 0) / 24 - M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 24 - M ip ip *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 24 -
    M ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS C 0) / 12 - M ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-5) (rowS C 0) (colS M 0) / 24 - M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 12 - M ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS C 0) / 24 -
    M ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 12 - M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-5) (rowS C 1) (colS M 0) / 16 - M ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS C 0) / 16 -
    M iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS P 0) *
    pathSq R (-5) (rowS C 0) (colS M 1) / 12 - M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS C 1) / 12 - M iq ip *
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 8 -
    M iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-5) (rowS C 1) (colS M 1) / 8 - M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 8 - M iq ip *
    M iq iq * path1 R (-3) (rowS P 1) (colS P 1) * pathSq R (-3) (rowS M 1) (colS C 1) / 8) + ci ν *
    (C iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - M ip ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    C.toBlocks₂₂, R (-5)] (colS M 0) / 4 - path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS C 0) / 4 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    C.toBlocks₂₂, R (-5)] (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS C 1) / 2 -
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS C 0) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 6 - path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0)
    [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 6 -
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 6 - path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 6 -
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS C 1) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1)
    [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 -
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 -
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 6 -
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 -
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 -
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 4 + C ip ip * M ip ip * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip *
    M ip ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 1) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 6 + C ip ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 6 + C ip ip * path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + C ip ip *
    pathSq R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 +
    C ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C iq ip * M ip ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * M ip ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    C iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 - C iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), C.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 +
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), C.toBlocks₂₂,
    R (-5)] (colS M 0) / 4 + M ip iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5), M.toBlocks₂₂, R (-3)] (colS C 0) / 4 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 4 + M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    C.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 2 + M iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), C.toBlocks₂₂, R (-5)] (colS M 1) / 2 +
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS C 1) / 2 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 1) / 2 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 + M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS C 0) / 6 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 2 + M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS C 1) / 4 + M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS C 0)
    [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 6 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS C 0) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 6 + M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 6 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 6 + M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 6 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 6 + M iq ip * path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS C 1)
    [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS C 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 4 + M iq ip * path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 + M iq ip * path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 +
    M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 6 +
    M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) *
    path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 + M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) * path2 R (-3) (-5) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 4 +
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 1) / 2 + M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 2 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 6 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS M 1) (colS M 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS P 0) * pathSq R (-3) (rowS M 0) (colS M 1) / 6 +
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS M 1) (colS M 1) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5), R (-5)] (colS M 0) / 4 - C ip ip * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), R (-5)] (colS M 1) / 2 - C ip ip *
    M iq ip * path1 R (-3) (rowS P 1) (colS P 0) * pathW (rowS M 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 6 - C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS P 1) *
    pathW (rowS M 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq iq * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), R (-5)] (colS M 0) / 4 - C iq iq *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5),
    R (-5)] (colS M 1) / 2 - C iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS P 0) *
    pathW (rowS M 0) [R (-3), R (-3), R (-3)] (colS M 1) / 6 - C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS P 1) * pathW (rowS M 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4) +
    (pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5),
    M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), C.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), R (-5), C.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5),
    M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1)
    [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip *
    M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3),
    P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip *
    pathW (rowS P 1) [R (-3), P.toBlocks₂₂, R (-5), R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4b` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4b ν R C P M =
      rowS P 1 ⬝ᵥ (fun y => solveR ν R (-3) (P *ᵥ resC4m5 ν R C P M) (Sum.inr y)) := by
  rw [resB6x4b]
  · rw [resC4m5, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (924): the contributions listed in
`resB6x4c_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (3 * C ip ip * P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M ip iq / 256 -
    C ip iq * P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M iq iq / 128 + C ip iq * P iq ip ^ (2 : ℕ) *
    M ip ip * M iq iq ^ (2 : ℕ) / 128 - C iq ip * P ip iq * P iq ip * M ip ip ^ (3 : ℕ) / 128 -
    C iq ip * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq ^ (2 : ℕ) / 64 - 3 * C iq iq *
    P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M ip iq / 256 + C ip ip ^ (2 : ℕ) * C ip iq * P iq ip *
    M ip ip * M iq ip / 64 + C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * M ip ip * M ip iq / 64 - 3 *
    C ip ip * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * M iq iq / 256 - C ip iq * C iq ip ^ (2 : ℕ) *
    P iq ip * M ip ip * M ip iq / 64 - C ip iq ^ (2 : ℕ) * C iq ip * P iq ip * M ip ip *
    M iq ip / 64 + C ip iq * C iq iq ^ (2 : ℕ) * P iq ip * M ip ip * M iq ip / 64 - C ip iq *
    P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * M iq ip / 256 + C ip iq * P ip iq * P iq ip * M ip ip *
    M iq ip ^ (2 : ℕ) / 16 + C ip iq * P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 64 - 3 *
    C ip iq * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 256 + C iq ip * C iq iq ^ (2 : ℕ) *
    P iq ip * M ip ip * M ip iq / 64 + 3 * C iq ip * P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    M ip iq / 256 - C iq ip * P ip iq * P iq ip * M ip ip * M iq iq ^ (2 : ℕ) / 32 + 3 * C iq ip *
    P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq iq / 64 + C iq ip * P iq ip * P iq iq *
    M ip ip ^ (2 : ℕ) * M ip iq / 128 + 3 * C iq iq * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    M iq iq / 256 - C ip ip * C ip iq * C iq ip * P iq ip * M ip ip * M iq iq / 32 - C ip ip *
    C ip iq * C iq iq * P iq ip * M ip ip * M iq ip / 32 - C ip ip * C iq ip * C iq iq * P iq ip *
    M ip ip * M ip iq / 32 - C ip ip * P ip ip * P iq ip * M ip ip * M ip iq * M iq ip / 512 +
    C ip iq * C iq ip * C iq iq * P iq ip * M ip ip * M iq iq / 32 + 9 * C ip iq * P ip ip *
    P iq ip * M ip ip * M iq ip * M iq iq / 256 - C ip iq * P iq ip * P iq iq * M ip ip * M iq ip *
    M iq iq / 32 - C iq ip * P ip ip * P iq ip * M ip ip * M ip iq * M iq iq / 256 + 17 * C iq ip *
    P ip iq * P iq ip * M ip ip * M ip iq * M iq ip / 256 + C iq ip * P iq ip * P iq iq * M ip ip *
    M ip iq * M iq iq / 128 + C iq iq * P ip ip * P iq ip * M ip ip * M ip iq * M iq ip / 512) +
    ci ν ^ (4 : ℕ) * (P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS M 1) / 64 -
    P iq ip * M ip ip ^ (3 : ℕ) * path1 R 1 (rowS C 0) (colS P 0) / 32 + P iq ip *
    M ip ip ^ (3 : ℕ) * path1 R 3 (rowS C 0) (colS P 0) / 32 - P iq ip ^ (2 : ℕ) *
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 1) / 32 + P iq ip * M ip ip ^ (3 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 - P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 1) / 32 + P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS C 1) / 64 + P iq ip * M ip ip ^ (3 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - P iq ip * M ip ip ^ (3 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) / 32 + P iq ip * M ip ip ^ (3 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - C ip ip ^ (2 : ℕ) * C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 128 - C ip ip * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + 3 * C ip ip * P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 128 + C ip iq * C iq ip ^ (2 : ℕ) * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS C 0) / 32 + C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 64 - C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 1) (colS M 1) / 64 - C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - C ip iq * P iq ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - C ip iq * P iq ip * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 1) / 16 - C iq ip * C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 1) / 32 - C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 - C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 32 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 1) / 32 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 1) / 64 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 - C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + 3 * C iq ip * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 + C iq ip * P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + C iq iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 128 + C iq iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - 3 * C iq iq * P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 128 + P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS M 0) / 32 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 0) / 64 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) / 64 + P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS C 0) / 32 + P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 + P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 1) (colS M 0) / 32 + P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 - P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 32 + P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64 - P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 64 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 32 + P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 32 + P iq ip ^ (2 : ℕ) * M ip ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 64 + P iq ip ^ (2 : ℕ) * M ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 64 + P iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 64 - C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 - C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 32 - C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip ip * C iq ip * C iq iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 - C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip ip * P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 - C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 - C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 256 + C ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + C ip iq * C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 32 + C ip iq * C iq ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 1) / 32 + C ip iq * C iq ip * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip iq * C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 + C ip iq * C iq iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + C ip iq * C iq iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip iq * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS M 0) / 32 + C ip iq * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 - C ip iq * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 32 - C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 32 - C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 32 - C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 32 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 32 + C ip iq * P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + C ip iq * P iq ip * M ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - 3 * C ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 + C iq ip * C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 + C iq ip * C iq iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 32 + C iq ip * C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C iq ip * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C iq ip * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - C iq ip * P ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 + C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 - C iq ip * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 16 + C iq ip * P iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C iq ip * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C iq ip * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 32 + C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 - C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 32 - 3 * C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 + C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 32 - C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 32 + C iq ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 + C iq ip * P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 + C iq ip * P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 32 - C iq ip * P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + C iq ip * P iq ip * M ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 - 7 * C iq ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) / 128 + C iq ip * P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 - C iq iq * P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C iq iq * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C iq iq * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C iq iq * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + C iq iq * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C iq iq * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 + C iq iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 + C iq iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 32 + C iq iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + C iq iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + C iq iq * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 256 - C iq iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 32 - 3 * P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 - 3 * P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 128 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 32 + P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 - 3 * P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 128 + P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - 3 * P ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 128 + P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 128 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 - P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - P ip iq * P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - P ip iq * P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 + P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 32 - 3 * P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 128 + P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - 3 * P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 128 + P iq ip * M ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + P iq ip * M ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - P iq ip * M ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - P iq ip * M ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16) + ci ν ^ (3 : ℕ) * (C ip ip * P iq ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 64 - C ip iq * P iq ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 32 - C iq iq * P iq ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 64 + P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 16 + P iq ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 16 + P iq ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 16 + P iq ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 16 + P iq ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 0) / 32 + P iq ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 16 + P iq ip ^ (2 : ℕ) *
    M iq iq ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS C 1) / 32 - P iq ip ^ (2 : ℕ) * M iq iq *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 32 - P iq ip ^ (2 : ℕ) * M iq iq *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 32 + P iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 -
    P iq ip ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 0) (colS M 1) / 32 +
    P iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 +
    P iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS M 0) (colS C 0) / 32 -
    P iq ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS C 1) / 32 -
    C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip *
    C iq ip * P iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 + C ip ip *
    C iq ip * P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - C ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS C 0) / 16 + C ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS C 0) / 16 - C ip ip * P iq ip ^ (2 : ℕ) *
    M ip ip * pathSq R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 0) / 16 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * P iq ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 0) (colS P 0) / 32 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 16 + C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 64 + C ip ip * P iq ip ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) (rowS M 0) (colS M 1) / 32 + C ip ip * P iq ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 16 +
    C ip iq * C iq ip ^ (2 : ℕ) * P iq ip * pathSq R (-1) (rowS M 0) (colS M 1) / 16 - C ip iq *
    P iq ip ^ (2 : ℕ) * M ip ip * pathSq R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * P iq ip *
    M ip ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 16 + C ip iq * P iq ip *
    M ip ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 16 + C ip iq * P iq ip * M ip ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 16 + C ip iq * P iq ip * M ip ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P iq ip ^ (2 : ℕ) *
    M iq ip * pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C ip iq * P iq ip * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 16 + C ip iq * P iq ip * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 16 + C ip iq * P iq ip * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 16 + C ip iq * P iq ip * M iq ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 16 + C ip iq * P iq ip ^ (2 : ℕ) *
    M iq iq * pathSq R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 0) / 16 + C ip iq *
    P iq ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip iq *
    P iq ip * path1 R (-1) (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 32 -
    C iq ip * C iq iq * P iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 -
    C iq ip * C iq iq * P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - C iq ip *
    P ip ip * P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 32 - C iq ip * P ip iq *
    P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 16 - C iq ip * P iq ip * P iq iq *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 32 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 16 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - C iq ip ^ (2 : ℕ) * P iq ip *
    M ip iq * pathSq R (-1) (rowS M 0) (colS C 1) / 16 + C iq ip * P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 1) / 32 + C iq ip * P iq ip * M ip iq *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 16 + C iq ip * P iq ip * M ip iq *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 16 + C iq ip * P iq ip * M ip iq *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 16 - C iq ip * P iq ip *
    M iq iq ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS P 1) / 16 + C iq ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + C iq ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 0) (colS C 0) / 16 - C iq ip *
    P iq ip * path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + C iq ip *
    P iq ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS M 0) (colS C 0) / 16 + C iq ip *
    P iq ip * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 - C iq ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 1) / 32 +
    C iq ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS M 0) (colS P 0) / 32 - C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 0) / 16 - C iq ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 1) / 16 +
    C iq ip * P iq ip * path1 R (-1) (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq iq * P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 64 - C iq iq * P iq ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 1) / 16 - C iq iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 - C iq iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 - C iq iq *
    P iq ip * path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 16 +
    P ip ip * P iq ip * M ip ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip *
    P iq ip * M ip ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 32 + P ip ip *
    P iq ip * M ip ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 + P ip ip * P iq ip *
    M ip ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 - P ip ip * P iq ip * M ip ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 32 - P ip ip * P iq ip * M ip ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 32 - P ip ip * P iq ip * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 - P ip ip * P iq ip * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - P ip ip * P iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 0) / 16 - P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 32 - P ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS C 0) / 16 - P ip iq *
    P iq ip * M ip ip * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 16 - P ip iq *
    P iq ip * M ip ip * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 16 - P ip iq *
    P iq ip * M ip ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 16 - P ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 16 + P iq ip *
    P iq iq * M iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    P iq iq * M iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 + P iq ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + P iq ip *
    P iq iq * path1 R (-1) (rowS M 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 16 -
    P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * pathSq R (-1) (rowS C 0) (colS M 0) / 32 -
    P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * pathSq R 1 (rowS M 0) (colS C 0) / 32 -
    P iq ip ^ (2 : ℕ) * M ip ip * M ip iq * pathSq R (-1) (rowS M 0) (colS C 0) / 32 + P iq ip *
    M ip ip * M ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 16 + P iq ip * M ip ip *
    M ip iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 16 + P iq ip * M ip ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 16 + P iq ip * M ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 16 + P iq ip * M ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M ip ip * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 1) / 16 - P iq ip * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip * M ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 - P iq ip ^ (2 : ℕ) * M ip ip *
    M iq iq * pathSq R (-1) (rowS M 0) (colS C 1) / 16 + P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 16 + P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 16 + P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 0) / 16 + P iq ip * M ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 16 - P iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 16 - P iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 0) / 16 +
    P iq ip * M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 32 + P iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 16 -
    P iq ip * M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 - P iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) / 32 -
    P iq ip * M ip ip * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 32 + P iq ip *
    M ip ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 16 + P iq ip *
    M ip ip * path1 R 1 (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + P iq ip *
    M ip ip * path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) / 32 + P iq ip *
    M ip ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 16 + P iq ip *
    M ip ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 16 -
    P iq ip * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS P 1) / 16 - P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS P 0) / 32 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + P iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS P 0) / 32 + P iq ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 16 -
    P iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 32 + P iq ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 16 -
    P iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + P iq ip * M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 16 -
    P iq ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) / 64 + P iq ip *
    M ip iq * M iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 0) / 64 + P iq ip *
    M ip iq * M iq ip * path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 64 + P iq ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS C 0) / 16 + P iq ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 64 +
    P iq ip * M ip iq * path1 R (-1) (rowS M 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) / 16 +
    P iq ip * M ip iq * path1 R (-1) (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS C 0) / 64 + P iq ip * M iq ip *
    M iq iq * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M iq ip *
    M iq iq * path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 + P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 0) (colS C 0) / 16 - P iq ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 1) / 16 +
    P iq ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS M 0) (colS P 0) / 64 + P iq ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS M 0) (colS M 1) / 16 + P iq ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 0) (colS P 1) / 16 - P iq ip *
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS P 1) / 16 + P iq ip *
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 0) (colS C 0) / 16 + P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) / 16 +
    P iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS M 0) (colS P 0) / 64 - P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 16 + P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 16 + P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 1) / 16 -
    P iq ip * M iq iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 1) / 32 +
    P iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS P 1) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 32 + P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq *
    C iq ip * P iq ip * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * C ip iq * P iq ip *
    M ip ip * pathSq R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * C ip iq * P iq ip * M ip ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C iq ip * C iq iq * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 - C ip ip * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 16 + C ip ip * P ip ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 32 + C ip ip * P ip ip * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip * P ip iq * P iq ip * M ip ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * P iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS P 1) / 16 - C ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 1) / 16 + C ip iq * C iq ip * C iq iq * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip iq * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 - C ip iq * C iq ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - C ip iq * C iq ip * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C ip iq * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 - C ip iq * C iq iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 - C ip iq * P iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 16 - C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS P 0) / 32 - C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 16 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 16 - C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 16 + C ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 0) / 32 + C iq ip * C iq iq * P iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C iq ip * P ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 32 + C iq ip * P ip iq * P iq ip * M ip ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C iq ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 - C iq ip * P iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C iq ip * P iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 32 + C iq ip * P iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS M 0) (colS P 0) / 32 - C iq ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS C 1) / 16 - C iq ip * P iq ip * M ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 1) / 16 - C iq ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS P 1) / 32 - C iq ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 0) / 32 - C iq iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 16 - C iq iq * P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 - C iq iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16 - C iq iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS P 0) / 64 + P ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 32 + P ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 32 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 32 + P ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 + P ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 16 - P ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - P ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 + P ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 16 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 - P iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 16 - P iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 16 + P iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 - P iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS P 0) / 32 - P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 16 + P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 32 - P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 16 + P iq ip * M ip ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS P 1) / 16 + P iq ip * M ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 16) + ci ν ^ (2 : ℕ) * (-P iq ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 -
    P iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS M 1) / 16 - P iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS C 1) / 16 + C ip ip * P iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 + C ip ip * P iq ip ^ (2 : ℕ) * pathW (rowS M 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 - C iq ip * P iq ip * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 8 - C iq ip * P iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 - C iq ip *
    P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 8 -
    C iq ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 8 - C iq ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 1) / 8 - C iq ip * P iq ip * pathW (rowS M 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 8 - P ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 - P ip ip *
    P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 8 -
    P ip ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq ip * M ip ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip * M ip ip *
    pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 + P iq ip *
    M ip ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 +
    P iq ip * M ip ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0)
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 8 + P iq ip * M ip ip *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip *
    M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 +
    P iq ip * M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 8 + P iq ip * M ip ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 8 + P iq ip *
    M ip ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 8 +
    P iq ip * M ip ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 8 + P iq ip * M ip ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 0) / 8 + P iq ip * M ip ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq ip * M ip ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq ip *
    M ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 +
    P iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 16 + P iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS M 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) / 16 + P iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 16 + P iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 + P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 +
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 16 +
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 +
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + P iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 + P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - P iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 + P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 0) / 16 +
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 16 - P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 -
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 - P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 -
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 -
    P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS P 0) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 + P iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 +
    P iq ip * path1 R (-1) (rowS M 0) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + P iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * path1 R (-1) (rowS M 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + P iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 +
    P iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 -
    P iq ip * path1 R 3 (rowS M 1) (colS P 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 +
    P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 -
    P iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 16 -
    P iq ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 -
    C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 8 + C ip ip * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 1) / 8 + C ip ip * C iq ip * P iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 8 + C ip ip * C iq ip * P iq ip * pathW (rowS M 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 8 + C ip ip * C iq ip * P iq ip * pathW (rowS M 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 + C ip ip * P ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 8 + C ip ip * P ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 + C ip ip ^ (2 : ℕ) *
    P iq ip * M ip ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 +
    C ip ip ^ (2 : ℕ) * P iq ip * M ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 8 +
    C ip ip ^ (2 : ℕ) * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS C 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C ip ip * P iq ip *
    M ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 - C ip ip * P iq ip *
    M ip ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 - C ip ip * P iq ip *
    M ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C ip ip * P iq ip *
    M ip ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 8 - C ip ip *
    P iq ip * M ip ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 - C ip ip *
    P iq ip * M ip ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 8 -
    C ip ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 8 - C ip ip * P iq ip * M ip ip * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C ip ip *
    P iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 -
    C ip ip * P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 + C ip ip * P iq ip * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS M 1) / 8 - C ip ip * P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS P 0) / 16 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 8 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 8 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 +
    C ip ip * P iq ip * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 -
    C ip ip * P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 + C ip ip * P iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 + C ip iq *
    C iq ip * P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 +
    C ip iq * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 +
    C ip iq * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 + C ip iq * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 8 - C ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 8 - C ip iq * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 - C ip iq * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 8 - C ip iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 8 - C ip iq * P iq ip *
    M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 8 - C ip iq *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 8 +
    C ip iq * P iq ip * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 -
    C ip iq * P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - C ip iq * P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 + C ip iq * P iq ip * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip iq * P iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 - C iq ip *
    P iq ip * M ip ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 -
    C iq ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 -
    C iq ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 8 - C iq ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 8 - C iq ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 8 - C iq ip * P iq ip * M ip ip * pathW (rowS M 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 8 + C iq ip * P iq ip * M iq iq *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 + C iq ip * P iq ip *
    M iq iq * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 + C iq ip * P iq ip *
    M iq iq * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 + C iq ip *
    P iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 8 +
    C iq ip * P iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 8 + C iq ip * P iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) / 8 + C iq ip * P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS M 1) / 8 + C iq ip * P iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 - C iq ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 + C iq ip *
    P iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 -
    C iq ip * P iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 +
    C iq ip * P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 +
    C iq ip * P iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 +
    C iq ip * P iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 +
    C iq ip * P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS M 1) / 8 + C iq ip * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 + P ip ip *
    P iq ip * path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 - P ip ip *
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 -
    P ip ip * P iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 +
    P ip ip * P iq ip * path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 +
    P ip ip * P iq ip * path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 +
    P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 8 + P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 1) / 8 + P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 8 + P iq ip * P iq iq * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 + P iq ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 + P iq ip *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 - P iq ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 -
    P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS C 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P iq ip * M ip ip * M iq ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 - P iq ip * M ip ip * M iq ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 - P iq ip * M ip ip *
    M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 8 - P iq ip * M ip ip *
    M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 8 - P iq ip * M ip ip *
    M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 - P iq ip *
    M ip ip * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 -
    P iq ip * M ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) / 8 - P iq ip * M ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 1) / 8 - P iq ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - P iq ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 + P iq ip * M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 - P iq ip *
    M ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 8 -
    P iq ip * M ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 8 -
    P iq ip * M ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - P iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - P iq ip * M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - P iq ip * M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P iq ip * M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P iq ip * M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 - P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 - P iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 8 -
    P iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 8 -
    P iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 - P iq ip *
    M ip iq * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 16 -
    P iq ip * M ip iq * M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 16 - P iq ip * M ip iq * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 0) / 16 - P iq ip * M ip iq * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 + P iq ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS P 0) / 16 - P iq ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS P 0) / 16 + P iq ip *
    M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P iq ip *
    M iq ip * M iq iq * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 8 -
    P iq ip * M iq ip * M iq iq * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 8 - P iq ip * M iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 1) / 8 - P iq ip * M iq ip * M iq iq * pathW (rowS M 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 8 - P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) (rowS M 0) (colS P 0) / 16 +
    P iq ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 -
    P iq ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 - P iq ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 8 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 8 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 8 -
    P iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-1) (rowS M 0) (colS P 0) / 16 + P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 8 + P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 8 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 16 -
    P iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 8 - P iq ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 8 -
    P iq ip * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 - P iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS M 0) (colS C 0) / 8 + P iq ip *
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS M 0) (colS M 1) / 8 +
    P iq ip * M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 -
    P iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 - P iq ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 + P iq ip * M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 - C ip ip *
    C ip iq * C iq ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 +
    C ip ip * C ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 8 + C ip ip * C iq ip * P iq ip * M ip ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 8 - C ip ip * C iq ip * P iq ip * M iq iq * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C ip ip * P iq ip * P iq iq * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 1) / 8 + C ip ip * P iq ip * M ip ip *
    M iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C ip ip * P iq ip *
    M ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 8 + C ip ip * P iq ip *
    M ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 8 + C ip ip *
    P iq ip * M ip iq * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS P 0) / 16 +
    C ip ip * P iq ip * M iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS P 1) / 8 + C ip iq * C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1)] (colS C 0) / 8 + C ip iq * P ip ip * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip iq * P iq ip * P iq iq * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 + C iq ip * C iq iq * P iq ip *
    M ip ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq ip * C iq iq *
    P iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C iq ip *
    P ip iq * P iq ip * M ip ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 -
    C iq ip * P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 8 - C iq ip * P ip iq * P iq ip * M iq iq * pathW (rowS M 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 8 - C iq iq * P iq ip * P iq iq * M iq ip * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS M 1) / 8 + C iq iq * P iq ip * M ip ip * M iq ip *
    pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C iq iq * P iq ip * M ip ip *
    M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 8 + C iq iq * P iq ip * M ip ip *
    M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 8 + C iq iq * P iq ip *
    M ip iq * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS P 0) / 16 + C iq iq *
    P iq ip * M iq ip * M iq iq * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS P 1) / 8 +
    P ip iq * P iq ip * M ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 8 + P ip iq * P iq ip * M ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS C 0) / 8 + P ip iq * P iq ip * M ip ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 8) + ci ν * (-P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    P iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip ^ (3 : ℕ) * P iq ip * pathW (rowS M 0)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * P iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) *
    P iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 -
    C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip *
    P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 +
    C ip ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 +
    C ip ip * P iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 +
    C ip ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 +
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 +
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip *
    M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 +
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 +
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    P iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + P iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 + P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 4 + P iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 +
    P iq ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 4 -
    C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C ip ip * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip ip *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * P iq ip * pathSq R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 -
    C ip ip * P iq ip * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 4 - C ip ip * P iq ip * pathSq R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 4 - C ip ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 +
    C iq iq ^ (2 : ℕ) * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq iq *
    P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C iq iq * P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 + P ip iq * P iq ip * M iq ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 4 - P ip iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 4 - P ip iq *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 4 -
    P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 - P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip iq *
    P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 4 - P ip iq * P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    P iq ip * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - P iq ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    P iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - P iq ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 4 - P iq ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 - P iq ip *
    M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq ip *
    M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 -
    P iq ip * M iq ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 + C ip ip * C iq iq * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P ip iq * P iq ip *
    M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq iq * P ip iq *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4c` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4c ν R C P M =
      P iq ip * solveR ν R (-3) (M *ᵥ resC4m1 ν R C P M) ip := by
  rw [resB6x4c]
  · rw [resC4m1, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (923): the contributions listed in
`resB6x4d_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C ip ip ^ (2 : ℕ) * C ip iq * P iq iq * M iq ip ^ (2 : ℕ) / 32 -
    C ip iq ^ (2 : ℕ) * C iq ip * P iq iq * M iq ip ^ (2 : ℕ) / 32 + C ip iq * C iq iq ^ (2 : ℕ) *
    P iq iq * M iq ip ^ (2 : ℕ) / 32 + C ip iq * P ip iq * P iq iq * M iq ip ^ (3 : ℕ) / 8 +
    C ip iq * P iq iq ^ (2 : ℕ) * M ip ip * M iq ip ^ (2 : ℕ) / 32 - C ip iq * P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * M iq iq / 16 - C ip ip * C ip iq * C iq iq * P iq iq *
    M iq ip ^ (2 : ℕ) / 16 + C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * M ip iq * M iq ip / 32 -
    C ip ip * P ip ip * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 256 - C ip iq * C iq ip ^ (2 : ℕ) *
    P iq iq * M ip iq * M iq ip / 32 - C ip iq * P ip ip * P iq iq * M ip ip *
    M iq ip ^ (2 : ℕ) / 128 + 9 * C ip iq * P ip ip * P iq iq * M iq ip ^ (2 : ℕ) * M iq iq / 128 -
    3 * C ip iq * P iq ip * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 128 + C ip iq * P iq ip *
    P iq iq * M iq ip * M iq iq ^ (2 : ℕ) / 64 + C iq ip * C iq iq ^ (2 : ℕ) * P iq iq * M ip iq *
    M iq ip / 32 - C iq ip * P ip iq * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 64 + 17 * C iq ip *
    P ip iq * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 128 - C iq ip * P ip iq * P iq iq * M iq ip *
    M iq iq ^ (2 : ℕ) / 16 - C iq ip * P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * M iq ip / 32 +
    C iq ip * P iq iq ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 64 + C iq ip * P iq iq ^ (2 : ℕ) *
    M ip iq * M iq ip * M iq iq / 64 + C iq iq * P ip ip * P iq iq * M ip iq *
    M iq ip ^ (2 : ℕ) / 256 - C ip ip * C ip iq * C iq ip * P iq iq * M iq ip * M iq iq / 16 -
    C ip ip * C iq ip * C iq iq * P iq iq * M ip iq * M iq ip / 16 + 3 * C ip ip * P iq ip *
    P iq iq * M ip ip * M ip iq * M iq ip / 128 - 3 * C ip ip * P iq ip * P iq iq * M ip iq *
    M iq ip * M iq iq / 128 + C ip iq * C iq ip * C iq iq * P iq iq * M iq ip * M iq iq / 16 -
    C ip iq * P iq ip * P iq iq * M ip ip * M iq ip * M iq iq / 64 + 3 * C iq ip * P ip ip *
    P iq iq * M ip ip * M ip iq * M iq ip / 128 - C iq ip * P ip ip * P iq iq * M ip iq * M iq ip *
    M iq iq / 128 + 3 * C iq ip * P ip iq * P iq iq * M ip ip * M iq ip * M iq iq / 32 - 3 *
    C iq iq * P iq ip * P iq iq * M ip ip * M ip iq * M iq ip / 128 + 3 * C iq iq * P iq ip *
    P iq iq * M ip iq * M iq ip * M iq iq / 128) + ci ν ^ (4 : ℕ) * (-C ip ip ^ (2 : ℕ) * C iq ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip iq * C iq ip ^ (2 : ℕ) * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - C ip iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - C iq ip * C iq iq ^ (2 : ℕ) * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C iq ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS P 1) / 32 + C iq ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C iq ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + P ip ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 + P ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - 3 * P ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 + P ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - 3 * P ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) / 8 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 + P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS C 1) / 8 - P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + P iq iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 + P iq iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + P iq iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + P iq iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - 3 * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 + P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - 3 * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - P iq iq * M iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 8 - P iq iq * M iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 - C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip ip * C iq ip * C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 - C ip ip * C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + 3 * C ip ip * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 64 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 128 - C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + C ip iq * C iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip iq * C iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C ip iq * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip iq * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip iq * C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip iq * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip iq * P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + C ip iq * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 - C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 + C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - 3 * C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 + C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C iq ip * C iq iq * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C iq ip * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C iq ip * C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq ip * P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - C iq ip * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C iq ip * P ip ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C iq ip * P ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + C iq ip * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - 3 * C iq ip * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + 3 * C iq ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 - 3 * C iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 + C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 - C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - C iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C iq ip * P iq iq * M ip ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 - C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - 7 * C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) / 64 - C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C iq ip * P iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 + C iq ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq ip * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C iq iq * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq iq * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C iq iq * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq iq * P iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - 3 * C iq iq * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 64 + C iq iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + C iq iq * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C iq iq * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C iq iq * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 128 + C iq iq * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C iq iq * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 - P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 - P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + P ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - 3 * P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 64 + P ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + P ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + P ip iq * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + 3 * P ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - P ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - P ip iq * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 8 - P iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 + P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 - P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + P iq ip * P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 - P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * P iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 + P iq ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 + P iq ip * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - P iq iq * M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + P iq iq * M ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + P iq iq * M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - P iq iq * M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + P iq iq * M ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + P iq iq * M ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32) + ci ν ^ (3 : ℕ) * (-C iq ip * P iq iq ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 0) / 16 - P iq iq * M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 16 - P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS M 1) / 8 - P iq iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS C 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 + P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq iq ^ (2 : ℕ) * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 +
    P iq iq ^ (2 : ℕ) * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 -
    C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip *
    C iq ip * P iq iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + C ip ip *
    C iq ip * P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + C ip ip * P iq ip *
    P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 32 + C ip ip * P iq iq *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS P 0) / 16 - C ip ip * P iq iq ^ (2 : ℕ) *
    M iq ip * pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip * P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip * P iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 + C ip ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    C ip iq * C iq ip ^ (2 : ℕ) * P iq iq * pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C ip iq *
    P iq ip * P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 + C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS C 0) / 8 - C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * P iq iq ^ (2 : ℕ) *
    M iq ip * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + C ip iq *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - C ip iq *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 -
    C iq ip * C iq iq * P iq iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * C iq iq * P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 - C iq ip *
    P ip ip * P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P ip iq *
    P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 - C iq ip * P iq iq ^ (2 : ℕ) *
    M ip ip * pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C iq ip * P iq iq ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 + C iq ip * P iq iq * M ip iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + C iq ip * P iq iq * M ip iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C iq ip * P iq iq * M ip iq *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P iq iq ^ (2 : ℕ) *
    M iq iq * pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + C iq ip * P iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 + C iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - C iq ip *
    P iq iq * path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + C iq ip *
    P iq iq * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + C iq ip *
    P iq iq * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 - C iq ip *
    P iq iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 16 +
    C iq ip * P iq iq * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS M 1) (colS P 0) / 16 - C iq ip * P iq iq * path1 R 3 (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 + C iq ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS P 1) / 8 + C iq ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 0) / 8 -
    C iq ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - C iq iq * P iq ip * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 32 - C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C iq iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C iq iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 - C iq iq * P iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 - C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 - C iq iq *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    P ip ip * P iq iq * M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS C 0) (colS M 1) / 16 + P ip ip *
    P iq iq * M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 + P ip ip * P iq iq *
    M iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 + P ip ip * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 - P ip ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 - P ip ip * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 - P ip ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 - P ip ip * P iq iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - P ip ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 16 - P ip ip *
    P iq iq * path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 - P ip iq *
    P iq iq * M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS M 0) / 8 + P ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS C 1) (colS M 1) / 8 - P ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS C 0) / 8 + P ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P ip iq * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip iq * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 - P ip iq * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 - P ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + P iq ip *
    P iq iq * M ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS C 1) / 16 + P iq ip * P iq iq *
    M ip ip * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip * P iq iq *
    M ip ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + P iq ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 16 + P iq ip * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 + P iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 16 - P iq ip * P iq iq * M iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 16 - P iq ip * P iq iq * M iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 16 + P iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 - P iq ip *
    P iq iq * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS M 1) (colS M 1) / 16 + P iq ip *
    P iq iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + P iq ip *
    P iq iq * path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS C 0) / 16 - P iq ip *
    P iq iq * path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 1) / 16 - P iq iq *
    M ip ip * M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS P 1) / 8 + P iq iq ^ (2 : ℕ) *
    M ip ip * M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P iq iq * M ip ip *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS C 1) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + P iq iq * M ip ip * M iq ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - P iq iq * M ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - P iq iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - P iq iq *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 -
    P iq iq * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS P 0) / 16 + P iq iq * M ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R (-1) (rowS M 1) (colS M 1) / 8 - P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 - P iq iq *
    M ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 - P iq iq *
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + P iq iq *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - P iq iq *
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 -
    P iq iq * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 + P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - P iq iq *
    M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 +
    P iq iq * M ip ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS P 0) / 16 - P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 + P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 - P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 0) / 32 + P iq iq * M ip iq * M iq ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 32 + P iq iq * M ip iq * M iq ip *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + P iq iq * M ip iq * M iq ip *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + P iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 32 + P iq iq *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS P 0) / 32 + P iq iq *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + P iq iq *
    M ip iq * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    P iq iq * M iq ip ^ (2 : ℕ) * M iq iq * pathSq R (-1) (rowS C 0) (colS P 1) / 8 -
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq * pathSq R (-1) (rowS M 1) (colS C 1) / 4 + P iq iq *
    M iq ip ^ (2 : ℕ) * M iq iq * pathSq R (-3) (rowS P 0) (colS C 1) / 8 + P iq iq * M iq ip *
    M iq iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 + P iq iq * M iq ip *
    M iq iq * path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 + P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 8 + P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + P iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) / 8 - P iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 8 - P iq iq *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + P iq iq *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 0) / 8 +
    P iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 +
    P iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS C 0) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 + P iq iq *
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 -
    P iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - P iq iq *
    M iq ip * path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 -
    P iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 + P iq iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS M 1) (colS P 0) / 32 + P iq iq *
    M iq ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + P iq iq *
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 1) / 8 + P iq iq *
    M iq ip * path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) / 16 + P iq iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 + P iq iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 +
    P iq iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 - P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS C 0) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS P 0) / 32 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 +
    P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 +
    P iq iq * M iq ip * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS P 1) / 8 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 -
    P iq iq * M iq ip * path1 R (-1) (rowS M 1) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 8 +
    P iq iq * M iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS C 1) / 8 - P iq iq * M iq iq * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 + P iq iq *
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS P 1) / 8 - P iq iq *
    M iq iq * path1 R (-1) (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip ip *
    C ip iq * C iq ip * P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * C ip iq *
    P iq iq * M iq ip * pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * C ip iq * P iq iq *
    M iq ip * pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C iq ip * C iq iq * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C ip ip * C iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 - C ip ip * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 - C ip ip * C iq ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 + C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip * P ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * P iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C ip ip * P iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 32 - C ip ip * P iq ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 16 + C ip ip * P iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 - C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + C ip iq * C iq ip * C iq iq * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip iq * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 - C ip iq * C iq iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 - C ip iq * P iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * P iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C ip iq * P iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 + C ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 + C iq ip * C iq iq * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C iq ip * P ip ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 + C iq ip * P ip iq * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C iq ip * P ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C iq ip * P iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 1) / 16 + C iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 + C iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq ip * P iq iq * M ip ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + C iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 1) / 16 - C iq ip * P iq iq * M ip iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 - C iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C iq ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq iq * P iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 32 - C iq iq * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 0) / 32 + P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 16 + P ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 + P ip iq * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 - P iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-1) (rowS M 1) (colS C 0) / 16 - P iq ip * P iq iq * M ip ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 32) + ci ν ^ (2 : ℕ) * (-C iq ip * P iq iq *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip *
    P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    C iq ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 1) / 4 - C iq ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 1) / 4 - C iq ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P iq iq * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - P ip ip *
    P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 -
    P ip ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 0) / 4 - P iq ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS M 1) / 8 - P iq ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 - P iq ip * P iq iq * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 + P iq iq * M ip ip * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P iq iq * M ip ip *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + P iq iq *
    M ip ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    P iq iq * M ip ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 0) / 4 + P iq iq * M ip ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 + P iq iq * M ip ip *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 - P iq iq *
    M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 -
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq iq *
    M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - P iq iq *
    M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 + P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 1) / 4 + P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - P iq iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq iq *
    M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 -
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + P iq iq * M iq ip * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq iq * M iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq iq * M iq ip *
    pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + P iq iq *
    M iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 +
    P iq iq * M iq ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + P iq iq * M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq iq * M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + P iq iq * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq iq * M iq ip * pathW (rowS M 0)
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + P iq iq * M iq ip *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 +
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 4 + P iq iq * M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq iq * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq iq * M iq ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq iq *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 -
    P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 8 +
    P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS M 1) / 4 + P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 +
    P iq iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + P iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 - P iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 -
    P iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 + P iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS C 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS C 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + P iq iq *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 + P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS P 1) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 -
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 -
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 -
    P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS P 0) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 + P iq iq *
    path1 R (-1) (rowS M 1) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 +
    P iq iq * path1 R (-1) (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-1) (rowS M 1) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 -
    P iq iq * path1 R 1 (rowS P 0) (colS C 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 8 -
    P iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 - P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 -
    C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P iq iq * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C ip ip * C iq ip * P iq iq * pathW (rowS M 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P iq iq * pathW (rowS M 1)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C ip ip * P ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 + C ip ip * P ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + C ip ip * P iq ip *
    P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 + C ip ip * P iq ip *
    P iq iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 +
    C ip ip ^ (2 : ℕ) * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 0) / 4 - C ip ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS C 0) / 4 - C ip ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 - C ip ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 - C ip ip * P iq iq * M ip ip * pathW (rowS M 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip ip * P iq iq * M ip ip *
    pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip ip * P iq iq *
    M ip ip * pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip ip *
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS C 0) / 4 + C ip ip * P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS P 1) / 4 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS M 1) / 4 - C ip ip * P iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq iq * M iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * P iq iq * M iq ip * pathW (rowS C 0)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq iq * M iq ip *
    pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip *
    P iq iq * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 -
    C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - C ip ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS C 0) / 4 + C ip ip * P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS M 1) / 4 - C ip ip * P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS C 0) / 4 - C ip ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS P 0) / 8 + C ip ip *
    P iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 - C ip ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 -
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 -
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 + C ip iq *
    C iq ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 +
    C ip iq * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 +
    C ip iq * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip iq * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip iq * P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip iq * P iq iq * M iq ip * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 - C ip iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 - C ip iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 - C ip iq * P iq iq *
    M iq ip * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 -
    C ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 0) / 4 + C ip iq * P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 - C ip iq *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 + C ip iq *
    P iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip iq *
    P iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 -
    C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 - C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 1) / 4 - C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 4 - C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq ip * P iq iq * M ip ip * pathW (rowS M 1)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq ip * P iq iq * M iq iq *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P iq iq *
    M iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C iq ip * P iq iq *
    M iq iq * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C iq ip *
    P iq iq * M iq iq * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    C iq ip * P iq iq * M iq iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 4 + C iq ip * P iq iq * M iq iq * pathW (rowS M 1) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq ip * P iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS M 1) / 4 + C iq ip * P iq iq * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C iq ip *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    C iq ip * P iq iq * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 +
    C iq ip * P iq iq * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 +
    C iq ip * P iq iq * path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 +
    C iq ip * P iq iq * path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 +
    C iq ip * P iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS M 1) / 4 + C iq ip * P iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C iq iq *
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    C iq iq * P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 -
    C iq iq * P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 + C iq iq * P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS M 1) / 4 + P ip ip * P iq iq * path1 R 1 (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P ip ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P ip ip *
    P iq iq * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P ip ip *
    P iq iq * path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P ip ip *
    P iq iq * path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 + P ip iq *
    P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 +
    P ip iq * P iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 +
    P iq ip * P iq iq * M ip iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 8 + P iq ip * P iq iq * M ip iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) / 8 + P iq ip * P iq iq * M ip iq * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P iq ip * P iq iq * M ip iq * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip * P iq iq *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + P iq ip * P iq iq *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 - P iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 8 + P iq ip *
    P iq iq * path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 8 - P iq iq *
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 - P iq iq *
    M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P iq iq *
    M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P iq iq *
    M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P iq iq * M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 -
    P iq iq * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 +
    P iq iq * M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 -
    P iq iq * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P iq iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 - P iq iq *
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P iq iq * M ip iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 8 - P iq iq * M ip iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS C 0) / 8 - P iq iq * M ip iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 0) / 8 - P iq iq * M ip iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 + P iq iq * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 - P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS P 0) / 8 - P iq iq *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS P 0) / 8 + P iq iq *
    M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 - P iq iq *
    M iq ip * M iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 -
    P iq iq * M iq ip * M iq iq * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 4 - P iq iq * M iq ip * M iq iq * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 1) / 4 - P iq iq * M iq ip * M iq iq * pathW (rowS M 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 - P iq iq *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) (rowS M 1) (colS P 0) / 8 +
    P iq iq * M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 -
    P iq iq * M iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS M 1) (colS P 1) / 4 -
    P iq iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 -
    P iq iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 -
    P iq iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    P iq iq * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-1) (rowS M 1) (colS P 0) / 8 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 -
    P iq iq * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 -
    P iq iq * M iq ip * path1 R (-1) (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 + P iq iq *
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 +
    P iq iq * M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P iq iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 4 - P iq iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS P 1) / 4 + P iq iq * M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 + P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 - C ip ip *
    C ip iq * C iq ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * C ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 0) / 4 + C ip ip * C iq ip * P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - C ip ip * C iq ip * P iq iq * M iq iq * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * P iq iq * M ip iq *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq iq * M ip iq *
    M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip ip * P iq iq *
    M iq ip * M iq iq * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip iq *
    C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 0) / 4 +
    C ip iq * P ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 0) / 4 + C iq ip * C iq iq * P iq iq * M ip ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - C iq ip * C iq iq * P iq iq * M iq iq * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P ip iq * P iq iq * M ip ip *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C iq ip * P ip iq * P iq iq *
    M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P ip iq *
    P iq iq * M iq iq * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C iq iq *
    P iq iq * M ip iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS P 0) / 8 +
    C iq iq * P iq iq * M iq ip * M iq iq * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS P 1) / 4 + P ip iq * P iq iq * M ip ip * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1)] (colS C 0) / 4) + ci ν * (-P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - P iq iq *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P iq iq * pathW (rowS M 1)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    P iq iq * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - P iq iq * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip ^ (3 : ℕ) * P iq iq * pathW (rowS M 1)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P iq iq *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) *
    P iq iq * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip *
    P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 +
    C ip ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * P iq iq * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 +
    C ip ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P iq iq * pathW (rowS M 1) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 +
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + P iq iq *
    M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 +
    P iq iq * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + P iq iq * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + P iq iq * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + P iq iq * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 + P iq iq * pathSq R (-1) (rowS M 1) (colS C 1) *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS C 1) *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS C 1) *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 2 + P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 2 +
    P iq iq * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 -
    C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P iq iq * M iq ip * pathW (rowS M 1)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C ip ip * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 1) / 2 - C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C ip ip * P iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * P iq iq * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * P iq iq * pathSq R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 -
    C ip ip * P iq iq * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 2 - C ip ip * P iq iq * pathSq R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 2 - C ip ip * P iq iq * pathSq R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 2 - C ip ip * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 2 +
    C iq iq ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS M 1)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq iq *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq iq *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C iq iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 - P ip iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip iq *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 -
    P ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 - P ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip iq *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 0) / 2 - P ip iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P iq iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    P iq iq * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - P iq iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - P iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq iq * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 - P iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 - P iq iq *
    M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 - P iq iq *
    M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 -
    P iq iq * M iq ip * pathSq R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 2 + C ip ip * C iq iq * P iq iq * M iq ip *
    pathW (rowS M 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * P ip iq * P iq iq *
    M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C iq iq * P ip iq *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4d` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4d ν R C P M =
      P iq iq * solveR ν R (-3) (M *ᵥ resC4m1 ν R C P M) iq := by
  rw [resB6x4d]
  · rw [resC4m1, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (925): the contributions listed in
`resB6x4e_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (2 : ℕ) * C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * C iq ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq ^ (2 : ℕ) * C iq ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip iq * C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip iq * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq * P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - C iq ip * C iq iq ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq ip * P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 + C iq ip * P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq ip * P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip ip * C ip iq * C iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C ip iq * C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq ip * C iq iq * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 128 - 3 * C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 + 3 * C ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - C ip iq * C iq ip * C iq iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq * P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - 9 * C ip iq * P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 + C ip iq * P iq ip * M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 + 3 * C ip iq * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - 3 * C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 + C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - 3 * C iq ip * P ip iq * M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - 17 * C iq ip * P ip iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - C iq ip * P iq iq * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - C iq ip * P iq iq * M ip iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 128 + 3 * C iq iq * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - 3 * C iq iq * P iq ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64) + ci ν ^ (3 : ℕ) * (C ip ip ^ (2 : ℕ) * C iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + C ip iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) ^ (2 : ℕ) / 8 + C ip iq * M iq ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip * C iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 + M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 -
    M ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip ip *
    C ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip *
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C ip ip * C ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C ip ip * C iq ip * C iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 +
    C ip ip * C iq ip * M ip iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 +
    C ip ip * C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + C ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip *
    P iq ip * M ip ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - 3 * C ip ip *
    P iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 32 + C ip ip *
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 32 + C ip ip *
    P iq iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + C ip ip *
    M ip ip * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 + C ip ip *
    M ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 64 + C ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip *
    M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C ip ip * M iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 +
    C ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    C iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip iq *
    C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C ip iq * C iq ip * path1 R 1 (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C ip iq * C iq iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 -
    C ip iq * C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq *
    P iq ip * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 - C ip iq *
    P iq ip * path1 R 1 (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 -
    C ip iq * P iq ip * path1 R 1 (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 +
    C ip iq * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq * M ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 32 - C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq *
    M ip ip * path1 R 1 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M ip ip * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M ip ip * path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + 3 *
    C ip iq * M iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 32 -
    C ip iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq *
    M iq ip * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq *
    M iq ip * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M iq ip * path1 R 1 (rowS M 1) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C ip iq * M iq ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 1) / 8 - C ip iq *
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M iq iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq *
    M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * C iq iq * M ip iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 -
    C iq ip * C iq iq * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq ip * C iq iq * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq ip * P ip ip * M iq iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq ip *
    P ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    P ip iq * path1 R 1 (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq ip *
    P ip iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 +
    C iq ip * P ip iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - 3 * C iq ip * P iq ip * M ip iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P iq iq * M ip ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq iq * M iq iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + 3 * C iq ip *
    M ip ip * M ip iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 32 + C iq ip *
    M ip ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 - C iq ip *
    M ip ip * path1 R 1 (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C iq ip * M ip ip * path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + 7 * C iq ip *
    M ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 32 - C iq ip *
    M ip iq * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 32 + C iq ip *
    M ip iq * path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M ip iq * path1 R 1 (rowS C 1) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C iq ip * M ip iq * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M ip iq * path1 R 3 (rowS M 1) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C iq ip * M ip iq * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq ip *
    M iq iq * path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M iq iq * path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    C iq ip * M iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C iq iq * P ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq iq * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq iq *
    P iq ip * M ip ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + 3 * C iq iq *
    P iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 32 - C iq iq *
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 32 - C iq iq *
    P iq iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - C iq iq *
    M ip ip * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 - C iq iq *
    M ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 64 - C iq iq *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq iq *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq iq *
    M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    C iq iq * M iq ip * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 -
    C iq iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - P ip ip *
    M ip ip * path1 R 1 (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + P ip ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 -
    P ip ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + P ip ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P ip ip * M ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - P ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 - P ip ip *
    M ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 32 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + 3 *
    P ip ip * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 + 3 * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 32 - P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 + 3 * P ip ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 32 -
    P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    3 * P ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - P ip iq * M ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - P ip iq *
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    P ip iq * M ip ip * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    P ip iq * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + P ip iq * M iq ip * M iq iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + P ip iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    P ip iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    P ip iq * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + P ip iq *
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + P iq ip *
    M ip ip * M ip iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 - P iq ip *
    M ip ip * path1 R 1 (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + P iq ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    P iq ip * M ip ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    P iq ip * M ip ip * path1 R 3 (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 -
    P iq ip * M ip iq * M iq iq * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 +
    P iq ip * M ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P iq ip * M ip iq * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + P iq ip * M ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P iq ip * M ip iq * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 - P iq ip *
    M iq iq * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + M ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip *
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 - M ip ip *
    M ip iq * path1 R 1 (rowS P 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + M ip ip *
    M ip iq * path1 R (-1) (rowS P 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    M ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    M ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip *
    M iq ip * path1 R (-3) (rowS P 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    M ip iq * M iq ip * path1 R 3 (rowS C 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 +
    3 * M ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - M ip iq * M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + 3 * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 32 - M ip iq *
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 - M ip iq *
    M iq iq * path1 R 1 (rowS P 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 16 + M iq ip *
    M iq iq * path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    M iq ip * M iq iq * path1 R (-3) (rowS P 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4) + ci ν ^ (2 : ℕ) * (M ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 + M ip ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * P iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 - C ip ip *
    M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 -
    C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    C ip iq * C iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 + C ip iq * P iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS M 0) / 8 - C ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 -
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    C ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 -
    C ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 -
    C ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + C iq ip * C iq iq * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * C iq iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip *
    P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 +
    C iq ip * P ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 0) / 4 + C iq ip * P iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS M 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq ip * M ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C iq ip *
    M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    C iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    C iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + C iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 -
    C iq ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 +
    C iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 -
    C iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 - C iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 + C iq iq * P iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 + C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 +
    C iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + C iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 +
    C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + P ip ip * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 +
    P ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - P ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 -
    P ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 + P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    P ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 +
    P ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 - P iq ip * M ip ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 - P iq ip * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq ip *
    M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    P iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 8 + P iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 8 + P iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 - P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 +
    P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 - P iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 -
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 + M ip ip * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + M ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 - M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 - M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 +
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 + M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 -
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 - M ip iq * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 - M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 -
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 -
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 - M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 -
    M ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS P 1) / 4 - M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + M iq ip * path1 R 3 (rowS C 0) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 -
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 +
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 - M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 +
    M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 - M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 -
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) / 4 -
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 - path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) / 8 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 4 + path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip *
    C ip iq * C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 +
    C ip ip * C ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * C ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * C iq ip *
    C iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip *
    C iq ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 +
    C ip ip * C iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 + C ip ip * C iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 - C ip ip * P ip ip *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip *
    P ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 - C ip ip *
    P ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 -
    C ip ip * P ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * P iq ip * M ip ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip * P iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 - C ip ip * P iq ip *
    M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 8 + C ip ip *
    P iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + C ip ip *
    P iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 -
    C ip ip * M ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 4 + C ip ip * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) / 4 + C ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip *
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 +
    C ip ip * M ip iq * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS C 1) (colS C 0) / 4 +
    C ip ip * M ip iq * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 3 (rowS M 1) (colS P 0) / 4 +
    C ip ip * M ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip ip * M iq ip * M iq iq * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 - C ip iq * C iq ip * C iq iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip iq *
    C iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 +
    C ip iq * C iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip iq * C iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip iq * C iq iq *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip iq *
    P iq ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 +
    C ip iq * P iq ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 - C ip iq * P iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 8 + C ip iq * P iq iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip iq * M ip ip * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 - C ip iq * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 0) / 4 + C ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 -
    C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 +
    C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 1) (colS P 1) / 4 -
    C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 + C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C iq ip *
    C iq iq * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 +
    C iq ip * P ip ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 8 - C iq ip * P ip iq * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 4 + C iq ip * P ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P iq ip * M ip iq * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 8 + C iq ip * P iq iq * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P iq iq *
    M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C iq ip *
    P iq iq * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 -
    C iq ip * M ip ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 8 - C iq ip * M ip ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS P 1) / 4 - C iq ip * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 8 +
    C iq ip * M ip iq * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 8 + C iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq iq *
    P iq ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 +
    C iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 16 + C iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 8 -
    P ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 - P ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 8 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P ip iq *
    M ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 -
    P ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 4 + P ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 + P ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 +
    P iq ip * M ip ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 8 + P iq ip * M ip ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 16 + P iq ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 8 + P iq ip *
    M ip iq * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 8 - P iq iq *
    M ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 +
    P iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 4 + P iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 1) / 4 + P iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS C 0) (colS P 1) / 4 + M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 1) / 4 - M ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS P 0) / 8 +
    M ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS C 1) (colS P 1) / 4 -
    M ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS C 0) / 8 + M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip *
    M iq iq * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS P 1) / 4 -
    M iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 4) + ci ν * (C iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 1) / 2 + C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 + P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + P iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 1) / 4 + P iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 - M ip ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS P 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 +
    path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 1) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, C.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0)
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂,
    R 3] (colS P 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 -
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 -
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 -
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 -
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 -
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 -
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
    C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * C iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 -
    C ip ip * P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 - C ip ip * P iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 -
    C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 +
    C ip ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 2 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 + C ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * pathSq R (-1) (rowS C 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 - C ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    C ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
    C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 + C ip ip *
    pathSq R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 -
    C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 - C ip iq * C iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip iq * C iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    C ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 2 + C ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 +
    C ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 2 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C iq ip * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 +
    C iq ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * M ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    C iq ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 - C iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 -
    C iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - P iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 -
    P iq ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * M ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 -
    P iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 1) / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - M ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 +
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS C 0) / 4 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 4 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + M iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 +
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS P 1) / 2 + M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 2 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 - M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 +
    M iq ip * pathSq R (-3) (rowS C 1) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 + M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 + M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 +
    M iq ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 - M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 -
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 +
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 2 + path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 2 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 + path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 +
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 +
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 2 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 + C ip ip * C ip iq *
    C iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) - C ip ip *
    C ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 0) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * P iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    P iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 1) / 2 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS P 1) / 2 - C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip iq * C iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip iq * P ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip iq *
    P iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 0) / 2 - C iq ip * C iq iq * M ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * C iq iq * M iq iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * P ip iq * M ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip *
    P ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 1) / 2 + C iq ip * P ip iq * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq iq * P iq iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq iq * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 0) / 4 - C iq iq *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS P 1) / 2 - C iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C iq iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - P ip iq * M ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS C 0) / 2 - P ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    P ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS C 0) / 2) + (pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) - path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) - path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) - path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) + 2 * C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + 2 * C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C iq iq ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    P ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), R (-1)] (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) + M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 0) + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) + M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) *
    pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq *
    M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    2 * C ip ip * P ip iq * M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1), R (-1)] (colS M 0) - C iq iq * P ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4e` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4e ν R C P M =
      rowS P 1 ⬝ᵥ (fun y => solveR ν R (-3) (M *ᵥ resC4m1 ν R C P M) (Sum.inr y)) := by
  rw [resB6x4e]
  · rw [resC4m1, mulVec_elim, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `b₆`** (251 + 271 + 369): the contributions listed in
`resB6x4f_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resB6x4f (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-5 * C ip ip * C ip iq ^ (2 : ℕ) * P iq ip * M iq ip ^ (2 : ℕ) / 256 +
    C ip ip * C iq ip ^ (2 : ℕ) * P iq ip * M ip iq ^ (2 : ℕ) / 256 + C ip ip * P ip ip * P iq ip *
    M ip ip ^ (3 : ℕ) / 192 - C ip ip * P iq ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M ip iq / 256 -
    C ip ip ^ (3 : ℕ) * P iq ip * M ip iq * M iq ip / 1024 + C ip ip * P iq ip ^ (2 : ℕ) *
    M ip iq ^ (2 : ℕ) * M iq ip / 1024 - C ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    M iq iq ^ (2 : ℕ) / 512 + C ip ip * C ip iq * C iq ip * P iq ip * M ip ip ^ (2 : ℕ) / 256 + 3 *
    C ip ip * C ip iq * C iq ip * P iq ip * M iq iq ^ (2 : ℕ) / 256 - 11 * C ip ip ^ (2 : ℕ) *
    C ip iq * P iq ip * M ip ip * M iq ip / 512 + 3 * C ip ip ^ (2 : ℕ) * C ip iq * P iq ip *
    M iq ip * M iq iq / 512 - 5 * C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * M ip ip * M ip iq / 512 +
    3 * C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * M ip iq * M iq iq / 512 - C ip ip *
    C iq iq ^ (2 : ℕ) * P iq ip * M ip iq * M iq ip / 1024 + C ip ip ^ (2 : ℕ) * C iq iq * P iq ip *
    M ip iq * M iq ip / 512 + 3 * C ip ip * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq ip / 128 -
    C ip ip * P ip iq * P iq ip * M ip iq * M iq ip ^ (2 : ℕ) / 256 - C ip ip * P ip iq * P iq ip *
    M iq ip * M iq iq ^ (2 : ℕ) / 128 + C ip ip * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    M iq iq / 128 - 3 * C ip ip * C ip iq * C iq ip * P iq ip * M ip iq * M iq ip / 256 + 11 *
    C ip ip * C ip iq * C iq iq * P iq ip * M ip ip * M iq ip / 512 - 3 * C ip ip * C ip iq *
    C iq iq * P iq ip * M iq ip * M iq iq / 512 + 5 * C ip ip * C iq ip * C iq iq * P iq ip *
    M ip ip * M ip iq / 512 - 3 * C ip ip * C iq ip * C iq iq * P iq ip * M ip iq * M iq iq / 512 +
    C ip ip * P ip ip * P iq ip * M ip ip * M ip iq * M iq ip / 1152 - 5 * C ip ip * P ip ip *
    P iq ip * M ip iq * M iq ip * M iq iq / 576 - C ip ip * P ip iq * P iq ip * M ip ip * M iq ip *
    M iq iq / 64 + C ip ip * P iq ip * P iq iq * M ip iq * M iq ip * M iq iq / 128) +
    ci ν ^ (4 : ℕ) * (C ip ip ^ (2 : ℕ) * C ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 + C ip ip ^ (2 : ℕ) * C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 + 3 * C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 128 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 0) / 64 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS C 0) / 128 + C ip ip * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 128 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) / 64 + 3 * C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 128 + C ip ip * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 + 3 * C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 128 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 0) / 64 - C ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 + C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 256 + C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 256 - C ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) / 256 + C ip ip ^ (2 : ℕ) * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 256 + C ip ip ^ (2 : ℕ) * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 256 - C ip ip * P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 128 - C ip ip * C ip iq * C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + C ip ip * C ip iq * C iq ip * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 64 - C ip ip * C ip iq * C iq iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 + 3 * C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 - C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 64 + 3 * C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 128 - C ip ip * C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 64 - C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 128 + 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 128 - C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 64 + 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 128 + 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 128 + 3 * C ip ip * C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 + 3 * C ip ip * C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 128 - C ip ip * C iq ip * C iq iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 + C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 64 + C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 128 + C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 64 + C ip ip * C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 128 + C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 128 + C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-3) (rowS C 0) (colS M 0) / 64 - C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 128 + C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 128 + C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 64 - C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) / 128 - C ip ip * C iq ip * P iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS M 1) / 128 - C ip ip * C iq ip * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 1) / 128 - C ip ip * C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 256 - C ip ip * C iq iq * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 256 - C ip ip * C iq iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 256 - C ip ip * C iq iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 256 + C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 64 - C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 96 - C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 192 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 128 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 192 - C ip ip * P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 + 5 * C ip ip * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 1152 - C ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 - C ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 128 - C ip ip * P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 128 + C ip ip * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 128 - C ip ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 128 + C ip ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 128 + C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 128 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 64 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 128 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 128 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 64 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 64 + C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 128 + 3 * C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 128 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 1) / 64 + 3 * C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 128 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) / 64 + 3 * C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 128 - C ip ip * P iq ip * M ip ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) / 64 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 256 + C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 0) / 128 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 256 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 256 + C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 128 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 256 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 256 + C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 128 - C ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 256 - C ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 128 - C ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 128 - C ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 128 + 3 * C ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS C 1) / 128 + 3 * C ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 128 + 3 * C ip ip * P iq ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 128) + ci ν ^ (3 : ℕ) * (-C ip ip * P iq ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 64 - C ip ip ^ (2 : ℕ) * C ip iq * P iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip * C ip iq * P iq ip *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 32 + C ip ip * C ip iq * P iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 32 + C ip ip * C ip iq * P iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 32 + C ip ip ^ (2 : ℕ) * C iq ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * C iq ip * P iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 32 - C ip ip * C iq ip * P iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 32 - C ip ip * C iq ip * P iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 32 - C ip ip * P ip ip * P iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P ip ip * P iq ip *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 96 + C ip ip * P ip iq * P iq ip *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 64 - C ip ip ^ (2 : ℕ) * P iq ip *
    M ip ip * pathSq R (-1) (rowS C 0) (colS M 0) / 32 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    pathSq R (-3) (rowS C 0) (colS M 0) / 32 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 32 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 32 + C ip ip * P iq ip * M ip ip *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 32 + C ip ip ^ (2 : ℕ) * P iq ip *
    M ip iq * pathSq R (-1) (rowS C 1) (colS M 0) / 64 + C ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 64 + C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 64 - C ip ip * P iq ip * M ip iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 64 - C ip ip * P iq ip * M iq ip *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 64 - C ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 64 + C ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 0) (colS M 0) / 32 + C ip ip *
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 0) / 32 +
    C ip ip * P iq ip * path1 R (-3) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + C ip ip * P iq ip *
    path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip *
    P iq ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 32 - C ip ip *
    P iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 0) / 64 -
    C ip ip * P iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 64 -
    C ip ip * P iq ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) / 32 -
    C ip ip * P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C ip ip * P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 - C ip ip * P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 64 + C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 64 - C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 64 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS M 0) / 64 - C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 32 - C ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 32 + C ip ip *
    P iq ip * path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 32 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 + C ip ip * C ip iq * C iq ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 0) / 32 - C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 32 - C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 32 - C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 32 - C ip ip * C iq ip * P iq ip * M ip ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 32 - C ip ip * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 32 + C ip ip * C iq ip * P iq ip * M iq iq *
    pathSq R (-3) (rowS C 0) (colS M 1) / 32 + C ip ip * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 32 + C ip ip * C iq iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 64 + C ip ip * C iq iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 64 - C ip ip * P ip ip * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 96 + C ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 64 - C ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 64 + C ip ip * P iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 32 - C ip ip * P iq ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS C 0) (colS C 0) / 64 + C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 64 - C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS P 0) / 64 + C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 64 - C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 0) (colS M 0) / 64 + C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 64 - C ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS C 0) (colS C 1) / 32 - C ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 1) / 32 - C ip ip * P iq ip * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 1) / 32) + ci ν ^ (2 : ℕ) * (-C ip ip ^ (3 : ℕ) * P iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P iq ip *
    pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 + C ip ip ^ (2 : ℕ) *
    P iq ip * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 16 +
    C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) / 16 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 - C ip ip * P iq ip * pathW (rowS C 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 16 - C ip ip * P iq ip *
    pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 16 -
    C ip ip * P iq ip * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 16 - C ip ip * P iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 16 - C ip ip * P iq ip * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 - C ip ip * P iq ip * pathW (rowS M 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 16 - C ip ip * P iq ip *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 16 - C ip ip *
    P iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 16 -
    C ip ip * P iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 16 - C ip ip * P iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * P iq ip * M iq ip * pathW (rowS C 0)
    [R (-3), R (-3), R (-3)] (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 16 + C ip ip * P iq ip * M iq ip *
    pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 16 + C ip ip * P iq ip *
    M iq ip * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 16 + C ip ip *
    P iq ip * M iq ip * pathW (rowS C 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 16 +
    C ip ip * P iq ip * M iq ip * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 16 + C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 16 + C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 16 + C ip ip * P iq ip * M iq ip * pathW (rowS M 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 16 + C ip ip * P iq ip * M iq ip *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 16 + C ip ip * P iq ip *
    M iq ip * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 16 + C ip ip *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 16 +
    C ip ip * P iq ip * M iq ip * pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 16 + C ip ip * P iq ip * M iq ip * pathW (rowS P 0) [R (-5), R (-5),
    M.toBlocks₂₂, R (-3)] (colS M 1) / 16 + C ip ip * P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C ip ip *
    P iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 +
    C ip ip * P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 +
    C ip ip * P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 16 +
    C ip ip * P iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 +
    C ip ip * P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * C iq iq * P iq ip * M iq ip *
    pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 16 - C ip ip * C iq iq * P iq ip *
    M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 16 - C ip ip * P ip iq *
    P iq ip * M iq ip * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 16)) +
  (ci ν ^ (5 : ℕ) * (-C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * M ip ip ^ (2 : ℕ) / 64 + C ip ip *
    P iq ip * P iq iq * M ip ip ^ (3 : ℕ) / 192 - C ip ip * P iq ip * P iq iq *
    M iq iq ^ (3 : ℕ) / 64 + C ip ip ^ (3 : ℕ) * P iq iq * M ip ip * M iq ip / 32 + C ip ip *
    P iq iq ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * M iq ip / 128 + C ip ip * P iq iq ^ (2 : ℕ) * M ip iq *
    M iq ip ^ (2 : ℕ) / 64 - C ip ip ^ (3 : ℕ) * P iq iq * M iq ip * M iq iq / 32 + 3 * C ip ip *
    P iq iq ^ (2 : ℕ) * M iq ip * M iq iq ^ (2 : ℕ) / 128 + C ip ip * C iq ip * C iq iq * P iq iq *
    M ip ip ^ (2 : ℕ) / 64 - 5 * C ip ip * C iq ip ^ (2 : ℕ) * P iq iq * M ip ip * M ip iq / 128 +
    C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * M ip ip * M iq iq / 32 + 3 * C ip ip ^ (2 : ℕ) *
    C iq ip * P iq iq * M ip iq * M iq ip / 256 + 7 * C ip ip * C iq ip ^ (2 : ℕ) * P iq iq *
    M ip iq * M iq iq / 128 - C ip ip ^ (2 : ℕ) * C iq iq * P iq iq * M ip ip * M iq ip / 16 +
    C ip ip * C iq iq ^ (2 : ℕ) * P iq iq * M ip ip * M iq ip / 32 - C ip ip * C iq iq ^ (2 : ℕ) *
    P iq iq * M iq ip * M iq iq / 32 + C ip ip ^ (2 : ℕ) * C iq iq * P iq iq * M iq ip *
    M iq iq / 16 + C ip ip * P ip ip * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 64 - C ip ip *
    P ip ip * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 128 - C ip ip * P ip ip * P iq iq * M iq ip *
    M iq iq ^ (2 : ℕ) / 32 + C ip ip * P ip iq * P iq iq * M ip ip * M iq ip ^ (2 : ℕ) / 8 -
    C ip ip * P ip iq * P iq iq * M iq ip ^ (2 : ℕ) * M iq iq / 8 - C ip ip * P iq ip * P iq iq *
    M ip ip ^ (2 : ℕ) * M iq iq / 64 + C ip ip * P iq ip * P iq iq * M ip ip *
    M iq iq ^ (2 : ℕ) / 32 - C ip ip * P iq iq ^ (2 : ℕ) * M ip ip * M iq ip * M iq iq / 64 - 3 *
    C ip ip * C ip iq * C iq ip * P iq iq * M ip ip * M iq ip / 128 + 7 * C ip ip * C ip iq *
    C iq ip * P iq iq * M iq ip * M iq iq / 128 - C ip ip * C iq ip * C iq iq * P iq iq * M ip ip *
    M iq iq / 32 - 3 * C ip ip * C iq ip * C iq iq * P iq iq * M ip iq * M iq ip / 256 + C ip ip *
    P iq ip * P iq iq * M ip ip * M ip iq * M iq ip / 1152 - C ip ip * P iq ip * P iq iq * M ip iq *
    M iq ip * M iq iq / 1152) + ci ν ^ (4 : ℕ) * (-C ip ip ^ (3 : ℕ) * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip ip * C iq ip ^ (2 : ℕ) * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C ip ip * C iq iq ^ (2 : ℕ) * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 1) (colS C 0) / 32 + C ip ip ^ (2 : ℕ) * P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS P 0) / 32 - C ip ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 32 - C ip ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS M 0) / 32 + C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + 3 * C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 + C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 - C ip ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - 3 * C ip ip * C ip iq * C iq ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 8 + C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 + C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + 3 * C ip ip * C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 + C ip ip * C iq ip * P iq iq * M ip iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + 3 * C ip ip * C iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + C ip ip * C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + 3 * C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 + C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + 3 * C ip ip * C iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C ip ip * C iq iq * P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 - C ip ip * C iq iq * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + C ip ip * C iq iq * P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * C iq iq * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * P ip ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - C ip ip * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 96 - C ip ip * P iq ip * P iq iq * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 48 + C ip ip * P iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - 5 * C ip ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 + C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * P iq ip * P iq iq * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 36 + C ip ip * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * P iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip ip * P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 1) / 16 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip * P iq iq * M ip ip * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 + C ip ip * P iq iq * M ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C ip ip * P iq iq * M ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C ip ip * P iq iq * M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + 3 * C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 0) / 64 + C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + 3 * C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 + C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + 3 * C ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 + C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS C 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) / 16 + C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 + C ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 8) + ci ν ^ (3 : ℕ) * (C ip ip ^ (3 : ℕ) * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P iq iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P iq iq ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * C iq ip *
    P iq iq * pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C iq ip * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 + C ip ip * C iq ip * P iq iq *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 - C ip ip * C iq ip * P iq iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 8 + C ip ip * C iq ip * P iq iq *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 + C ip ip * C iq ip * P iq iq *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 - C ip ip * C iq ip * P iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * C iq ip * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 - C ip ip ^ (2 : ℕ) * C iq iq * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * C iq iq * P iq iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip * C iq iq * P iq iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * C iq iq * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P iq ip * P iq iq *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 - C ip ip * P iq ip * P iq iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * P iq iq * M ip ip *
    pathSq R (-3) (rowS C 1) (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P iq iq * M ip ip *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C ip ip ^ (2 : ℕ) * P iq iq *
    M iq ip * pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 16 - C ip ip * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 + C ip ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq * M iq ip *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * P iq iq *
    M iq iq * pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * P iq iq * M iq iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq * M iq iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 0) / 8 + C ip ip *
    P iq iq * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 -
    C ip ip * P iq iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 -
    C ip ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 - C ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 1) / 8 + C ip ip *
    P iq iq * path1 R (-3) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 +
    C ip ip * P iq iq * path1 R (-3) (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P iq iq *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 - C ip ip * P iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 + C ip ip *
    P iq iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 -
    C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 1) / 8 -
    C ip ip * P iq iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 +
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 - C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 1) / 8 -
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * C ip iq * C iq ip * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * C ip iq * P iq iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 0) / 8 - C ip ip * C ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 - C ip ip * C iq ip * P iq iq * M ip ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip ip * C iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * C iq ip * P iq iq * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 + C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 + C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C ip ip * P ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * P iq ip * P iq iq * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS C 0) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 - C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS C 1) (colS C 1) / 8 + C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - C ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 1) / 8) + ci ν ^ (2 : ℕ) * (-C ip ip ^ (3 : ℕ) * P iq iq *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P iq iq *
    pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) *
    P iq iq * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 +
    C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P iq iq * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P iq iq * pathW (rowS C 1) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq iq *
    pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip *
    P iq iq * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 -
    C ip ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - C ip ip * P iq iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P iq iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P iq iq * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * P iq iq * pathW (rowS M 1)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq iq *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip *
    P iq iq * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS C 1) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS C 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P iq iq * M iq ip *
    pathW (rowS C 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip ip * P iq iq *
    M iq ip * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C ip ip *
    P iq iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 +
    C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 +
    C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS M 1)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P iq iq *
    M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip ip *
    P iq iq * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 +
    C ip ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C ip ip * P iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 + C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip *
    C iq iq * P iq iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 -
    C ip ip * C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C ip ip * P ip iq * P iq iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4)) +
  (ci ν ^ (3 : ℕ) * (C ip ip * M ip ip ^ (3 : ℕ) * pathSq R (-3) (rowS P 1) (colS P 0) / 48 -
    C ip ip * C ip iq * M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 -
    C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * pathSq R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip *
    C iq ip * M ip ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS C 1) / 16 - C ip ip ^ (2 : ℕ) *
    C iq ip * M ip iq * pathSq R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C iq ip *
    M iq iq ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip * P ip ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 1) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * M ip ip *
    M iq ip * pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip * M ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS P 1) (colS P 1) / 32 - C ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 0) / 64 - C ip ip * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 1) (colS P 1) / 32 + C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 1) / 8 - 3 * C ip ip * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 1) (colS P 1) / 32 + C ip ip * C ip iq * C iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * C ip iq * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 - C ip ip * C ip iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 0) / 32 - 3 * C ip ip * C ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 0) / 32 + C ip ip * C iq ip * C iq iq * M ip iq *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 - 3 * C ip ip * C iq ip * M ip ip * M ip iq *
    pathSq R (-3) (rowS P 1) (colS C 0) / 32 - C ip ip * C iq ip * M ip ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 1) / 8 - 7 * C ip ip * C iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 1) / 32 + C ip ip * C iq ip * M ip iq * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 0) / 32 + C ip ip * C iq iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip * C iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 0) / 64 - C ip ip * C iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 0) / 32 + C ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-3) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 0) / 16 + 7 * C ip ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS P 0) / 288 + C ip ip * M ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS P 1) / 16 - C ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS P 0) / 18) + ci ν ^ (2 : ℕ) * (C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 8 - C ip ip *
    M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 0) / 8 -
    C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS P 0) / 8 - C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3),
    P.toBlocks₂₂, R (-5)] (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip * C ip iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 4 + C ip ip * C ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip ip * C ip iq *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip *
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 +
    C ip ip * C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 -
    C ip ip * C ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 4 - C ip ip * C iq ip ^ (2 : ℕ) *
    M ip iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C ip ip * C iq ip *
    M ip iq * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip ip *
    C iq ip * M ip iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 -
    C ip ip * C iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS M 1) / 4 + C ip ip * C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 8 + C ip ip *
    C iq ip * path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 8 +
    C ip ip * C iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip * C iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip *
    P ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 -
    C ip ip * P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip *
    P iq ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 8 +
    C ip ip * P iq ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 4 + C ip ip * P iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS M 1) / 8 - C ip ip * P iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 1) / 8 + C ip ip * P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 + C ip ip * P iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 4 - C ip ip * M ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 4 - C ip ip * M ip ip *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 4 - C ip ip *
    M ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 4 +
    C ip ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 -
    C ip ip * M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip ip *
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 8 -
    C ip ip * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip * M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip ip * M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 8 - C ip ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS P 0) / 24 -
    C ip ip * M ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS P 0) / 12 - C ip ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip *
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS P 1) / 8 +
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip *
    M ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS P 1) / 16 +
    C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS C 0) / 16 + C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS P 0) / 16 + C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 16 + C ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 16 + C ip ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 0) / 16 + C ip ip *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS P 0) / 12 +
    C ip ip * M ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 4 + C ip ip * M iq ip *
    M iq iq ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS P 1) / 8 + C ip ip *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 4 +
    C ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS P 1) / 4 + C ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3),
    P.toBlocks₂₂, R (-5)] (colS M 1) / 4 + C ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 16 +
    C ip ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 16 - C ip ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS P 1) / 16 +
    C ip ip * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS P 0) / 36 + C ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip *
    M iq ip * path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS P 1) / 16 +
    C ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 4 + C ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 + C ip ip *
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 4 - C ip ip *
    M iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS P 1) / 8 -
    C ip ip * C ip iq * C iq ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 4 - C ip ip * C ip iq * C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS M 0) / 4 - C ip ip * C ip iq * C iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 0) / 4 + C ip ip * C ip iq * M ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 8 + C ip ip * C ip iq * M iq ip *
    M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 8 + C ip ip * C iq ip *
    C iq iq * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C ip ip *
    C iq ip * M ip ip * M ip iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 8 +
    C ip ip * C iq ip * M ip ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS C 1) / 4 + C ip ip * C iq ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS C 1) / 8 - C ip ip * C iq ip * M ip iq * M iq iq * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS C 0) / 8 - C ip ip * C iq iq * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 16 + C ip ip * P ip ip * M ip iq *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 8 + C ip ip * P ip ip *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip *
    P ip iq * M ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 4 +
    C ip ip * P ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 0) / 4 - C ip ip * P iq ip * M ip ip * M ip iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS M 0) / 8 - C ip ip * P iq ip * M ip ip * M iq iq * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * P iq ip * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 16 + C ip ip * P iq iq * M ip ip *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * P iq iq *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 4 - C ip ip *
    P iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 +
    C ip ip * M ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS P 0) / 24 + C ip ip * M ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3)] (colS P 0) / 12) + ci ν * (C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip *
    C iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * P ip ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 -
    C ip ip * P iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 1) / 4 + C ip ip ^ (3 : ℕ) * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 1) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 +
    C ip ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip * M ip ip * pathW (rowS P 1) [R (-3),
    R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 +
    C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 0) / 2 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 4 + C ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS C 0) / 4 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 + C ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂,
    R (-5)] (colS M 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 +
    C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS C 1) / 2 + C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 + C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂,
    R (-5)] (colS M 1) / 2 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 -
    C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 -
    C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS C 0) / 4 - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS C 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS C 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS C 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS C 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS C 1) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS M 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip *
    pathSq R (-3) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 6 +
    C ip ip * pathSq R (-3) (rowS P 1) (colS P 1) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 + C ip ip * C ip iq * C iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    C ip iq * C iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 - C ip ip * C ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - C ip ip *
    C ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 +
    C ip ip ^ (2 : ℕ) * C iq ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * M ip ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C ip ip *
    C iq ip * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C ip ip ^ (2 : ℕ) * C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    C iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * P iq ip * M ip iq *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    P iq ip * M ip iq * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 +
    C ip ip * P iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 + C ip ip * P iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 -
    C ip ip * M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip * M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 -
    C ip ip * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), R (-3)] (colS C 0) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 - C ip ip * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 - C ip ip *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 0) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 0) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 - C ip ip * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 4 - C ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS C 0) / 4 - C ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS C 1) / 2 - C ip ip * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 - C ip ip *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 2 - C ip ip * M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3),
    P.toBlocks₂₂, R (-5), R (-5)] (colS M 1) / 2 - C ip ip * M iq ip * M iq iq * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 2 - C ip ip * M iq ip * M iq iq *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 - C ip ip *
    M iq ip * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3), P.toBlocks₂₂,
    R (-5)] (colS M 1) / 2 - C ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 4 -
    C ip ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS C 1) / 2 - C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 0) / 2 - C ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 0) / 4 -
    C ip ip * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS P 0) / 6 - C ip ip * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 - C ip ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS P 1) / 4 -
    C ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 0) / 2 - C ip ip * M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 0) / 2 - C ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 - C ip ip *
    M iq ip * pathSq R (-3) (rowS C 1) (colS M 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 -
    C ip ip * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 -
    C ip ip * M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS C 0) / 4 - C ip ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS P 0) / 6 - C ip ip *
    M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 2 -
    C ip ip * M iq ip * pathSq R (-3) (rowS M 1) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS P 1) / 4 - C ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C ip ip *
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 - C ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS C 1) / 2 +
    C ip ip * M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 + C ip ip * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C ip iq * C iq iq *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 0) / 2 + C ip ip * C iq ip *
    C iq iq * M ip ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
    C iq ip * C iq iq * M iq iq * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) / 2 +
    C ip ip * C iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS C 0) / 4 + C ip ip * C iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), R (-3)] (colS C 1) / 2 + C ip ip * P ip iq * M ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 0) / 2) + (-C ip ip ^ (3 : ℕ) *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip ^ (3 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (3 : ℕ) * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), R (-3)] (colS M 1) - C ip ip ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) -
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), P.toBlocks₂₂, R (-5),
    M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) +
    C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) + C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3),
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) + C ip ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) + C ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) + C ip ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * C iq iq ^ (2 : ℕ) * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), R (-3)] (colS M 1) + C ip ip ^ (2 : ℕ) *
    C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip * C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip *
    C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) - C ip ip * C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3), R (-3)] (colS M 1) - C ip ip * P ip iq *
    M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * P ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - C ip ip * P ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) - C ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) - C ip ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3), R (-3)] (colS M 1) - C ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3), R (-3)] (colS M 1) - C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW (rowS P 1) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) - C ip ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW (rowS P 1) [R (-3), R (-3),
    R (-3)] (colS M 1) - C ip ip * M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 1)
    [R (-3), R (-3), R (-3)] (colS M 1)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resB6x4f` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_q` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resB6x4f_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resB6x4f ν R C P M =
      -(P iq ip * solveR ν R (-3) (C ip ip • resC4m3 ν R C P M) ip) + -(P iq iq * solveR ν R (-3)
      (C ip ip • resC4m3 ν R C P M) iq) + -(rowS P 1 ⬝ᵥ (fun y => solveR ν R (-3) (C ip ip • resC4m3
      ν R C P M) (Sum.inr y))) := by
  rw [resB6x4f]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [resC4m3, elim_smul, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field
  · rw [resC4m3, elim_smul, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field
  · rw [resC4m3, elim_smul, solveR_m3]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

end powerlib.ParametricResonance.ModalSixthExpandedB4
