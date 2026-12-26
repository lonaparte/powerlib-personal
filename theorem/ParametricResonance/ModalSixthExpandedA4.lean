import theorem.ParametricResonance.ModalSixthConjugates
import theorem.Dynamics.PolyIdentityField

/-! # Block cores at sixth order: part 4 of the shift `a₆` as an expanded sum of path words

`ModalSixthOrder.resA6` states the sixth-order shift `a₆` of a block core in resolvent form
as the pair projection `(X c₅(m))_p` of the fifth-order harmonics `c₅(m) = solveR ν R m (t₁ + ⋯)`.
`ModalSixthExpanded` distributes it into the contributions of the terms `t` of the right-hand
sides, each split into the critical rows (`X_{pp} c₅(m)_p`, `X_{pq} c₅(m)_q`) and the stable
row (`X_{p·} c₅(m)_y`). This file is part 4 of that expansion (4915 monomials): each group
is one polynomial in the critical entries `X_ab` (`X = C, A₊, A₋`), the critical unit `(jν)⁻¹`
and the path words `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`,
`ModalFourthOrder.pathW`) through at most five resolvents `R(m) = (jmν − A_s)⁻¹`.

* `resA6x4a`, `resA6x4b`, `resA6x4c`, `resA6x4d`, `resA6x4e`: the groups of monomials (definitions).
* `resA6x4a_eq`, `resA6x4b_eq`, `resA6x4c_eq`, `resA6x4d_eq`, `resA6x4e_eq`: each group is the sum
  of its contributions (proof: the harmonics in resolvent form,
  the conjugated harmonics `ModalSixthConjugates.cjS_…`, the solve by parts, distribution of
  `mulVec` and `dotProduct`, and `ring`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)` and modal
  matrices `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* The whole coefficient: `ModalSixthExpanded.resA6_expanded`.
* Generic mathematics; no model family.

Source: the wave-15 question of this library (`a₆` as an expanded sum of path words, left open in
`theorem/ParametricResonance/ModalSixthOrder.lean`, Scope); symbolic evaluation of the harmonic
recursion with non-commuting path words (checked numerically outside the library against a direct
recursion, `|Y| = 3`, random real harmonic data; proved here by `ring`);
`ModalSixthOrder.resA6`, `ModalSixthConjugates.solveR_p1`, `ModalThirdOrder.mulVec_elim`
(`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalSixthConjugates.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`).

Results.
* `resA6x4a`, `resA6x4b`, `resA6x4c`, `resA6x4d`, `resA6x4e` — groups of monomials of `a₆`
  (definitions).
* `resA6x4a_eq`, `resA6x4b_eq`, `resA6x4c_eq`, `resA6x4d_eq`, `resA6x4e_eq` — each group is the sum
  of its contributions.

Corrections.
None: an expansion of `ModalSixthOrder.resA6` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedA4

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
/-- **A group of the monomials of `a₆`** (885): the contributions listed in
`resA6x4a_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resA6x4a (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-P ip ip ^ (3 : ℕ) * M ip ip ^ (3 : ℕ) / 96 + 5 * C ip iq ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) / 128 - C iq ip ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) *
    M ip iq ^ (2 : ℕ) / 128 + C ip ip ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 512 -
    C ip iq * C iq ip * P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) / 128 - 3 * C ip iq * C iq ip *
    P ip ip ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) / 128 + C iq iq ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) * M ip iq *
    M iq ip / 512 - P ip ip * P ip iq * P iq ip * M ip ip ^ (3 : ℕ) / 192 + P ip ip * P ip iq *
    P iq ip * M iq iq ^ (3 : ℕ) / 64 - P ip ip * P ip iq ^ (2 : ℕ) * M ip ip *
    M iq ip ^ (2 : ℕ) / 8 - P ip ip ^ (2 : ℕ) * P ip iq * M ip ip ^ (2 : ℕ) * M iq ip / 16 +
    P ip ip ^ (2 : ℕ) * P ip iq * M ip iq * M iq ip ^ (2 : ℕ) / 64 + P ip ip * P ip iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) * M iq iq / 8 + 3 * P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    M iq iq ^ (2 : ℕ) / 64 + P ip ip ^ (2 : ℕ) * P iq ip * M ip ip ^ (2 : ℕ) * M ip iq / 128 -
    P ip ip ^ (2 : ℕ) * P iq ip * M ip iq ^ (2 : ℕ) * M iq ip / 512 + P ip ip ^ (2 : ℕ) * P iq ip *
    M ip iq * M iq iq ^ (2 : ℕ) / 256 - P ip ip ^ (3 : ℕ) * M ip ip * M ip iq * M iq ip / 576 + 5 *
    P ip ip ^ (3 : ℕ) * M ip iq * M iq ip * M iq iq / 288 + 11 * C ip ip * C ip iq *
    P ip ip ^ (2 : ℕ) * M ip ip * M iq ip / 256 - 3 * C ip ip * C ip iq * P ip ip ^ (2 : ℕ) *
    M iq ip * M iq iq / 256 + C ip ip * C iq ip * P ip ip * P ip iq * M ip ip ^ (2 : ℕ) / 64 + 5 *
    C ip ip * C iq ip * P ip ip ^ (2 : ℕ) * M ip ip * M ip iq / 256 - 3 * C ip ip * C iq ip *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq iq / 256 - C ip ip * C iq iq * P ip ip ^ (2 : ℕ) * M ip iq *
    M iq ip / 256 - C ip ip ^ (2 : ℕ) * P ip ip * P ip iq * M ip ip * M iq ip / 32 +
    C ip ip ^ (2 : ℕ) * P ip ip * P ip iq * M iq ip * M iq iq / 32 + 3 * C ip iq * C iq ip *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 128 - 11 * C ip iq * C iq iq * P ip ip ^ (2 : ℕ) *
    M ip ip * M iq ip / 256 + 3 * C ip iq * C iq iq * P ip ip ^ (2 : ℕ) * M iq ip * M iq iq / 256 -
    C iq ip * C iq iq * P ip ip * P ip iq * M ip ip ^ (2 : ℕ) / 64 - 5 * C iq ip * C iq iq *
    P ip ip ^ (2 : ℕ) * M ip ip * M ip iq / 256 + 3 * C iq ip * C iq iq * P ip ip ^ (2 : ℕ) *
    M ip iq * M iq iq / 256 + 5 * C iq ip ^ (2 : ℕ) * P ip ip * P ip iq * M ip ip * M ip iq / 128 -
    7 * C iq ip ^ (2 : ℕ) * P ip ip * P ip iq * M ip iq * M iq iq / 128 - C iq iq ^ (2 : ℕ) *
    P ip ip * P ip iq * M ip ip * M iq ip / 32 + C iq iq ^ (2 : ℕ) * P ip ip * P ip iq * M iq ip *
    M iq iq / 32 - P ip ip * P ip iq * P iq ip * M ip ip * M iq iq ^ (2 : ℕ) / 32 + P ip ip *
    P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq iq / 64 - P ip ip * P ip iq * P iq iq *
    M ip ip ^ (2 : ℕ) * M iq ip / 128 - P ip ip * P ip iq * P iq iq * M ip iq *
    M iq ip ^ (2 : ℕ) / 64 - 3 * P ip ip * P ip iq * P iq iq * M iq ip * M iq iq ^ (2 : ℕ) / 128 +
    P ip ip ^ (2 : ℕ) * P ip iq * M ip ip * M iq ip * M iq iq / 32 - P ip ip ^ (2 : ℕ) * P iq ip *
    M ip ip * M ip iq * M iq iq / 64 - P ip ip ^ (2 : ℕ) * P iq iq * M ip iq * M iq ip *
    M iq iq / 64 - C ip ip * C iq ip * P ip ip * P ip iq * M ip ip * M iq iq / 32 - 3 * C ip ip *
    C iq ip * P ip ip * P ip iq * M ip iq * M iq ip / 256 + C ip ip * C iq iq * P ip ip * P ip iq *
    M ip ip * M iq ip / 16 - C ip ip * C iq iq * P ip ip * P ip iq * M iq ip * M iq iq / 16 + 3 *
    C ip iq * C iq ip * P ip ip * P ip iq * M ip ip * M iq ip / 128 - 7 * C ip iq * C iq ip *
    P ip ip * P ip iq * M iq ip * M iq iq / 128 + C iq ip * C iq iq * P ip ip * P ip iq * M ip ip *
    M iq iq / 32 + 3 * C iq ip * C iq iq * P ip ip * P ip iq * M ip iq * M iq ip / 256 - P ip ip *
    P ip iq * P iq ip * M ip ip * M ip iq * M iq ip / 1152 + P ip ip * P ip iq * P iq ip * M ip iq *
    M iq ip * M iq iq / 1152 + P ip ip * P ip iq * P iq iq * M ip ip * M iq ip * M iq iq / 64) +
    ci ν ^ (4 : ℕ) * (-3 * P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS C 0) / 64 - P ip ip ^ (3 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) / 32 - 3 * P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + P ip ip ^ (3 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 48 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 0) / 64 + P ip ip ^ (3 : ℕ) * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 96 - 3 * P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P ip ip * M ip ip ^ (3 : ℕ) *
    path1 R (-3) (rowS P 0) (colS P 0) / 96 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 0) (colS M 0) / 64 + P ip ip ^ (3 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 64 + P ip ip ^ (3 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 + P ip ip ^ (3 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - 5 * P ip ip ^ (3 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 576 - C ip ip * C ip iq * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 - C ip ip * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C ip ip ^ (2 : ℕ) * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 128 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 128 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 128 + C ip iq * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip iq * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + C ip iq * C iq iq * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 + C ip iq * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 32 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + C ip iq * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 32 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 64 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 64 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 64 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 64 - C ip iq * P ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + C iq ip * C iq iq * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C iq ip ^ (2 : ℕ) * P ip ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C iq ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 - C iq ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - C iq ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C iq ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C iq ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 32 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 + C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 64 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) / 64 + C iq ip * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 + C iq ip * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C iq ip * P ip ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + C iq iq ^ (2 : ℕ) * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C iq iq * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 + C iq iq * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 128 + C iq iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 128 + C iq iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 128 + P ip ip * P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 1) (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + P ip ip * P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS P 0) / 32 + P ip ip ^ (2 : ℕ) * P ip iq * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 64 + P ip ip * P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-5) (rowS P 1) (colS M 0) / 32 - P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 - P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + 3 * P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + P ip ip * P ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 - P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip * P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + P ip ip * P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P ip ip ^ (2 : ℕ) * P ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 + P ip ip * P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - P ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) / 128 + P ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - P ip ip ^ (2 : ℕ) * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 64 - P ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 64 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 64 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 64 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 64 - 3 * P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 64 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 1) / 32 - 3 * P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 64 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 - 3 * P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 64 + P ip ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS P 1) / 64 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 128 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 128 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 128 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 128 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 128 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 64 - P ip ip * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS P 1) / 64 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 128 + P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 64 - 3 * P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS C 1) / 64 - 3 * P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 64 - 3 * P ip ip * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS P 1) / 64 - 3 * P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 64 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip * C iq ip * P ip ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip * C iq iq * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + C ip ip * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 128 + C ip ip * P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + 3 * C ip iq * C iq ip * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip iq * C iq ip * P ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq iq * P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip iq * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq * P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 8 - C ip iq * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 8 - C ip iq * P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - 3 * C ip iq * P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 + C iq ip * C iq iq * P ip ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 - C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 - C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - 3 * C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 - 3 * C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - 3 * C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - 3 * C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 - C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - 3 * C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - C iq ip * P ip ip * M ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - 7 * C iq ip * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 64 + C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 + C iq iq * P ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + C iq iq * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C iq iq * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq iq * P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C iq iq * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq iq * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C iq iq * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C iq iq * P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C iq iq * P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 128 - C iq iq * P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + P ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 96 + P ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) / 48 - P ip ip * P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + 5 * P ip ip * P ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 96 - P ip ip * P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - P ip ip * P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 36 - P ip ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip ip * P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + P ip ip * P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 32 + P ip ip * P ip iq * P iq iq * M ip ip *
    path1 R (-3) (rowS M 1) (colS M 0) / 32 + P ip ip * P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - 3 * P ip ip * P ip iq * P iq iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 - P ip ip * P ip iq * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 - P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 1) / 16 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 - P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + 3 * P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 - P ip ip * P ip iq * M ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - P ip ip * P ip iq * M ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - P ip ip * P ip iq * M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - 3 * P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 0) / 64 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - 3 * P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 64 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - 3 * P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 64 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS C 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 - P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 32 + P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 32 + 7 * P ip ip * M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS P 0) / 576 + P ip ip * M ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS P 1) / 32 - P ip ip * M ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS P 0) / 36) + ci ν ^ (3 : ℕ) * (P ip ip ^ (3 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip ^ (3 : ℕ) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 48 - C ip iq * P ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 16 + C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 + P ip ip ^ (2 : ℕ) * P ip iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip ^ (2 : ℕ) * P ip iq *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 32 + P ip ip ^ (2 : ℕ) * P iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 32 - P ip ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) ^ (2 : ℕ) / 8 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 32 + P ip ip ^ (3 : ℕ) * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 48 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 32 - P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 0) (colS M 0) / 16 -
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 32 -
    P ip ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 0) / 32 +
    P ip ip ^ (2 : ℕ) * path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 32 +
    P ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) / 16 +
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 1) / 32 - P ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 32 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) / 32 +
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 16 -
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-5) (rowS P 0) (colS M 0) / 32 + P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 -
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 + C ip ip *
    C ip iq * P ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C iq ip *
    P ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS M 1) / 16 + C ip ip * C iq ip * P ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * P ip ip *
    P ip iq * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-3) (rowS C 0) (colS M 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 + C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 32 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 32 + C ip ip * P ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 - C ip iq * C iq ip * P ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 0) / 16 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 16 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 0) / 16 + C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 16 + C ip iq * P ip ip * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 + C ip iq * P ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq *
    P ip ip * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - C ip iq *
    P ip ip * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 -
    C iq ip * C iq iq * P ip ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * P ip ip * P ip iq * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 +
    C iq ip * P ip ip * P ip iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * P ip ip * P ip iq * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 -
    C iq ip * P ip ip * P ip iq * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + C iq ip *
    P ip ip * P ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    P ip ip * P ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    P ip ip ^ (2 : ℕ) * M ip ip * pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C iq ip *
    P ip ip ^ (2 : ℕ) * M ip ip * pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C iq ip ^ (2 : ℕ) *
    P ip ip * M ip iq * pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - C iq ip * P ip ip ^ (2 : ℕ) *
    M iq iq * pathSq R (-3) (rowS C 0) (colS M 1) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C iq ip * P ip ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 + C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + C iq ip *
    P ip ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - C iq ip *
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 16 +
    C iq ip * P ip ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-3) (rowS P 0) (colS C 0) / 16 + C iq ip * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 1) / 8 - C iq iq *
    P ip ip * P ip iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 - C iq iq *
    P ip ip * P ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 - C iq iq *
    P ip ip * P ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 - C iq iq *
    P ip ip ^ (2 : ℕ) * M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) / 32 - C iq iq *
    P ip ip ^ (2 : ℕ) * M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) / 32 - C iq iq * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 - P ip ip *
    P ip iq * P iq ip * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 + P ip ip *
    P ip iq * P iq ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 16 - P ip ip * P ip iq *
    P iq iq * path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip * P ip iq *
    M ip ip * path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P ip iq *
    M ip ip * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * P ip iq *
    M ip ip * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip * P ip iq *
    M ip ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - P ip ip * P ip iq * M ip ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P ip iq * M ip ip *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS C 1) / 8 + P ip ip * P ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS P 1) / 8 - P ip ip ^ (2 : ℕ) * P ip iq *
    M iq ip * pathSq R (-1) (rowS M 0) (colS M 0) / 32 - P ip ip * P ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 32 + P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 - P ip ip * P ip iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq * M iq ip *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq * M iq iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 0) / 8 - P ip ip *
    P ip iq * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 +
    P ip ip * P ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 +
    P ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 + P ip ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 1) / 8 - P ip ip *
    P ip iq * path1 R (-3) (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 -
    P ip ip * P ip iq * path1 R (-3) (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + P ip ip * P ip iq *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) / 8 + P ip ip * P ip iq *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 0) / 16 - P ip ip *
    P ip iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-5) (rowS P 1) (colS M 0) / 16 +
    P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 1) / 8 +
    P ip ip * P ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 1) / 8 -
    P ip ip * P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS P 1) / 8 + P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip *
    P ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 -
    P ip ip * P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-5) (rowS P 1) (colS M 1) / 8 + P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 + P ip ip *
    P iq ip * M ip ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 0) (colS M 1) / 16 + P ip ip * P iq ip *
    M ip ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - P ip ip ^ (2 : ℕ) *
    P iq ip * M ip iq * pathSq R (-1) (rowS M 0) (colS M 0) / 32 + P ip ip * P iq ip *
    M iq iq ^ (2 : ℕ) * pathSq R (-3) (rowS P 0) (colS M 1) / 16 - P ip ip * P iq ip * M iq iq *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) *
    P iq iq * M iq ip * pathSq R (-1) (rowS M 0) (colS M 1) / 16 + P ip ip * P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + P ip ip ^ (2 : ℕ) * M ip ip *
    M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) / 16 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16 - P ip ip * M ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 1) / 8 - P ip ip * M ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 1) / 8 - P ip ip * M ip ip * M iq ip *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 -
    P ip ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) / 16 - P ip ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 - P ip ip *
    M ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 - P ip ip *
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 -
    P ip ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS P 0) / 48 - P ip ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS P 0) / 24 - P ip ip *
    M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 -
    P ip ip * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS P 1) / 16 + P ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 +
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-3) (rowS C 0) (colS C 0) / 32 -
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) / 32 +
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-1) (rowS M 0) (colS P 0) / 32 -
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) / 32 +
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathSq R (-3) (rowS P 0) (colS M 0) / 16 + P ip ip *
    M ip iq * M iq ip ^ (2 : ℕ) * pathSq R (-3) (rowS P 0) (colS P 1) / 32 + P ip ip ^ (2 : ℕ) *
    M ip iq * M iq ip * pathSq R (-5) (rowS P 0) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) * M ip iq *
    M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) / 32 + P ip ip * M ip iq * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 32 + P ip ip * M ip iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 0) / 32 + P ip ip * M ip iq * M iq ip *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 32 + P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 32 + P ip ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 0) / 32 + P ip ip *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip *
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS P 0) / 24 +
    P ip ip * M ip iq * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-3) (rowS C 0) (colS C 1) / 16 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 0) (colS P 1) / 16 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS P 1) / 16 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 0) (colS M 1) / 16 + P ip ip * M iq ip * M iq iq *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * M iq ip * M iq iq *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M iq ip * M iq iq *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 8 + P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 +
    P ip ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + P ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 1) / 8 - P ip ip *
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 + P ip ip *
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 0) / 32 -
    P ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS P 1) / 32 + P ip ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS P 0) / 72 + P ip ip *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 1) / 8 +
    P ip ip * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) *
    path1 R (-3) (rowS P 0) (colS P 1) / 32 + P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 +
    P ip ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 -
    P ip ip * M iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS P 1) / 16 + C ip ip * C iq ip * P ip ip * P ip iq *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * C iq ip * P ip ip * P ip iq *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq iq * P ip ip * P ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq * M ip ip *
    pathSq R (-3) (rowS C 1) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * P ip ip * P ip iq * M iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P ip ip * P ip iq * M iq iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * P ip ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 - C ip ip * P ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 - C ip iq * C iq ip * P ip ip * P ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip iq * C iq ip * P ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C ip iq * C iq ip * P ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip iq * C iq iq * P ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * P ip ip * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 0) / 8 + C ip iq * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 0) / 8 + C ip iq * P ip ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 + C ip iq * P ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 + C iq ip * C iq iq * P ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq ip * P ip ip * P ip iq * M ip ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 + C iq ip * P ip ip * P ip iq * M ip ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C iq ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C iq ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C iq ip * P ip ip * P ip iq * M iq iq *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C iq ip * P ip ip * P ip iq * M iq iq *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C iq ip * P ip ip * M ip ip * M ip iq *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 + C iq ip * P ip ip * M ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 + C iq ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 1) / 16 - C iq ip * P ip ip * M ip iq * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 - C iq iq * P ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 32 - P ip ip * P ip iq * P iq ip * M ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 16 + P ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 - P ip ip * P ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 1) / 8 + P ip ip * P ip iq * P iq iq * M iq ip *
    pathSq R (-3) (rowS M 1) (colS M 1) / 16 - P ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS C 0) / 16 + P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS P 0) / 16 + P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R (-5) (rowS P 1) (colS M 0) / 16 - P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS C 1) (colS C 1) / 8 - P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS M 1) (colS P 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-5) (rowS P 1) (colS M 1) / 8 - P ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-3) (rowS P 0) (colS M 0) / 16 - P ip ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 32 + P ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - P ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 + P ip ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS P 0) / 48 + P ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS P 0) / 24) + ci ν ^ (2 : ℕ) * (P ip ip ^ (2 : ℕ) *
    pathW (rowS C 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 +
    P ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 8 + P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + P ip ip ^ (2 : ℕ) * pathW (rowS M 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 + P ip ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 +
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 8 - P ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + P ip ip ^ (2 : ℕ) * pathW (rowS P 0)
    [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 8 + C ip ip ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip *
    P ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 -
    C ip ip * P ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) * pathW (rowS M 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 - C iq ip * P ip ip * pathW (rowS P 0)
    [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P ip ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip *
    P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 +
    P ip ip * P ip iq * pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + P ip ip * P ip iq * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip * P ip iq * pathW (rowS C 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P ip ip * P ip iq * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip * P ip iq *
    pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P ip ip *
    P ip iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 +
    P ip ip * P ip iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 4 + P ip ip * P ip iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip * P ip iq * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip * P ip iq *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip ip *
    P iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 +
    P ip ip * M ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 4 + P ip ip * M ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P ip ip * M ip ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P ip ip * M ip ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + P ip ip *
    M ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    P ip ip * M ip ip * pathW (rowS P 0) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 0) / 4 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0) [R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip *
    pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 8 - P ip ip ^ (2 : ℕ) *
    M iq ip * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 -
    P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 -
    P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 - P ip ip ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 8 -
    P ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 +
    P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 -
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip ^ (2 : ℕ) * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 +
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 +
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 +
    P ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 1) / 4 + P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 1) / 4 +
    P ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 4 - P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 + P ip ip *
    path1 R (-3) (rowS P 0) (colS C 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * path1 R (-3) (rowS P 0) (colS C 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R (-3) (rowS P 0) (colS C 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 +
    P ip ip * path1 R (-3) (rowS P 0) (colS C 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 0) (colS C 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-3) (rowS P 0) (colS C 1) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-3) (rowS P 0) (colS P 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 12 +
    P ip ip * path1 R (-3) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 +
    C ip ip * C iq ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P ip ip * pathW (rowS P 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * P ip iq * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * P ip iq * pathW (rowS C 1)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * P ip iq *
    pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip *
    P ip iq * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip *
    P ip ip * P ip iq * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip *
    P ip ip * P ip iq * pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    C ip ip * P ip ip * P ip iq * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * M ip ip * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS P 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip ip * P ip ip * M ip ip *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip *
    P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 8 +
    C ip ip * P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 8 - C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 - C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 - C ip ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-3) (rowS P 0) (colS C 0) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS C 1) / 4 -
    C ip ip * P ip ip * path1 R (-3) (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 - C ip ip * P ip ip *
    path1 R (-3) (rowS P 0) (colS C 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip *
    P ip ip * path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 -
    C ip ip * P ip ip * path1 R (-3) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    C ip iq * C iq ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip iq * C iq ip * P ip ip * pathW (rowS P 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip iq * P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 - C ip iq * P ip ip * M iq ip * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 - C ip iq * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip iq * P ip ip *
    M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 -
    C ip iq * P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 -
    C iq ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - C iq ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 4 - C iq ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq ip * P ip ip * M ip ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C iq ip * P ip ip * M iq iq * pathW (rowS P 0)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C iq ip * P ip ip * M iq iq *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P ip ip *
    M iq iq * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq ip *
    P ip ip * M iq iq * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 -
    C iq ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C iq ip * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip *
    P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C iq ip *
    P ip ip * path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C iq iq *
    P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 8 +
    C iq iq * P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 8 + P ip ip ^ (2 : ℕ) * P ip iq * M iq ip * pathW (rowS M 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 8 + P ip ip * P ip iq ^ (2 : ℕ) * M iq ip * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS C 1)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - P ip ip * P ip iq * M iq ip *
    pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P ip ip * P ip iq *
    M iq ip * pathW (rowS C 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P ip ip *
    P ip iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 -
    P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 1) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - P ip ip * P ip iq * M iq ip * pathW (rowS M 1)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P ip ip * P ip iq * M iq ip *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - P ip ip * P ip iq *
    M iq ip * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P ip ip *
    P ip iq * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P ip ip *
    P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 -
    P ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 - P ip ip * P ip iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 - P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 - P ip ip * P ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P ip ip *
    P iq ip * M ip iq * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 +
    P ip ip * P iq ip * M ip iq * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 8 - P ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip * P iq ip * path1 R 1 (rowS M 1) (colS M 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip * P iq iq * M iq ip * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + P ip ip * P iq iq * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 - P ip ip *
    M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 -
    P ip ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 -
    P ip ip * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 -
    P ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 - P ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 8 -
    P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 8 - P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3), P.toBlocks₂₂,
    R (-5), R (-5)] (colS M 0) / 8 - P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 0) / 8 - P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 8 - P ip ip * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS C 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS C 0) / 8 - P ip ip *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 -
    P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS P 1) / 4 - P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-3), P.toBlocks₂₂,
    R (-5), R (-5)] (colS M 1) / 4 - P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 1) / 4 - P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 4 - P ip ip * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 4 - P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 - P ip ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-3) (rowS P 0) (colS C 0) / 8 -
    P ip ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 4 - P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 - P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-3) (rowS P 0) (colS C 0) / 8 - P ip ip *
    M iq ip * path1 R (-3) (rowS M 0) (colS M 1) * pathSq R (-3) (rowS P 0) (colS P 0) / 12 -
    P ip ip * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 4 - P ip ip * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-3) (rowS P 0) (colS P 1) / 8 - P ip ip *
    M iq ip * path1 R (-3) (rowS P 0) (colS C 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 -
    P ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 - P ip ip *
    M iq ip * path1 R (-3) (rowS P 0) (colS C 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 -
    P ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 -
    P ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 12 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 + P ip ip *
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS C 1) / 4 -
    P ip ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS C 1) / 4 +
    P ip ip * M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 +
    P ip ip * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C ip ip * C ip iq * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 0) / 4 + C ip ip * C iq ip * P ip ip *
    M ip ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * C iq ip *
    P ip ip * M iq iq * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C ip ip *
    P ip ip * P ip iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 +
    C ip ip * P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 + C ip ip * P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS C 0) / 8 + C ip ip * P ip ip * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-3), R (-3), R (-3)] (colS C 1) / 4 + C ip iq * C iq iq * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 0) / 4 + C iq ip * C iq iq * P ip ip *
    M ip ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq ip * C iq iq *
    P ip ip * M iq iq * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C iq iq *
    P ip ip * P ip iq * M iq ip * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 +
    C iq iq * P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 + C iq iq * P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS C 0) / 8 + C iq iq * P ip ip * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-3), R (-3), R (-3)] (colS C 1) / 4 + P ip ip * P ip iq * M ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 0) / 4) + ci ν * (-P ip ip * pathW (rowS P 0)
    [R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    P ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    P ip ip * pathW (rowS P 0) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip *
    P ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P ip ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 +
    C ip ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * P ip ip * pathW (rowS P 0) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P ip ip *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip ip * P ip ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 +
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 +
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 +
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0)
    [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + P ip ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 2 +
    P ip ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 2 +
    P ip ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip ^ (2 : ℕ) * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C ip ip * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    C ip ip * P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * P ip ip * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C ip ip * P ip ip * pathSq R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 + C iq iq ^ (2 : ℕ) * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq *
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C iq iq * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq iq * P ip ip * M iq ip * pathW (rowS P 0)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq iq * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq iq *
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C iq iq * P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq * P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 +
    P ip ip * P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3), R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - P ip ip * P ip iq * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - P ip ip * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    P ip ip * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - P ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    P ip ip * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 - P ip ip * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 - P ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C ip ip *
    C iq iq * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3), R (-3)] (colS M 1) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resA6x4a` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_p` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resA6x4a_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4a ν R C P M =
      P ip ip * solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) ip := by
  rw [resA6x4a]
  · rw [resC4m3, mulVec_elim, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `a₆`** (891): the contributions listed in
`resA6x4b_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resA6x4b (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-5 * C ip iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + C iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + P ip ip * M ip ip ^ (3 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 48 + P iq ip * M ip ip ^ (3 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 96 - P iq ip * M iq iq ^ (3 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 - C ip ip * C iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + C ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - C ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 256 - C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + C ip iq * C iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + 3 * C ip iq * C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + C iq ip * C iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 - 5 * C iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 + 7 * C iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 + C iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - C iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 256 - C iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + P ip ip * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 - P ip ip * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 - P ip ip * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + 3 * P ip iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + P ip iq * M ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - P ip iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 - P ip iq * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - P ip iq * M iq ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 - P iq ip * M ip ip ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + P iq ip * M ip ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + P iq ip * M ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 256 - P iq ip * M ip iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + P iq iq * M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 + P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + 3 * P iq iq * M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 - 11 * C ip ip * C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + 3 * C ip ip * C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 - 5 * C ip ip * C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + C ip ip * C iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + 3 * C ip ip * C iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 128 + 3 * C ip ip * C iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 - C ip ip * C iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + C ip ip * C iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - 3 * C ip iq * C iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 - 3 * C ip iq * C iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + 7 * C ip iq * C iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 64 + 11 * C ip iq * C iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 - 3 * C ip iq * C iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + 5 * C iq ip * C iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 - C iq ip * C iq iq * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - 3 * C iq ip * C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 128 - 3 * C iq ip * C iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 128 + P ip ip * M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 288 - 5 * P ip ip * M ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 144 - P ip iq * M ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + P iq ip * M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 576 + P iq ip * M ip ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - P iq ip * M ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 576 - P iq iq * M ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + P iq iq * M ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) / 32) + ci ν ^ (3 : ℕ) * (-M ip ip ^ (3 : ℕ) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 48 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + C ip iq *
    M iq ip ^ (2 : ℕ) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
    M ip ip ^ (2 : ℕ) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 16 - C iq ip *
    M iq iq ^ (2 : ℕ) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 +
    C iq ip ^ (2 : ℕ) * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - P ip ip *
    M ip ip ^ (2 : ℕ) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 16 -
    M ip ip ^ (2 : ℕ) * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 32 + 3 *
    M ip ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 - M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip ip ^ (2 : ℕ) * path1 R (-3) (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - M ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + 3 * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 -
    M ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-5) (rowS P 1) (colS M 0) / 16 + M ip iq * M iq ip ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 32 + 3 * M iq ip * M iq iq ^ (2 : ℕ) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 32 + M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    M iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    M iq ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-3) (rowS P 0) (colS M 1) / 4 - M iq iq ^ (2 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - M iq iq ^ (2 : ℕ) * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip *
    C ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip *
    C ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 +
    C ip ip * C iq ip * M ip iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip ip * C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + C ip ip * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + C ip ip *
    C iq iq * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    C ip ip * M ip ip * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 +
    C ip ip * M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip *
    M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 64 + C ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 64 +
    C ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 64 -
    C ip ip * M iq ip * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 +
    C ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 - C ip ip *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    C ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 - C ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C ip ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    C ip ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    C ip iq * C iq ip * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 - 3 * C ip iq * C iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 + C ip iq *
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    C ip iq * C iq iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * C iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + C ip iq * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 32 + 3 * C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - C ip iq *
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 *
    C ip iq * M ip ip * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    C ip iq * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 * C ip iq * M iq ip * M iq iq *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 32 - C ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 * C ip iq *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 +
    C ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + C ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 + 3 * C ip iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    C ip iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 +
    3 * C ip iq * M iq ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + C ip iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 + 3 * C ip iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 + 3 *
    C ip iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + 3 * C ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - C iq ip * C iq iq *
    M ip iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 - C iq ip * C iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 - C iq ip *
    C iq iq * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 *
    C iq ip * M ip ip * M ip iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 32 +
    C iq ip * M ip ip * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 -
    C iq ip * M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 - C iq ip *
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 +
    C iq ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + C iq ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq ip *
    M ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 + C iq ip *
    M ip ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 - C iq ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 +
    C iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + C iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + 7 * C iq ip *
    M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 32 - C iq ip *
    M ip iq * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 32 + C iq ip *
    M ip iq * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 +
    C iq ip * M ip iq * path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 * C iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 32 - C iq ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 +
    C iq ip * M ip iq * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + C iq ip * M ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + C iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + 3 * C iq ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 32 - C iq ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 + C iq ip *
    M ip iq * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    C iq ip * M iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 * C iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 32 + C iq ip *
    M iq ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 *
    C iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq ip *
    M iq iq * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    C iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + C iq ip *
    M iq iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq ip *
    M iq iq * path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    C iq ip * M iq iq * path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    C iq ip * M iq iq * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq iq * M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 - C iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq iq *
    M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    C iq iq * M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 64 -
    C iq iq * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 - C iq iq * M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + C iq iq * M iq ip * M iq iq *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 - C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq iq *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 +
    C iq iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - C iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 + C iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    C iq iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + C iq iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + P ip ip * M ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 - P ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 24 - P ip ip *
    M ip ip * path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 48 -
    P ip ip * M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 32 -
    P ip ip * M ip iq * path1 R 1 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    P ip ip * M ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 48 + P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 - P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 - P ip ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + 5 *
    P ip ip * M iq ip * path1 R (-3) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 288 - P ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - P ip ip *
    M iq iq * path1 R 1 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - P ip iq *
    M ip ip * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - P ip iq *
    M ip ip * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    P ip iq * M ip ip * path1 R (-3) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + P ip iq * M iq ip * M iq iq *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - P ip iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    P ip iq * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - P ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 + P iq ip *
    M ip ip * M ip iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 16 + P iq ip *
    M ip ip * path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - P iq ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 48 +
    P iq ip * M ip ip * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 - P iq ip * M ip ip *
    path1 R (-3) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 24 + P iq ip *
    M ip ip * path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    P iq ip * M ip iq * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 16 -
    P iq ip * M ip iq * path1 R 1 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 -
    5 * P iq ip * M ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 48 + P iq ip * M iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 18 + P iq ip *
    M iq iq * path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 -
    P iq ip * M iq iq * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - P iq ip * M iq iq * path1 R 1 (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 16 - P iq iq *
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 +
    P iq iq * M ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 32 + P iq iq *
    M iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 + 3 *
    P iq iq * M iq ip * path1 R (-3) (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 + P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 16 - 7 * M ip ip *
    M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 288 + M ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 + M ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 +
    M ip ip * M ip iq * path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 +
    M ip ip * M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 +
    M ip ip * M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-3) (rowS P 1) (colS M 0) / 32 - M ip ip *
    M iq ip * M iq iq * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 16 + M ip ip *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 - M ip ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 *
    M ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - M ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 - M ip ip *
    M iq ip * path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    M ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    3 * M ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + M ip ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - M ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 - M ip ip *
    M iq ip * path1 R (-1) (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    M ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + 3 * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) / 32 - M ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-5) (rowS P 0) (colS M 1) / 16 -
    M ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-5) (rowS P 1) (colS M 1) / 8 + M ip ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    M ip ip * M iq iq * path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    M ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + M ip iq * M iq ip * M iq iq *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 18 - M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 64 + M ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 + M ip iq *
    M iq ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 - M ip iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 + 3 *
    M ip iq * M iq ip * path1 R (-3) (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 - M ip iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 + M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - M ip iq *
    M iq ip * path1 R 1 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 0) / 64 + M ip iq *
    M iq ip * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 *
    M ip iq * M iq ip * path1 R (-1) (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 32 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 64 + M ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-5) (rowS P 0) (colS M 0) / 32 -
    M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-3) (rowS P 1) (colS M 1) / 64 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 + 3 * M ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-5) (rowS P 1) (colS M 0) / 32 -
    M ip iq * M iq iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip iq * M iq iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 32 -
    M ip iq * M iq iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - M iq ip * M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 * M iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - M iq ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    M iq ip * M iq iq * path1 R (-3) (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - M iq ip * M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 0) / 32 - M iq ip *
    M iq iq * path1 R 1 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 1) / 8 + M iq ip *
    M iq iq * path1 R (-1) (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS P 1) / 4 -
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + 3 * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-5) (rowS P 0) (colS M 1) / 32 - M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-3) (rowS P 1) (colS M 1) / 8 +
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-5) (rowS P 1) (colS M 1) / 4) + ci ν ^ (2 : ℕ) * (M ip ip ^ (2 : ℕ) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS C 0) / 8 + M ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 8 +
    M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂,
    R (-5)] (colS M 0) / 8 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 8 - C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 -
    C ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 -
    C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 + C ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 +
    C ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 +
    C ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + C iq ip * C iq iq * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip ^ (2 : ℕ) *
    M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq ip *
    M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 -
    C iq ip * M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 0) / 4 + C iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 - C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 -
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - C iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 +
    C iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 - C iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 +
    C iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 -
    C iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 +
    C iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 +
    C iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 4 - P ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 -
    P ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 24 -
    P ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    P ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 - P iq ip * M ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq ip *
    M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 8 +
    P iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 16 +
    P iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) / 12 - P iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS M 1) / 8 -
    P iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 4 + P iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) / 8 + M ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 4 + M ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 4 + M ip ip *
    M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 4 -
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 + M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 +
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 + M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 +
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 + M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 24 +
    M ip ip * path1 R (-3) (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 12 + M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 +
    M ip ip * path1 R (-3) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 8 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M ip iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS P 1) / 16 - M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS C 0) / 16 -
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS P 0) / 16 - M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    P.toBlocks₂₂, R (-5)] (colS M 0) / 16 - M ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 16 -
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 16 - M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 12 - M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 16 -
    M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 16 - M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 16 -
    M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 16 - M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 16 -
    M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 16 - M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq ip * M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS P 1) / 8 - M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 1) / 4 - M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 4 - M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 16 -
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 16 +
    M iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 16 - M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 36 -
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 16 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS C 1) / 16 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS C 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 -
    M iq ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 +
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 - M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 +
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 - M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 +
    M iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 8 - M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 -
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 -
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 +
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 +
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R (-3) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 +
    path1 R (-3) (rowS C 0) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 8 + path1 R (-3) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 -
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 - path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 0) / 8 - path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 4 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R (-3) (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 +
    path1 R (-3) (rowS C 1) (colS C 1) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R (-3) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 -
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 + path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 +
    path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 -
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) / 16 +
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 1) / 8 -
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) * path1 R (-5) (rowS P 0) (colS M 0) / 16 +
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-5) (rowS P 1) (colS M 0) / 8 - path1 R (-1) (rowS M 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 -
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + path1 R (-1) (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) / 8 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS P 1) / 4 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) / 4 +
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    path1 R (-5) (rowS P 0) (colS M 1) / 8 + path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * path1 R (-5) (rowS P 1) (colS M 1) / 4 -
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS P 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * C ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip *
    C iq ip * M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 +
    C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + C ip ip * C iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 1) / 8 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip ip *
    C iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 -
    C ip ip * C iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip * M ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 0) / 8 -
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 8 -
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 0) / 8 - C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 0) / 4 - C ip ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 +
    C ip ip * M ip iq * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * M iq ip *
    M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 - C ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 +
    C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C ip ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 +
    C ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 +
    C ip iq * C iq ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 + C ip iq * C iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 0) / 4 + C ip iq * C iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip iq * C iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip iq *
    C iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 -
    C ip iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 8 - C ip iq * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS C 0) / 8 - C ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 0) / 8 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 0) / 8 -
    C ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 0) / 4 - C ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 0) / 4 -
    C iq ip * C iq iq * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - C iq ip * M ip ip * M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS C 0) / 8 - C iq ip * M ip ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 - C iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 -
    C iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 - C iq ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 8 +
    C iq ip * M ip iq * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 8 - C iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 8 - C iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 0) (colS C 1) / 8 + C iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 8 +
    C iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 4 + C iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 4 +
    C iq iq * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 16 + C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P ip ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 8 -
    P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - P ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS M 0) (colS M 1) / 24 + P ip iq * M ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 - P ip iq * M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 + P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS M 1) (colS M 1) / 16 +
    P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 + P iq ip * M ip ip * M ip iq * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 8 + P iq ip * M ip ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 16 + P iq ip *
    M ip iq * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 +
    P iq ip * M ip iq * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS M 0) (colS M 1) / 12 - P iq iq *
    M ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 +
    P iq iq * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 4 + P iq iq * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) / 2 + P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 1) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS M 1) (colS M 1) / 8 -
    M ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS P 0) / 24 - M ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS P 1) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 8 - M ip iq *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS P 0) / 12 -
    M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS C 0) / 16 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS C 1) / 16 - M ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS P 0) / 16 +
    M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R 1 (rowS M 1) (colS P 1) / 16 -
    M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-5) (rowS P 0) (colS M 0) / 16 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 16 - M ip iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS C 1) (colS C 0) / 8 -
    M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS P 0) / 8 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-5) (rowS P 1) (colS M 0) / 8 - M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-3) (rowS C 0) (colS C 1) / 8 -
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS P 1) / 8 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-5) (rowS P 0) (colS M 1) / 8 + M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 -
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS C 1) / 4 + M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS P 1) / 4 + M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 -
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-5) (rowS P 1) (colS M 1) / 4) + ci ν * (C iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + P iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 -
    M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 -
    M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂,
    R (-5), M.toBlocks₂₂, R (-3)] (colS M 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 -
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 0) / 4 - path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    P.toBlocks₂₂, R (-5)] (colS M 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3)] (colS C 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    P.toBlocks₂₂, R (-5)] (colS M 1) / 2 - path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0)
    [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0)
    [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 -
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 -
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 - path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS P 0)
    [R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1)
    [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), C.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 - path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS M 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 -
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 -
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 -
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 -
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 -
    path2 R (-3) (-1) (rowS M 0) M.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 6 -
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 -
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 -
    path2 R (-3) (-1) (rowS M 1) M.toBlocks₂₂ (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 4 -
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 - C ip ip * C iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
    C iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 2 - C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0)
    [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + C ip ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 + C ip ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 +
    C ip ip * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 - C ip iq * C iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    C iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 +
    C ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 2 + C iq ip * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * M ip ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    C iq ip * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    C iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 - P iq ip * M ip iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M ip iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5), R (-5)] (colS M 0) / 4 +
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS C 0) / 4 + M ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 4 + M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 0) / 4 + M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 +
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5),
    R (-5)] (colS M 1) / 2 + M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 2 + M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 + M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), P.toBlocks₂₂, R (-5)] (colS M 1) / 2 +
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 0) / 2 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 2 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS P 0) / 6 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS P 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS P 0) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS P 0) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 4 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1)
    [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS M 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS P 1) [R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS P 1) [R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 +
    M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 + M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 +
    M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 + M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 +
    M iq ip * pathSq R (-3) (rowS M 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 0) / 6 + M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 2 +
    M iq ip * pathSq R (-3) (rowS M 1) (colS M 1) *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS P 1) / 4 + M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 -
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 +
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 2 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 +
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 +
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) (rowS M 0) (colS C 1) / 4 +
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 2 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS C 1) / 2 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) (rowS M 1) (colS M 0) / 2 - C ip ip *
    C ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 0) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 - C ip ip * M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS C 0) / 4 - C ip ip *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS C 1) / 2 - C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS C 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 -
    C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), R (-3),
    R (-3)] (colS M 1) / 2 - C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) *
    pathW (rowS M 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip iq * C iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 0) / 2 - C iq ip *
    C iq iq * M ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) / 2 + C iq ip * C iq iq * M iq iq * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 1) / 2 - C iq iq * M ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS C 0) / 4 - C iq iq * M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS C 1) / 2 - C iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS C 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) *
    pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS C 1) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - P ip iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3), R (-3)] (colS M 0) / 2 - P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathW (rowS M 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 1) * pathW (rowS M 1) [R (-1), R (-1),
    R (-1)] (colS M 0) / 2) + (pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5), R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂,
    R (-3)] (colS M 1) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS M 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    C.toBlocks₂₂, R (-3)] (colS M 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) -
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) - path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) - path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
    M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) + C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C iq iq ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3), R (-3)] (colS M 1) +
    C iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3),
    R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) + C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) - P ip iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3), R (-3)] (colS M 1) + P ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3),
    R (-3)] (colS M 1) + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + M iq ip * pathSq R 1 (rowS M 1) (colS P 1) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂,
    R (-3), R (-3), R (-3), R (-3)] (colS M 1)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resA6x4b` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_p` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resA6x4b_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4b ν R C P M =
      rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (P *ᵥ resC4m3 ν R C P M) (Sum.inr y)) := by
  rw [resA6x4b]
  · rw [resC4m3, mulVec_elim, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `a₆`** (1104): the contributions listed in
`resA6x4c_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resA6x4c (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C iq ip ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) / 64 +
    C ip ip ^ (3 : ℕ) * C iq ip * P ip ip * M ip iq / 32 - C ip ip ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) *
    M ip iq * M iq ip / 32 - C iq ip * C iq iq ^ (3 : ℕ) * P ip ip * M ip iq / 32 -
    C iq ip ^ (2 : ℕ) * P ip ip * P iq iq * M ip iq ^ (2 : ℕ) / 64 - C iq iq ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 32 - P ip ip ^ (2 : ℕ) * P ip iq * M ip iq *
    M iq ip ^ (2 : ℕ) / 8 - P ip ip * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq ^ (2 : ℕ) / 32 +
    P ip ip ^ (2 : ℕ) * P iq ip * M ip ip ^ (2 : ℕ) * M ip iq / 64 + 17 * P ip ip ^ (2 : ℕ) *
    P iq ip * M ip iq ^ (2 : ℕ) * M iq ip / 384 - P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    M iq iq ^ (2 : ℕ) / 192 + 7 * P ip ip * P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) * M iq iq / 256 -
    P ip ip ^ (3 : ℕ) * M ip ip * M ip iq * M iq ip / 64 - P ip ip ^ (3 : ℕ) * M ip iq * M iq ip *
    M iq iq / 128 - 3 * C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * P ip ip * M ip iq / 32 - 3 *
    C ip ip ^ (2 : ℕ) * C iq ip * C iq iq * P ip ip * M ip iq / 32 + 3 * C ip ip * C iq ip *
    C iq iq ^ (2 : ℕ) * P ip ip * M ip iq / 32 - 13 * C ip ip * C iq ip * P ip ip * P iq ip *
    M ip iq ^ (2 : ℕ) / 128 + 3 * C ip ip * C iq ip * P ip ip ^ (2 : ℕ) * M ip iq * M iq iq / 128 +
    C ip ip * C iq iq * P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 16 + C ip ip ^ (2 : ℕ) * P ip ip *
    P iq ip * M ip ip * M ip iq / 32 - 7 * C ip ip ^ (2 : ℕ) * P ip ip * P iq ip * M ip iq *
    M iq iq / 256 + C ip ip ^ (2 : ℕ) * P ip ip * P iq iq * M ip iq * M iq ip / 32 + 3 * C ip iq *
    C iq ip ^ (2 : ℕ) * C iq iq * P ip ip * M ip iq / 32 + 5 * C ip iq * C iq ip *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 64 + 13 * C iq ip * C iq iq * P ip ip * P iq ip *
    M ip iq ^ (2 : ℕ) / 128 - 3 * C iq ip * C iq iq * P ip ip ^ (2 : ℕ) * M ip iq * M iq iq / 128 +
    C iq ip ^ (2 : ℕ) * P ip ip * P ip iq * M ip ip * M ip iq / 16 - 3 * C iq ip ^ (2 : ℕ) *
    P ip ip * P ip iq * M ip iq * M iq iq / 64 + C iq iq ^ (2 : ℕ) * P ip ip * P iq ip * M ip ip *
    M ip iq / 32 - 7 * C iq iq ^ (2 : ℕ) * P ip ip * P iq ip * M ip iq * M iq iq / 256 +
    C iq iq ^ (2 : ℕ) * P ip ip * P iq iq * M ip iq * M iq ip / 32 + P ip ip * P ip iq * P iq iq *
    M ip iq * M iq ip ^ (2 : ℕ) / 8 + P ip ip * P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    M ip iq / 64 - 17 * P ip ip * P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * M iq ip / 384 + P ip ip *
    P iq ip * P iq iq * M ip iq * M iq iq ^ (2 : ℕ) / 192 + P ip ip * P iq iq ^ (2 : ℕ) * M ip ip *
    M ip iq * M iq ip / 32 - 3 * P ip ip * P iq iq ^ (2 : ℕ) * M ip iq * M iq ip * M iq iq / 128 +
    P ip ip ^ (2 : ℕ) * P iq iq * M ip iq * M iq ip * M iq iq / 64 + 3 * C ip ip * C ip iq *
    P ip ip * P iq ip * M ip iq * M iq ip / 128 + C ip ip * C iq ip * P ip ip * P ip iq * M ip iq *
    M iq ip / 8 + C ip ip * C iq ip * P ip ip * P iq iq * M ip ip * M ip iq / 32 - 3 * C ip ip *
    C iq ip * P ip ip * P iq iq * M ip iq * M iq iq / 128 - C ip ip * C iq iq * P ip ip * P iq ip *
    M ip ip * M ip iq / 16 + 7 * C ip ip * C iq iq * P ip ip * P iq ip * M ip iq * M iq iq / 128 -
    C ip ip * C iq iq * P ip ip * P iq iq * M ip iq * M iq ip / 16 - C ip iq * C iq ip * P ip ip *
    P iq ip * M ip ip * M ip iq / 64 + C ip iq * C iq ip * P ip ip * P iq ip * M ip iq *
    M iq iq / 32 - 7 * C ip iq * C iq ip * P ip ip * P iq iq * M ip iq * M iq ip / 64 - 3 *
    C ip iq * C iq iq * P ip ip * P iq ip * M ip iq * M iq ip / 128 - C iq ip * C iq iq * P ip ip *
    P ip iq * M ip iq * M iq ip / 8 - C iq ip * C iq iq * P ip ip * P iq iq * M ip ip *
    M ip iq / 32 + 3 * C iq ip * C iq iq * P ip ip * P iq iq * M ip iq * M iq iq / 128 + 11 *
    P ip ip * P ip iq * P iq ip * M ip ip * M ip iq * M iq ip / 128 - 5 * P ip ip * P ip iq *
    P iq ip * M ip iq * M iq ip * M iq iq / 64 - P ip ip * P iq ip * P iq iq * M ip ip * M ip iq *
    M iq iq / 64) + ci ν ^ (4 : ℕ) * (-P ip ip ^ (3 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + P ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) / 32 - P ip ip ^ (3 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS M 0) / 32 - P ip ip ^ (3 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C ip ip ^ (2 : ℕ) * C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C ip ip ^ (2 : ℕ) * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 128 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip iq * C iq ip ^ (2 : ℕ) * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip iq * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) / 32 - C iq ip * C iq iq ^ (2 : ℕ) * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C iq ip * C iq iq * P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C iq ip ^ (2 : ℕ) * P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 0) (colS M 0) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + C iq ip * P ip ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C iq ip * P ip ip * M ip iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 1) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * P ip ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C iq ip * P ip ip * M ip iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C iq iq ^ (2 : ℕ) * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 128 - C iq iq ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C iq iq * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - C iq iq * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - C iq iq ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C iq iq ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C iq iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - P ip ip ^ (2 : ℕ) * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 8 + 3 * P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + 7 * P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 96 + 5 * P ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS M 1) / 128 - P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS M 1) / 48 + 3 * P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + 3 * P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - P ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 96 + P ip ip ^ (2 : ℕ) * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - P ip ip * P iq iq ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + 3 * P ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - P ip ip * M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS P 1) (colS P 0) / 32 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 64 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 5 (rowS M 0) (colS P 0) / 16 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) / 16 + P ip ip * M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) / 8 + P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip * M ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) / 48 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - P ip ip * M ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 - P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 32 - P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 32 - P ip ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 32 - P ip ip * M ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS P 0) / 96 + C ip ip * C ip iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 64 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C ip ip * C iq ip * C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * C iq ip * P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + 3 * C ip ip * C iq ip * P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C ip ip * C iq iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + 3 * C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + 3 * C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + 3 * C ip ip * P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 64 - C ip ip * P ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + 3 * C ip ip * P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + 3 * C ip ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - C ip iq * C iq ip * P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + C ip iq * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip iq * C iq ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip iq * C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip iq * C iq iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 64 + C ip iq * C iq iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip iq * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 32 - C ip iq * P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 32 - C ip iq * P ip ip * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C ip iq * P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip iq * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C iq ip * C iq iq * P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - 3 * C iq ip * C iq iq * P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - C iq ip * C iq iq * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C iq ip * P ip ip * P ip iq * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 8 + C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + 5 * C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 + C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 0) (colS C 1) / 32 - C iq ip * P ip ip * P iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq ip * P ip ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C iq ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - C iq ip * P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) / 16 - C iq ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) / 16 - C iq ip * P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 - C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 32 + C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + C iq iq * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - 3 * C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 + C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - 3 * C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 64 - 3 * C iq iq * P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 64 + C iq iq * P ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C iq iq * P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C iq iq * P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq iq * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C iq iq * P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - 3 * C iq iq * P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - 3 * C iq iq * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + 3 * P ip ip * P ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 64 - P ip ip * P ip iq * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS M 0) / 64 - P ip ip * P ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip ip * P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - P ip ip * P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + P ip ip * P ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 8 + P ip ip * P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 - P ip ip * P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip ip * P iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - P ip ip * P iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 96 - P ip ip * P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip ip * P iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - P ip ip * P iq ip * P iq iq * M ip iq *
    path1 R 3 (rowS M 1) (colS M 1) / 96 - P ip ip * P iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 48 - P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - 3 * P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 32 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P ip ip * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 32 - P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 32 - P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 32 + 3 * P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 + P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS M 0) (colS P 0) / 32 + 3 * P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 32 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 + 3 * P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 - P ip ip * P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - P ip ip * P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - P ip ip * P iq iq * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - P ip ip * P iq iq * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 + P ip ip * P iq iq * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + P ip ip * P iq iq * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + P ip ip * P iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 + P ip ip * M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS P 0) / 16 - P ip ip * M ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) / 32 - P ip ip * M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 + P ip ip * M ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 32 - P ip ip * M ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) / 64 + 3 * P ip ip * M ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 64) + ci ν ^ (3 : ℕ) * (-P ip ip ^ (3 : ℕ) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 16 - C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - P ip ip ^ (2 : ℕ) * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 24 - P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) ^ (2 : ℕ) / 8 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 0) / 16 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - P ip ip ^ (2 : ℕ) * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 - P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS M 1) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 5 (rowS M 0) (colS P 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 5 (rowS M 1) (colS P 0) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS M 0) / 16 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) *
    C iq ip * P ip ip * pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * C iq ip *
    P ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS M 1) / 16 + C ip ip * C iq ip * P ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 + C ip ip * C iq ip * P ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 + C ip ip * C iq ip * P ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * P ip ip * P iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 32 + C ip ip * P ip ip * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 32 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * P ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * P ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip iq * C iq ip ^ (2 : ℕ) * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip iq * C iq ip * P ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 - C ip iq * P ip ip * P iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P ip ip * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + C ip iq * P ip ip * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C ip iq * P ip ip * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - C ip iq * P ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) / 16 + C ip iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) / 16 + C ip iq * P ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 1) (colS C 0) / 8 - C iq ip * C iq iq *
    P ip ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 - C iq ip * C iq iq * P ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 - C iq ip * C iq iq * P ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P ip ip * P ip iq *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 - C iq ip * P ip ip * P ip iq *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 - C iq ip * P ip ip * P iq iq *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P ip ip * P iq iq *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 - C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip * P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) / 16 - C iq ip * P ip ip *
    path1 R 3 (rowS C 0) (colS P 1) * path1 R 1 (rowS M 0) (colS M 0) / 8 + C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS M 0) (colS P 0) / 8 - C iq ip * P ip ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip * P ip ip *
    path1 R 3 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 0) (colS M 1) / 16 + C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 (rowS M 0) (colS P 0) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 1) / 8 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 16 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 1) / 16 - C iq iq * P ip ip *
    P iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 32 - C iq iq * P ip ip * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 32 - C iq iq * P ip ip * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 - C iq iq * P ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq iq * P ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) / 32 - C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 32 - P ip ip * P ip iq *
    P iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 32 - P ip ip ^ (2 : ℕ) * P ip iq *
    M iq ip * pathSq R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS M 1) (colS M 0) / 8 - P ip ip * P iq ip *
    P iq iq * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 48 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS P 1) / 16 + P ip ip * P iq ip * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * P iq ip * M ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * P iq ip * M ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 + P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS M 0) / 16 + P ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS M 0) (colS M 1) / 32 + P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 + P ip ip * P iq ip * M ip iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 + P ip ip * P iq ip * M ip iq *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq ip * M ip iq *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * P iq ip * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 16 - P ip ip * P iq ip * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 16 + P ip ip * P iq ip * M ip iq *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P iq ip * M ip iq *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * P iq ip * M ip iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P iq ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 16 - P ip ip * P iq ip * M ip iq *
    path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 16 - P ip ip * P iq ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 16 + P ip ip * P iq ip * M ip iq *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P iq ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 + P ip ip * P iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 - P ip ip * P iq ip * M iq iq *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 16 - P ip ip * P iq ip * M iq iq *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 - P ip ip * P iq ip * M iq iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 16 + P ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS M 1) / 32 - P ip ip * P iq ip *
    path1 R 3 (rowS C 0) (colS C 1) * path1 R 1 (rowS M 0) (colS M 0) / 16 + P ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - P ip ip * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS M 0) (colS C 1) / 16 - P ip ip * P iq ip *
    path1 R 3 (rowS C 1) (colS C 1) * path1 R 1 (rowS M 0) (colS M 1) / 32 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 16 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 16 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS M 1) / 16 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS M 0) (colS P 0) / 16 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 0) / 32 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS M 1) / 32 + P ip ip * P iq iq *
    M ip iq * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq iq *
    M ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P iq iq * M ip iq *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip * P iq iq * M ip iq *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * P iq iq * M ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq iq * M ip iq *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq iq ^ (2 : ℕ) *
    M iq ip * pathSq R 1 (rowS M 0) (colS M 1) / 16 + P ip ip * P iq iq * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * P iq iq * M iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * P iq iq * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 - P ip ip * P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS M 1) / 16 + P ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 - P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 + P ip ip * M ip ip *
    M ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M ip ip * M ip iq *
    path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 - P ip ip * M ip ip * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 - P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 0) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 0) / 8 - P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 16 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 0) / 16 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip ip ^ (2 : ℕ) *
    M ip iq * M iq ip * pathSq R 1 (rowS M 0) (colS P 0) / 16 + P ip ip * M ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS P 0) (colS P 1) / 8 - P ip ip * M ip iq ^ (2 : ℕ) *
    M iq ip * pathSq R (-1) (rowS P 1) (colS P 0) / 16 - P ip ip * M ip iq * M iq ip *
    path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 8 - P ip ip * M ip iq * M iq ip *
    path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 0) / 32 - P ip ip * M ip iq * M iq ip *
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 8 - P ip ip * M ip iq * M iq ip *
    path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip * M ip iq * M iq ip *
    path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 - P ip ip * M ip iq * M iq ip *
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M ip iq * M iq ip *
    path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 - P ip ip * M ip iq * M iq iq *
    path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 - P ip ip * M ip iq * M iq iq *
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 - P ip ip * M ip iq * M iq iq *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 - P ip ip * M ip iq * M iq iq *
    path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 16 - P ip ip * M ip iq * M iq iq *
    path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 - P ip ip * M ip iq * M iq iq *
    path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 + P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS C 0) / 8 + P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 + P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS C 1) (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + P ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 1) (colS M 1) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) / 8 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 - P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS C 1) (colS M 0) / 8 + P ip ip *
    M ip iq * path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip ip *
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) / 16 + P ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 1) / 8 +
    P ip ip * M ip iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 1) (colS C 0) / 8 -
    P ip ip * M ip iq * path1 R 1 (rowS M 0) (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 24 +
    P ip ip * M ip iq * path1 R 1 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 +
    P ip ip * M ip iq * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    P ip ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 +
    P ip ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    P ip ip * M ip iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 0) / 16 + P ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS C 1) / 8 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 3 (rowS P 0) (colS P 0) / 16 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 24 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - P ip ip * M ip iq * path1 R 3 (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + P ip ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 1) / 8 + P ip ip *
    M ip iq * path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) / 8 -
    P ip ip * M ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * M iq ip * M iq iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 1) / 8 - P ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 0) (colS C 1) / 8 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 (rowS P 0) (colS C 0) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) / 8 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 32 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) / 32 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 - P ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 1) / 16 - P ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 - P ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 - C ip ip * C ip iq *
    C iq ip * P ip ip * pathSq R 1 (rowS M 0) (colS C 0) / 8 + C ip ip * C ip iq * P ip ip *
    P iq ip * pathSq R 1 (rowS M 0) (colS M 0) / 16 + C ip ip * C iq ip * C iq iq * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * C iq ip * P ip ip * P ip iq *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 + C ip ip * C iq ip * P ip ip * P iq iq *
    pathSq R 1 (rowS M 0) (colS M 1) / 16 - C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip ip * C iq iq * P ip ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * C iq iq * P ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip ip * C iq iq * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C ip ip * C iq iq * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS M 1) / 16 - 5 * C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 32 + C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 + C ip ip * P ip ip * P iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P ip ip * P iq iq * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * P ip ip * M ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 - C ip ip * P ip ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 - C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 - C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C ip ip * P ip ip * M ip iq * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 + C ip ip * P ip ip * M ip iq * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 + C ip iq * C iq ip * C iq iq * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + C ip iq * C iq ip * P ip ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 16 + C ip iq * C iq ip * P ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip iq * C iq ip * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * C iq ip * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip * P ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip iq * C iq ip * P ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * C iq iq * P ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * P ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - C ip iq * P ip ip * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip iq * P ip ip * P iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - C ip iq * P ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip iq * P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 - C ip iq * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + C iq ip * C iq iq * P ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * P ip ip * P ip iq * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C iq ip * P ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C iq ip * P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 1) / 16 - C iq ip * P ip ip * P iq iq * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C iq ip * P ip ip * P iq iq * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip ip * P iq iq * M iq iq *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C iq ip * P ip ip * M ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - C iq ip * P ip ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 - C iq ip * P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 - C iq ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C iq ip * P ip ip * M ip iq * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C iq ip * P ip ip * M ip iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C iq iq * P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 32 - P ip ip * P ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 32 + P ip ip * P ip iq * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - P ip ip * P ip iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - P ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS P 0) / 16 - P ip ip * P iq ip * M ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - 5 * P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 32 - P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - P ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + P ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 - P ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8) + ci ν ^ (2 : ℕ) * (-P ip ip ^ (2 : ℕ) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 -
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 0) / 4 - P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS C 0) / 4 - P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, M.toBlocks₂₂,
    R 3, M.toBlocks₂₂, R 5] (colS P 0) / 4 - P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 4 - P ip ip ^ (2 : ℕ) * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, R 1] (colS M 0) / 4 + C ip ip *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 + C ip ip *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 + C ip ip *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 + C ip ip *
    P ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 4 - C iq ip *
    P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 -
    C iq ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 4 - C iq ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂,
    R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 - C iq ip * P ip ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 - C iq ip * P ip ip * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P ip ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - P ip ip *
    P iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 -
    P ip ip * P iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 1) / 8 - P ip ip * P iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS C 1) / 8 - P ip ip * P iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂,
    R 3, M.toBlocks₂₂, R 5] (colS P 1) / 8 - P ip ip * P iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 8 - P ip ip * P iq ip * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + P ip ip * M ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 + P ip ip *
    M ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 +
    P ip ip * M ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS P 0) / 4 + P ip ip * M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P ip ip * M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + P ip ip * M ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - P ip ip * M ip iq *
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip ip *
    M ip iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 -
    P ip ip * M ip iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - P ip ip * M ip iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) / 4 - P ip ip * M ip iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip ip * M ip iq * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip ip * M ip iq *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip ip *
    M ip iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 -
    P ip ip * M ip iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) / 4 - P ip ip * M ip iq * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5,
    P.toBlocks₂₂, R 3] (colS P 0) / 4 - P ip ip * M ip iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip ip * M ip iq * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P ip ip * M ip iq * pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip ip * M ip iq *
    pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip ip *
    M ip iq * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 -
    P ip ip * M ip iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 - P ip ip * M ip iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 4 - P ip ip * M ip iq * pathW (rowS P 1) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip ip * M ip iq * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 -
    P ip ip * path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 -
    P ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 - P ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 - P ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 -
    P ip ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS C 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R 1 (rowS M 0) (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R 1 (rowS M 0) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 +
    P ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip ^ (2 : ℕ) * path1 R 3 (rowS M 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    P ip ip ^ (2 : ℕ) * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 +
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 - P ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 - P ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 +
    P ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 1) / 4 - P ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 -
    P ip ip * path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 -
    P ip ip * path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 -
    P ip ip * path1 R 3 (rowS P 1) (colS P 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS M 1) / 12 - P ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 -
    P ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 - P ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 -
    C ip ip ^ (2 : ℕ) * C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 1) / 4 +
    C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 +
    C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 +
    C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 1) / 4 + C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 4 + C ip ip * C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * P iq ip * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS M 1) / 8 + C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS M 1) / 8 + C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    R 3] (colS C 1) / 8 + C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS M 1) / 8 + C ip ip * P ip ip * P iq ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS P 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS P 0) / 4 - C ip ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * pathW (rowS C 1) [R 1, R 1,
    R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * pathW (rowS M 1) [R 3, R 3,
    R 3] (colS P 0) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * pathW (rowS P 1) [R (-1), R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3,
    R 3] (colS P 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3,
    R 3] (colS P 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂,
    R 3] (colS P 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS P 1) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P ip ip * M ip iq * pathW (rowS P 1)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 - C ip ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + C ip ip * P ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 - C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R 3 (rowS C 0) (colS P 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R 1 (rowS P 0) (colS C 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R 3 (rowS C 1) (colS P 0) / 8 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R 1 (rowS P 1) (colS C 0) / 8 - C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip ip * P ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + C ip ip * P ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + C ip iq * C iq ip *
    P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip iq * C iq ip *
    P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 + C ip iq * C iq ip *
    P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip iq *
    C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq *
    C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip iq *
    C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq *
    P ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 - C ip iq *
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 - C ip iq *
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 -
    C ip iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 -
    C ip iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 +
    C ip iq * P ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    C ip iq * P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 -
    C ip iq * P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 +
    C ip iq * P ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    C ip iq * P ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    C iq ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    C iq ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 - C iq ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS P 1) / 4 - C iq ip * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + C iq ip * P ip ip * M iq iq * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 4 + C iq ip * P ip ip * M iq iq * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 4 + C iq ip * P ip ip * M iq iq * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS P 1) / 4 + C iq ip * P ip ip * M iq iq * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) / 4 + C iq ip * P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 1) / 4 + C iq ip * P ip ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C iq ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * P ip ip * path1 R (-1) (rowS C 1) (colS M 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 1) / 4 + C iq ip * P ip ip * path1 R 3 (rowS M 0) (colS P 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 + C iq ip * P ip ip * path1 R 1 (rowS M 1) (colS C 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 1) / 4 + C iq ip * P ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip ip ^ (2 : ℕ) * P ip iq * M iq ip * pathW (rowS M 0)
    [R 1, R 1, R 1] (colS M 0) / 4 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0)
    [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0)
    [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 + P ip ip * P iq ip * M ip iq * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 + P ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + P ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R 1 (rowS M 0) (colS C 0) / 8 + P ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R 1 (rowS M 0) (colS C 0) / 8 + P ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 - P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + P ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + P ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 + P ip ip * P iq iq *
    M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + P ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + P ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + P ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P ip ip *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + P ip ip *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 - P ip ip *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P ip ip *
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 - P ip ip *
    M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 + P ip ip *
    M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip ip *
    M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P ip ip *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 - P ip ip *
    M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + P ip ip *
    M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 - P ip ip *
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + P ip ip *
    M ip iq * M iq ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P ip ip *
    M ip iq * M iq ip * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 +
    P ip ip * M ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 +
    P ip ip * M ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 -
    P ip ip * M ip iq * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS P 0) / 8 - P ip ip * M ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 0) / 8 + P ip ip * M ip iq * M iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 4 + P ip ip * M ip iq * M iq ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂,
    R 1] (colS P 1) / 4 + P ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 4 + P ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P ip ip * M ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P ip ip * M ip iq * M iq ip *
    pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P ip ip * M ip iq *
    M iq ip * pathW (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P ip ip *
    M ip iq * path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS C 1) (colS C 0) / 4 + P ip ip *
    M ip iq * path1 R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip ip *
    M ip iq * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip *
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 8 + P ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS C 1) (colS P 1) / 4 + P ip ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    P ip ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS C 1) (colS C 0) / 4 +
    P ip ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS M 1) (colS P 0) / 4 +
    P ip ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 +
    P ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS C 1) (colS P 1) / 4 +
    P ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    P ip ip * M ip iq * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS C 1) (colS C 0) / 4 +
    P ip ip * M ip iq * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS M 1) (colS P 0) / 4 +
    P ip ip * M ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip * M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - P ip ip * M iq ip * M iq iq * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 - P ip ip * M iq ip * M iq iq * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 4 - P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R 1 (rowS C 1) (colS P 1) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R 1 (rowS P 0) (colS P 1) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R 1 (rowS P 1) (colS P 1) / 8 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 4 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * pathSq R 1 (rowS M 0) (colS M 0) / 4 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R 1 (rowS M 0) (colS C 1) / 4 + P ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + P ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + P ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 - C ip ip * C ip iq *
    C iq ip * P ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 + C ip ip * C ip iq *
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 0) / 4 + C ip ip * C iq ip *
    P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 - C ip ip * C iq ip *
    P ip ip * M iq iq * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 - C ip ip * P ip ip *
    P iq ip * M ip iq * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 - C ip ip * P ip ip *
    P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 1) / 4 - C ip ip * P ip ip *
    M ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 4 - C ip ip * P ip ip *
    M ip iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq *
    C iq iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 0) / 4 - C ip iq *
    P ip ip * P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 + C iq ip *
    C iq iq * P ip ip * M ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 - C iq ip *
    C iq iq * P ip ip * M iq iq * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 + C iq ip *
    P ip ip * P ip iq * M ip ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 - C iq ip *
    P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 1) / 4 - C iq ip *
    P ip ip * P ip iq * M iq iq * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 - C iq iq *
    P ip ip * P iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 1) / 4 - C iq iq *
    P ip ip * M ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 4 - C iq iq *
    P ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 4 -
    P ip ip * P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS M 1) / 8 +
    P ip ip * P ip iq * M ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 0) / 4 -
    P ip ip * P ip iq * M ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 4 -
    P ip ip * P ip iq * M ip iq * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 -
    P ip ip * P ip iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1),
    R (-1)] (colS M 0) / 4) + ci ν * (-P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 2 - P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip ip ^ (3 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1,
    R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    R 3, R 3] (colS P 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0)
    [R 1, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    P ip ip * pathW (rowS M 0) [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 - C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0)
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip *
    P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
    C ip ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0)
    [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip *
    P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    C ip ip * P ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0)
    [R 1, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip *
    P ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip *
    M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 +
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3,
    P.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 +
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip *
    M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 +
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * M iq ip * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R 1, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R 1, R 1,
    C.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    R 3] (colS P 0) / 2 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 2 + P ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 2 +
    P ip ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * P ip ip *
    M iq ip * pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS P 1) / 2 - C ip ip * P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 - C ip ip * P ip ip *
    M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS P 1) / 2 - C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C ip ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) - C ip ip *
    P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 -
    C ip ip * P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS C 0) - C ip ip * P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS P 1) / 2 - C ip ip * P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) - C ip ip * P ip ip *
    pathSq R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * P ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 - C ip ip * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * pathSq R 3 (rowS M 0) (colS P 0) / 2 - C ip ip * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 2 - C ip ip * P ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS C 0) / 2 + C iq iq ^ (2 : ℕ) *
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS P 1) / 2 - C iq iq * P ip ip *
    M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 - C iq iq *
    P ip ip * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C iq iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1, R 1] (colS P 1) / 2 - C iq iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq iq * P ip ip * M iq ip * pathW (rowS M 0)
    [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq iq * P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C iq iq *
    P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 +
    P ip ip * P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS P 1) / 2 -
    P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1,
    R 1] (colS C 0) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    R 3, R 3] (colS P 0) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂,
    R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip ip * P ip iq * M iq ip * pathW (rowS M 0)
    [R 1, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - P ip ip * P ip iq * M iq ip *
    pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - P ip ip * P ip iq *
    M iq ip * pathW (rowS M 0) [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip *
    P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 - P ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 - P ip ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 - P ip ip *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 -
    P ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS C 0) / 2 - P ip ip * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS M 0)
    [R 1, R 1, R 1] (colS P 1) / 2 - P ip ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - P ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - P ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 2 -
    P ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS P 1) / 2 - P ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS M 0)
    [R 1, R 1, R 1] (colS P 1) / 2 - P ip ip * M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 2 - P ip ip * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 2 - P ip ip * M iq ip * pathSq R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 2 - P ip ip * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    pathSq R 1 (rowS M 1) (colS P 1) / 2 - P ip ip * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C ip ip * C iq iq * P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * P ip ip * P ip iq * M iq ip *
    pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS C 0) + C iq iq * P ip ip * P ip iq * M iq ip *
    pathW (rowS M 0) [R 1, R 1, R 1, R 1] (colS C 0) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resA6x4c` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_p` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resA6x4c_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4c ν R C P M =
      P ip ip * solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) ip := by
  rw [resA6x4c]
  · rw [resC4p1, mulVec_elim, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `a₆`** (1110): the contributions listed in
`resA6x4d_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resA6x4d (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (3 : ℕ) * C iq ip * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    C iq ip * C iq iq ^ (3 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + 3 * C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 * C ip ip * C iq ip *
    C iq iq ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + 3 * C ip ip ^ (2 : ℕ) * C iq ip *
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 7 * C ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 128 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 - C iq ip ^ (2 : ℕ) * P ip iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + 3 * C iq ip ^ (2 : ℕ) * P ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + C iq ip ^ (2 : ℕ) * P iq iq * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + C iq iq ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - C iq iq ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 7 * C iq iq ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 128 - C iq iq ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + P ip ip * P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 96 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 - P iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 96 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - 7 * P iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 128 - P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - 3 * C ip ip * C iq ip * P ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - C ip ip * C iq ip * P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 + 13 * C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 3 * C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - C ip ip * C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - 7 * C ip ip * C iq iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 + C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - 5 * C ip iq * C iq ip * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + C ip iq * C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 - C ip iq * C iq ip * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 7 * C ip iq * C iq ip * P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + 3 * C ip iq * C iq iq * P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 + 3 * C iq ip * C iq iq * P ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 + C iq ip * C iq iq * P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - 13 * C iq ip * C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 + C iq ip * C iq iq * P iq iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 * C iq ip * C iq iq * P iq iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - 17 * P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 192 - P ip ip * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 - 11 * P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 + 5 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + P iq ip * P iq iq * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + 17 * P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 192) + ci ν ^ (3 : ℕ) * (-C iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) ^ (2 : ℕ) / 8 + C ip ip ^ (2 : ℕ) * C iq ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * P iq ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 64 + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq *
    C iq ip ^ (2 : ℕ) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    C iq iq ^ (2 : ℕ) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip ^ (2 : ℕ) *
    P ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq iq ^ (2 : ℕ) *
    P iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 64 + C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    P ip ip ^ (2 : ℕ) * M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip *
    M ip ip ^ (2 : ℕ) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 16 + P ip ip ^ (2 : ℕ) *
    M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 + P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - P iq ip ^ (2 : ℕ) *
    M ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 64 - P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 *
    P iq iq ^ (2 : ℕ) * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 +
    P iq iq ^ (2 : ℕ) * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 0) / 16 -
    M iq ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    M iq iq ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 -
    C ip ip * C ip iq * P iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 32 + C ip ip *
    C ip iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * C iq ip *
    C iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - C ip ip * C iq ip * P ip ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 - C ip ip * C iq ip * P ip iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - 3 * C ip ip * C iq ip * P iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 + C ip ip * C iq ip * M ip iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 1) / 4 -
    C ip ip * C iq iq * P iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 - C ip ip *
    C iq iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    C iq iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 -
    C ip ip * P ip ip * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - C ip ip *
    P ip ip * path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - C ip ip *
    P ip ip * path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip *
    P iq ip * M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - 3 * C ip ip *
    P iq ip * M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 32 + C ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - 3 * C ip ip *
    P iq ip * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 + C ip ip *
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - 3 *
    C ip ip * P iq ip * path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 +
    C ip ip * P iq iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C ip ip *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C ip ip * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C ip ip * M ip ip * path1 R 1 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 - C ip ip * M iq ip * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - C ip ip * M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 - 3 * C ip ip *
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 - 3 *
    C ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 32 -
    C ip iq * C iq ip * P ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 + C ip iq *
    C iq ip * P iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 - C ip iq * C iq ip *
    M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 - C ip iq * C iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip iq * C iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq *
    C iq iq * P iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 32 - C ip iq * C iq iq *
    M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 + C ip iq * P iq ip * M iq ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 + C ip iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + C iq ip * C iq iq *
    P ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 + C iq ip * C iq iq * P ip iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + 3 * C iq ip * C iq iq * P iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 - C iq ip * C iq iq * M ip iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 - C iq ip * C iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + C iq ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C iq ip * C iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + C iq ip * C iq iq *
    path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 - C iq ip * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + C iq ip *
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 1) / 4 +
    C iq ip * P ip ip * M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 - C iq ip *
    P ip ip * path1 R 1 (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P ip ip * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    C iq ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq ip * P ip ip * path1 R 3 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P ip ip * path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    C iq ip * P ip iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    P ip iq * path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip *
    P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P ip iq * path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    3 * C iq ip * P iq ip * M ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 -
    C iq ip * P iq ip * path1 R 1 (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 -
    C iq ip * P iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq ip * P iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq ip * P iq ip * path1 R 3 (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq iq * M ip ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - C iq ip * P iq iq * M iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip *
    P iq iq * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - C iq ip *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P iq iq * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq ip * P iq iq * path1 R 1 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * P iq iq * path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    C iq ip * M ip ip * path1 R 1 (rowS C 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq ip * M ip ip * path1 R 3 (rowS C 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * M ip ip * path1 R 1 (rowS C 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq ip * M ip ip * path1 R 1 (rowS P 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 - C iq ip *
    M ip iq * path1 R 1 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq ip *
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - C iq ip *
    M ip iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 - C iq ip *
    M ip iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 8 +
    C iq ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * M iq ip * path1 R 3 (rowS C 0) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * M iq ip * path1 R 1 (rowS P 0) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    C iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip * M iq iq * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - C iq ip * M iq iq * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip * M iq iq * path1 R 3 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * M iq iq * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 1) / 16 - C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 + C iq iq *
    P ip ip * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq iq * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq iq * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq iq * P iq ip *
    M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + 3 * C iq iq * P iq ip *
    M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 32 - C iq iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + 3 * C iq iq *
    P iq ip * path1 R 1 (rowS C 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 - C iq iq *
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + 3 *
    C iq iq * P iq ip * path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 -
    C iq iq * P iq iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - C iq iq *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq iq * M ip ip * path1 R 1 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    C iq iq * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + C iq iq * M iq ip * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq iq * M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq iq * M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - C iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 + 3 * C iq iq *
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 + 3 *
    C iq iq * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 32 +
    P ip ip * P ip iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    P iq ip * M ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 48 + P ip ip * P iq ip *
    M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 48 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + P ip ip *
    P iq ip * path1 R 3 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 24 + P ip ip *
    P iq iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - P ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P ip ip * M ip iq *
    M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 32 - P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P ip ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 1) / 8 +
    P ip ip * M iq iq * path1 R 3 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    P ip ip * M iq iq * path1 R 5 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    P ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS M 0) / 16 -
    3 * P ip iq * P iq ip * M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 32 +
    P ip iq * P iq ip * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 32 + P ip iq *
    P iq ip * M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 + P ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 + P ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P ip iq *
    P iq iq * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - P ip iq * M ip ip *
    M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 - P iq ip *
    P iq iq * M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 + P iq ip * P iq iq *
    M ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 48 + P iq ip * P iq iq * M iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 24 + P iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - P iq ip *
    P iq iq * path1 R 1 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + P iq ip *
    P iq iq * path1 R 3 (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 1) / 48 + P iq ip *
    M ip ip * M ip iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P iq ip *
    M ip ip * path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P iq ip *
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P iq ip *
    M ip ip * path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 -
    P iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - P iq ip * M ip iq * M iq iq *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 16 - 3 * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 * P iq ip *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 *
    P iq ip * M ip iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P iq ip * M iq ip * path1 R 3 (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + P iq ip * M iq ip * path1 R 5 (rowS M 0) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + P iq ip * M iq ip * path1 R 1 (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - 3 * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 + P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 - 3 * P iq ip *
    M iq iq * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 + P iq ip *
    M iq iq * path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 16 + P iq ip *
    M iq iq * path1 R 5 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 32 - 3 *
    P iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS M 1) / 32 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 1) / 16 + P iq iq *
    M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    P iq iq * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    P iq iq * M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + P iq iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 - P iq iq * M iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P iq iq *
    M iq ip * path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 + P iq iq *
    M iq ip * path1 R 1 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 - P iq iq *
    M iq ip * path1 R 3 (rowS M 1) (colS P 1) * path1 R (-1) (rowS P 0) (colS M 1) / 4 + P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 1) / 8 - P iq iq *
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - P iq iq *
    M iq iq * path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 - P iq iq *
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 16 -
    M ip ip * M iq ip * path1 R 1 (rowS P 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 8 +
    M ip ip * M iq ip * path1 R 3 (rowS P 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 16 +
    M ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 0) / 16 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 24 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 0) / 32 + M iq ip *
    M iq iq * path1 R 3 (rowS P 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 32 - 3 *
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) / 32) +
    ci ν ^ (2 : ℕ) * (P ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS M 0) / 8 + M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * C iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - C ip ip * C iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 1) / 16 - C ip ip * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS M 1) / 16 - C ip ip * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS C 1) / 16 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - C ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 -
    C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 -
    C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 -
    C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 -
    C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    C ip iq * C iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 +
    C ip iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS M 0) / 8 + C ip iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS C 0) / 8 - C ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 +
    C ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + C iq ip * C iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * C iq iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip *
    C iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    C iq ip * P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS M 1) / 8 + C iq ip * P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS C 1) / 8 + C iq ip * P ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 + C iq ip * P ip iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 4 + C iq ip * P iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 + C iq ip * P iq iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 +
    C iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    C iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 0) / 4 - C iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 +
    C iq ip * path1 R 3 (rowS C 0) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 +
    C iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 3 (rowS C 1) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 -
    C iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    C iq ip * path1 R 3 (rowS M 1) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 +
    C iq ip * path1 R 1 (rowS P 0) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 -
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 4 +
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 +
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 4 -
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 +
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 +
    C iq ip * path1 R 1 (rowS P 1) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    C iq iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS M 1) / 16 + C iq iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS C 1) / 16 + C iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 +
    C iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 +
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 +
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 +
    C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 +
    C iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    P ip ip * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS M 1) / 12 + P ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 1) / 4 + P ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + P ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R 3 (rowS C 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    P ip ip * path1 R 3 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 5 (rowS M 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    P ip ip * path1 R 5 (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + P ip ip *
    path1 R 1 (rowS P 0) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 -
    P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 +
    P ip iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS M 0) / 16 + P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq ip * P iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS M 1) / 24 - P iq ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 1) / 8 - P iq ip * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq ip * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq ip * M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq ip ^ (2 : ℕ) * M ip iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 - P iq ip *
    M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 + P iq ip *
    M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 8 +
    P iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 8 + P iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 1) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 3 (rowS C 0) (colS C 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 -
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 +
    P iq ip * path1 R 3 (rowS C 1) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 - P iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 +
    P iq ip * path1 R 5 (rowS M 0) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 +
    P iq ip * path1 R 5 (rowS M 1) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 -
    P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 -
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 +
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 -
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 +
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 +
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 -
    P iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 -
    P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + P iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 -
    P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 -
    P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 - P iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 -
    P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    P iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + M ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 4 - M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R 1 (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R 1 (rowS P 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 0) / 16 - M ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 - M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 +
    M ip iq * path1 R 3 (rowS P 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 12 - M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 1) / 4 + M iq ip * path1 R 3 (rowS C 0) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 +
    M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 +
    M iq ip * path1 R 3 (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS P 0) (colS P 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 4 +
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 4 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 4 +
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M iq ip * path1 R 1 (rowS P 1) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 +
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 +
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 +
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 + M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 +
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 +
    M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 24 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 +
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 + path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 4 +
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 1 (rowS C 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    path1 R 1 (rowS C 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 4 + path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    path1 R 1 (rowS C 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + path1 R 1 (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 -
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 1 (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 -
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 + path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) * path1 R (-1) (rowS P 0) (colS M 1) / 8 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS C 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 4 -
    path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 -
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS P 0) / 8 - path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 4 +
    path1 R 3 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 + path1 R 3 (rowS M 1) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 8 +
    path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + path1 R 3 (rowS M 1) (colS M 1) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 12 +
    path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) / 4 - path1 R 3 (rowS M 1) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) / 4 +
    path1 R 3 (rowS M 1) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 4 + path1 R 3 (rowS M 1) (colS P 1) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 -
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS P 1) / 4 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 4 +
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 4 + C ip ip * C ip iq * C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C ip iq * P iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 8 - C ip ip * C iq ip * C iq iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip * C iq ip * P ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 - C ip ip * C iq ip * P ip iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - C ip ip * C iq ip * P iq iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 + C ip ip * C iq ip * M ip iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 0) (colS P 0) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip *
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 1) / 4 -
    C ip ip * C iq iq * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 1) / 16 - C ip ip * C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip * P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS M 0) / 4 - C ip ip * P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS C 0) / 4 + C ip ip * P iq ip *
    M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C ip ip * P iq ip *
    M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 16 - C ip ip *
    P iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 8 + C ip ip *
    P iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 -
    C ip ip * P iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS M 1) / 8 +
    C ip ip * P iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    C ip ip * P iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS C 1) / 8 +
    C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 +
    C ip ip * P iq iq * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS C 0) (colS P 0) / 4 + C ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 4 - C ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS P 0) (colS C 0) / 4 + C ip ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 -
    C ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS C 1) (colS P 0) / 8 -
    C ip ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS P 1) (colS C 0) / 8 -
    C ip iq * C iq ip * C iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 -
    C ip iq * C iq ip * P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 -
    C ip iq * C iq ip * P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 +
    C ip iq * C iq ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 +
    C ip iq * C iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 -
    C ip iq * C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 4 -
    C ip iq * C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 4 -
    C ip iq * C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * C iq iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip iq * P iq ip * M ip ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 + C ip iq * P iq ip * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip iq * P iq ip * M iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 + C ip iq * P iq iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C iq ip *
    C iq iq * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C iq ip *
    P ip ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C iq ip *
    P ip iq * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C iq ip *
    P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C iq ip *
    P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 8 + C iq ip *
    P iq iq * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C iq ip *
    P iq iq * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C iq ip *
    P iq iq * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 4 + C iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    C iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 0) (colS P 1) / 4 +
    C iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 - C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq iq *
    P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 16 +
    P ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 -
    P ip ip * P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 8 -
    P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 -
    P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 +
    P ip iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 1) / 16 - P ip iq * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS M 0) / 4 + P ip iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 0) / 4 - P ip iq * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 0) / 4 + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P iq ip * M ip ip * M ip iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 + P iq ip * M ip ip * M iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 16 - P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 0) (colS C 1) / 4 +
    P iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 0) (colS P 1) / 4 +
    P iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq * M ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq iq * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + P iq iq * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 + P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 1) / 4 - P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 1) / 4 +
    P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 4 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS P 0) / 8 - M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS P 1) (colS P 1) / 8 + M iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS P 1) / 4) + ci ν *
    (C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P ip ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 0) / 2 + P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS C 0) / 2 + P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 + P ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 0) / 2 + P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 + P iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 + P iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂,
    R 5] (colS P 1) / 4 + P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
    P.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 +
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 +
    path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 +
    path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 +
    path1 R 1 (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 0) / 2 + path1 R 3 (rowS P 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, C.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, P.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂,
    R 3] (colS P 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, C.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1)
    [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 +
    path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS C 1) / 4 + path1 R 3 (rowS P 1) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS M 1) / 6 + path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 +
    path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 -
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 -
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 +
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 +
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 -
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 -
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 -
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 +
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 +
    path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) *
    path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) *
    path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) *
    path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip *
    C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 -
    C ip ip * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip *
    P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 -
    C ip ip * P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂,
    R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 - C ip ip * P iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 - C ip ip *
    P iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 -
    C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip *
    M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 - C ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 1) / 2 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - C ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 1) / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 +
    C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, R 3,
    R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3,
    R 3] (colS P 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip *
    pathSq R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-1) (rowS C 0) (colS M 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - C ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 -
    C ip ip * pathSq R 3 (rowS C 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 + C ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 -
    C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 - C ip ip *
    pathSq R 1 (rowS P 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 -
    C ip ip * pathSq R 1 (rowS P 1) (colS C 0) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 - C ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 -
    C ip iq * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip iq * C iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq * C iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip iq *
    C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    C ip iq * C iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 2 + C ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 2 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C iq ip * M ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip *
    M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 + C iq ip * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip *
    M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P ip ip *
    path1 R 1 (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip ip *
    path1 R 3 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 0) / 2 - P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P iq ip * M ip iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M ip iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
    M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 -
    P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 4 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - P iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 -
    P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3] (colS P 1) / 2 - P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 +
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 0) / 4 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 +
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS P 1) / 2 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 + M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 2 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1) [R 3, R 3,
    P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 + M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 +
    M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 +
    M iq ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS P 1) (colS P 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * pathSq R (-1) (rowS P 1) (colS C 1) *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 - M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 2 - path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 -
    path1 R 3 (rowS M 0) (colS P 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 2 + C ip ip * C ip iq * C iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) - C ip ip * C ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 - C ip ip * C iq ip *
    M ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C ip ip *
    C iq ip * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 +
    C ip ip * P iq ip * M ip iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS C 0) / 2 + C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1] (colS C 1) / 2 + C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip iq * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 0) / 2 - C ip iq * P ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1] (colS C 0) / 2 + C ip iq * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, R 1] (colS C 0) / 2 - C iq ip * C iq iq * M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C iq ip * C iq iq * M iq iq * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 - C iq ip * P ip iq * M ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C iq ip * P ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 + C iq ip *
    P ip iq * M iq iq * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 +
    C iq iq * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS C 1) / 2 + C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1)
    [R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + P ip ip * P ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS M 0) / 2 + P ip iq * P iq ip *
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS M 1) / 4 - P ip iq *
    M ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 +
    P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS C 1) [R 1, R 1,
    R 1] (colS C 0) / 2 + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS M 1)
    [R 3, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2) + (pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) +
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂,
    R 1] (colS C 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂,
    R 5, P.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂,
    R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 1) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3, R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) - path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS P 1) - path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) - path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) -
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) - path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) - path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1,
    R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + 2 *
    C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS C 0) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) + 2 * C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip * pathSq R 1 (rowS C 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) + C ip ip * pathSq R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS C 0) - C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq *
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1,
    C.toBlocks₂₂, R 1] (colS P 1) + C iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1, R 1] (colS P 1) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + P ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) +
    P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1,
    R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
    R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + P ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) + P ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) + P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) + M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1,
    R 1] (colS P 1) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) + M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) + M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
    pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
    R 1, R 1, R 1] (colS P 1) - 2 * C ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS C 0) - C iq iq * P ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS C 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resA6x4d` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_p` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resA6x4d_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4d ν R C P M =
      rowS P 0 ⬝ᵥ (fun y => solveR ν R (-1) (M *ᵥ resC4p1 ν R C P M) (Sum.inr y)) := by
  rw [resA6x4d]
  · rw [resC4p1, mulVec_elim, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **A group of the monomials of `a₆`** (360 + 565): the contributions listed in
`resA6x4e_eq`, each distributed into monomials in the critical entries, `(jν)⁻¹` and path words,
grouped by the powers of `(jν)⁻¹`. -/
def resA6x4e (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C ip ip ^ (3 : ℕ) * C ip iq * P ip ip * M iq ip / 32 - C ip ip ^ (3 : ℕ) *
    C iq ip * P ip ip * M ip iq / 32 + C ip ip ^ (2 : ℕ) * P ip ip ^ (2 : ℕ) * M ip iq *
    M iq ip / 256 + C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * P ip ip * M ip iq / 32 + C ip ip *
    C ip iq ^ (2 : ℕ) * C iq ip * P ip ip * M iq ip / 32 + C ip ip ^ (2 : ℕ) * C ip iq * C iq ip *
    P ip ip * M iq iq / 16 - C ip ip * C ip iq * C iq iq ^ (2 : ℕ) * P ip ip * M iq ip / 32 +
    C ip ip ^ (2 : ℕ) * C ip iq * C iq iq * P ip ip * M iq ip / 16 - C ip ip * C ip iq * P ip ip *
    P ip iq * M iq ip ^ (2 : ℕ) / 8 - C ip ip * C ip iq * P ip ip * P iq ip *
    M iq iq ^ (2 : ℕ) / 64 + C ip ip * C ip iq * P ip ip ^ (2 : ℕ) * M ip ip * M iq ip / 128 - 9 *
    C ip ip * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip * M iq iq / 128 - C ip ip * C iq ip *
    C iq iq ^ (2 : ℕ) * P ip ip * M ip iq / 32 + C ip ip ^ (2 : ℕ) * C iq ip * C iq iq * P ip ip *
    M ip iq / 16 + C ip ip * C iq ip * P ip ip * P ip iq * M ip ip ^ (2 : ℕ) / 64 + C ip ip *
    C iq ip * P ip ip * P ip iq * M iq iq ^ (2 : ℕ) / 16 + C ip ip * C iq ip * P ip ip * P iq ip *
    M ip iq ^ (2 : ℕ) / 32 - 3 * C ip ip * C iq ip * P ip ip ^ (2 : ℕ) * M ip ip * M ip iq / 128 +
    C ip ip * C iq ip * P ip ip ^ (2 : ℕ) * M ip iq * M iq iq / 128 - C ip ip * C iq iq *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 256 - 3 * C ip ip ^ (2 : ℕ) * P ip ip * P iq ip *
    M ip ip * M ip iq / 128 + 3 * C ip ip ^ (2 : ℕ) * P ip ip * P iq ip * M ip iq * M iq iq / 128 -
    C ip ip * C ip iq * C iq ip * C iq iq * P ip ip * M iq iq / 16 + C ip ip * C ip iq * P ip ip *
    P iq ip * M ip ip * M iq iq / 64 + 3 * C ip ip * C ip iq * P ip ip * P iq ip * M ip iq *
    M iq ip / 128 - C ip ip * C ip iq * P ip ip * P iq iq * M ip ip * M iq ip / 32 + C ip ip *
    C ip iq * P ip ip * P iq iq * M iq ip * M iq iq / 16 - 3 * C ip ip * C iq ip * P ip ip *
    P ip iq * M ip ip * M iq iq / 32 - 17 * C ip ip * C iq ip * P ip ip * P ip iq * M ip iq *
    M iq ip / 128 - C ip ip * C iq ip * P ip ip * P iq iq * M ip ip * M ip iq / 64 - C ip ip *
    C iq ip * P ip ip * P iq iq * M ip iq * M iq iq / 64 + 3 * C ip ip * C iq iq * P ip ip *
    P iq ip * M ip ip * M ip iq / 128 - 3 * C ip ip * C iq iq * P ip ip * P iq ip * M ip iq *
    M iq iq / 128) + ci ν ^ (4 : ℕ) * (C ip ip ^ (2 : ℕ) * C ip iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq * P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - C ip ip * C ip iq * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip ^ (2 : ℕ) * C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C ip ip ^ (2 : ℕ) * C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C ip ip ^ (2 : ℕ) * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 + C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) / 16 - C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 - C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 + C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 - C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + 3 * C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 + 3 * C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - C ip ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + 3 * C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + 3 * C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip ip * C ip iq * C iq ip * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip ip * C ip iq * C iq ip * P ip ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip ip * C ip iq * C iq iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * C ip iq * C iq iq * P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + C ip ip * C ip iq * P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * C ip iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + C ip ip * C ip iq * P ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * C ip iq * P ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 + C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * C ip iq * P ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - C ip ip * C ip iq * P ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * P ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * P ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip ip * C iq ip * C iq iq * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip * C iq ip * C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * C iq ip * P ip ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - C ip ip * C iq ip * P ip ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip ip * C iq ip * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip * C iq ip * P ip ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip ip * C iq ip * P ip ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C ip ip * C iq ip * P ip ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * P ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip ip * C iq iq * P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C iq iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C iq iq * P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip ip * C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * C iq iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq iq * P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 - C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 8 + C ip ip * P ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 - C ip ip * P ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 - C ip ip * P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 + C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip ip * P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip ip * P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - C ip ip * P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - C ip ip * P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 - C ip ip * P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + 3 * C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 - C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + 3 * C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - C ip ip * P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip ip * P ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 8 + C ip ip * P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 8) + ci ν ^ (3 : ℕ) * (C ip ip ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS M 0) / 8 - C ip ip ^ (2 : ℕ) *
    P ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 + C ip ip * P ip ip ^ (2 : ℕ) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + C ip ip ^ (2 : ℕ) * C ip iq * P ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C ip iq * P ip ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * C ip iq * P ip ip *
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C iq ip *
    P ip ip * pathSq R (-1) (rowS C 0) (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * C iq ip * P ip ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 - C ip ip * C iq ip * P ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * P ip ip *
    P ip iq * pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * P ip iq *
    path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 16 - C ip ip * P ip ip * P iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 16 - C ip ip * P ip ip * P iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 16 - C ip ip * P ip ip * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip ip * M ip ip *
    path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * P ip ip * M ip ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip *
    M ip iq * pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip ip * M ip iq *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C ip ip * P ip ip * M iq ip *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - C ip ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 1 (rowS M 0) (colS M 0) / 8 + C ip ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 0) / 8 -
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 +
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 -
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 -
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 +
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip *
    P ip ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C ip ip *
    P ip ip * path1 R 3 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS M 1) / 16 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - C ip ip *
    P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 +
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 +
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) / 8 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 -
    C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 +
    C ip ip * P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) / 16 - C ip ip * P ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 + C ip ip *
    C ip iq * C iq ip * P ip ip * pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip * C ip iq *
    C iq ip * P ip ip * pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * C ip iq * P ip ip *
    M iq ip * pathSq R (-1) (rowS C 0) (colS C 0) / 8 + C ip ip * C ip iq * P ip ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - C ip ip * C ip iq * P ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 + C ip ip * C ip iq * P ip ip * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip ip * C ip iq * P ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + C ip ip * C ip iq * P ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C ip ip * C iq ip * P ip ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * C iq ip * P ip ip * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq iq * P ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip * C iq iq * P ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip ip * C iq iq * P ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 + C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 + C ip ip * P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 + C ip ip * P ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * P ip ip * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 + C ip ip * P ip ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 - C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS P 0) / 16 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 - C ip ip * P ip ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS P 1) / 8 - C ip ip * P ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8) + ci ν ^ (2 : ℕ) * (-C ip ip ^ (3 : ℕ) * P ip ip *
    pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (3 : ℕ) * P ip ip *
    pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) *
    P ip ip * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 +
    C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 +
    C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 +
    C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS P 0) [R (-3), R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip *
    pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip *
    P ip ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 -
    C ip ip * P ip ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 0) / 4 - C ip ip * P ip ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip *
    P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 -
    C ip ip * P ip ip * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3,
    C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * P ip ip * pathW (rowS M 0) [R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P ip ip *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip *
    P ip ip * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 -
    C ip ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M iq ip * pathW (rowS C 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 - C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P ip ip * M iq ip *
    pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P ip ip *
    M iq ip * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C ip ip * P ip ip *
    M iq ip * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C ip ip *
    P ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    C ip ip * P ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS M 0)
    [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS M 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C ip ip * P ip ip * M iq ip * pathW (rowS P 0)
    [R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P ip ip * M iq ip *
    pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P ip ip *
    M iq ip * pathW (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip ip *
    P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 +
    C ip ip * P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 +
    C ip ip * P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 +
    C ip ip * P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C ip ip * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + C ip ip * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C ip ip *
    P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip ip *
    P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip ip *
    P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C ip ip *
    P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 4 + C ip ip *
    P ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C ip ip *
    P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 4 +
    C ip ip * P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 4 -
    C ip ip * C iq iq * P ip ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C ip ip * C iq iq * P ip ip * M iq ip * pathW (rowS M 0) [R 1, R 1,
    R 1] (colS P 1) / 4 - C ip ip * C iq iq * P ip ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3),
    R (-3)] (colS M 1) / 4 - C ip ip * P ip ip * P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS C 0) / 4)) +
  (ci ν ^ (3 : ℕ) * (-C ip ip ^ (3 : ℕ) * C iq ip * pathSq R (-1) (rowS P 0) (colS M 1) / 8 +
    C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS M 1) / 8 -
    C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip *
    C ip iq * M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip * C iq ip *
    C iq iq ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * C iq ip *
    C iq iq * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * C iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 16 - C ip ip ^ (2 : ℕ) * C iq ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 + C ip ip * C iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS C 0) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + 3 * C ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS M 1) / 32 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 - C ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 0) / 64 + C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * C ip iq * C iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 + C ip ip * C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 16 - C ip ip * C ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 0) / 32 - 3 * C ip ip * C ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 0) / 32 + C ip ip * C iq ip * C iq iq * M ip iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS M 1) / 16 - C ip ip * C iq ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 + 3 * C ip ip * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS M 1) / 16 - C ip ip * C iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS P 0) (colS M 1) / 16 - 3 * C ip ip * C iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS P 0) / 32 - C ip ip * C iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 - 7 * C ip ip * C iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 1) / 32 + C ip ip * C iq ip * M ip iq * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 0) / 32 - C ip ip * C iq iq * P ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq iq * P iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 - 3 * C ip ip * C iq iq * P iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS M 1) / 32 + C ip ip * C iq iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * C iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * C iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 0) / 64 - C ip ip * C iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 0) / 32 + C ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 16 + C ip ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 0) / 16) + ci ν ^ (2 : ℕ) * (-C ip ip ^ (3 : ℕ) * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    C iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 +
    C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS M 1) / 16 + C ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 0) / 8 - C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 0) / 8 - C ip ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 +
    C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * C ip iq * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip *
    C ip iq * P iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 +
    C ip ip * C ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 1) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip ip * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip *
    C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip *
    C ip iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 8 +
    C ip ip ^ (2 : ℕ) * C iq ip * C iq iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * C iq iq * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * C iq iq * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * C iq ip * P ip ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 - C ip ip * C iq ip * P ip iq *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - C ip ip * C iq ip *
    P iq iq * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 -
    C ip ip ^ (2 : ℕ) * C iq ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 4 - C ip ip * C iq ip ^ (2 : ℕ) * M ip iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C iq ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip * C iq ip * M ip iq * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip ip * C iq ip * M ip iq * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * C iq ip *
    M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip ip *
    C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip *
    C iq ip * path1 R (-1) (rowS C 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 -
    C ip ip * C iq ip * path1 R 1 (rowS C 1) (colS C 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 +
    C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 +
    C ip ip * C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 -
    C ip ip * C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8 + C ip ip * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS P 0) / 8 - C ip ip *
    C iq ip * path1 R 3 (rowS M 1) (colS P 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip *
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 +
    C ip ip * C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    C iq iq * P iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 -
    C ip ip * C iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 -
    C ip ip * C iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 -
    C ip ip * C iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 +
    C ip ip ^ (2 : ℕ) * P ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * P ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip *
    P ip ip * path1 R 3 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    P ip iq * path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 +
    C ip ip * P iq ip * M ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 8 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS M 1) / 4 + C ip ip * P iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip * P iq ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 16 + C ip ip * P iq ip *
    M iq iq ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 8 +
    C ip ip ^ (2 : ℕ) * P iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 8 - C ip ip * P iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 8 - C ip ip * P iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 + C ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip *
    P iq ip * path1 R 1 (rowS C 1) (colS M 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip *
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip *
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip *
    P iq ip * path1 R 3 (rowS M 1) (colS C 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 8 -
    C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 +
    C ip ip ^ (2 : ℕ) * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 1) / 4 - C ip ip * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 1) / 4 - C ip ip * M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + C ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip *
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 8 -
    C ip ip * M ip ip * path1 R (-3) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS P 0) / 8 + C ip ip * M ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip *
    M ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 8 - C ip ip *
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip *
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 8 -
    C ip ip * M ip ip * path1 R (-1) (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip *
    M ip ip * path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 +
    C ip ip * M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 + C ip ip * M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 + C ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 16 + C ip ip *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS P 0) / 16 + C ip ip *
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip *
    M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 -
    C ip ip ^ (2 : ℕ) * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 1) / 4 + C ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + C ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 - C ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 - C ip ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 +
    C ip ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    pathSq R (-1) (rowS P 0) (colS P 0) / 16 + C ip ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip *
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS P 1) / 4 + C ip ip *
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) (rowS P 0) (colS P 0) / 16 +
    C ip ip * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip * M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 4 + C ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 4 + C ip ip *
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 4 -
    C ip ip * M iq iq * path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 8 +
    C ip ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 4 + C ip ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 4 - C ip ip * M iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + C ip ip * C ip iq * C iq ip * C iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * C iq ip *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * C ip iq *
    C iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip *
    C ip iq * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 4 -
    C ip ip * C ip iq * P iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 8 - C ip ip * C ip iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C ip iq * P iq ip * M iq iq * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C ip iq * P iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C ip iq * M ip ip *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip ip * C ip iq *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip ip *
    C iq ip * C iq iq * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 -
    C ip ip * C iq ip * P ip ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 8 + C ip ip * C iq ip * P ip iq * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C iq ip * P ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * P iq ip * M ip iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 8 - C ip ip * C iq ip * P iq iq *
    M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C iq ip *
    P iq iq * M ip iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 8 + C ip ip *
    C iq ip * P iq iq * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 4 +
    C ip ip * C iq ip * M ip ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 0) / 8 + C ip ip * C iq ip * M ip ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS P 1) / 4 + C ip ip * C iq ip * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS P 1) / 8 - C ip ip * C iq ip * M ip iq * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip ip * C iq iq * P iq ip *
    M ip iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 16 - C ip ip * C iq iq *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 16 + C ip ip *
    P ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 8 +
    C ip ip * P ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 - C ip ip * P ip iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS C 0) / 4 + C ip ip * P ip iq * M iq ip * M iq iq * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip * P iq ip * M ip ip * M ip iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 16 + C ip ip *
    P iq iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 -
    C ip ip * P iq iq * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 4 - C ip ip * P iq iq * M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 2) + ci ν * (-C ip ip ^ (3 : ℕ) * C iq ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 0)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 + C ip ip ^ (2 : ℕ) *
    C iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 -
    C ip ip * C iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW (rowS P 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * P ip ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    P ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 -
    C ip ip * P ip ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * P iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    P iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 -
    C ip ip * P iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂,
    R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 + C ip ip ^ (3 : ℕ) * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 -
    C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 +
    C ip ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    C ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 4 +
    C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS P 0) / 4 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS P 1) / 2 + C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 - C ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS M 0) / 2 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 1) / 2 -
    C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS P 0) / 4 + C ip ip ^ (2 : ℕ) * pathSq R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS P 0) (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS P 1) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS C 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS C 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS C 0) *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS C 0) *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 - C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip * pathSq R (-1) (rowS P 0) (colS M 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 - C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 -
    C ip ip * pathSq R (-1) (rowS P 0) (colS M 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 - C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip * pathSq R (-1) (rowS P 0) (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 - C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS P 0) *
    path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS P 0) *
    path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 +
    C ip ip * pathSq R (-1) (rowS P 0) (colS P 1) *
    path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * C ip iq * C iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C ip iq * C iq ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * C ip iq * C iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip *
    C ip iq * C iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1), R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - C ip ip * C ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 - C ip ip *
    C ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip * C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip * C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip ^ (2 : ℕ) * C iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C ip ip * C iq ip * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip ip *
    C iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS P 1) / 2 - C ip ip * C iq ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) * C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    C iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 +
    C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C ip ip * C iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C ip ip *
    C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 1) / 2 + C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip ip * C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip * C iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 2 - C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P iq ip * M ip iq *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    P iq ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 +
    C ip ip * P iq ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * M ip iq * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 4 + C ip ip * P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip * P iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip *
    P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 +
    C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 1) / 2 + C ip ip * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) / 2 - C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS P 0) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 - C ip ip * M ip iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - C ip ip *
    M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS C 0) / 4 + C ip ip * M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 4 -
    C ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 0) / 4 + C ip ip * M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip * M iq ip * M iq iq *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 - C ip ip *
    M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS C 1) / 2 - C ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS P 1) / 2 - C ip ip * M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 - C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 0) / 2 -
    C ip ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS P 0) / 4 + C ip ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 2 -
    C ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 2 - C ip ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 2 -
    C ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 0) / 2 + C ip ip * M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS P 0) (colS C 0) / 2 - C ip ip *
    M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) (rowS P 0) (colS P 0) / 4 +
    C ip ip * M iq ip * pathSq R 1 (rowS C 1) (colS P 1) * pathSq R (-1) (rowS P 0) (colS M 1) / 2 -
    C ip ip * M iq ip * pathSq R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-1) (rowS P 0) (colS P 1) / 2 - C ip ip * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    pathSq R (-1) (rowS P 0) (colS C 0) / 2 - C ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) (rowS P 0) (colS P 0) / 4 - C ip ip *
    M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) (rowS P 0) (colS P 1) / 2 -
    C ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 + C ip ip *
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    C ip ip * M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) / 2 + C ip ip * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C ip iq * C iq iq *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip * C ip iq *
    P ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    C ip iq * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * C iq ip * C iq iq * M ip ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * C iq iq * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * P ip iq * M ip ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip * P ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq ip *
    P ip iq * M iq iq * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    C iq iq * P iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 +
    C ip ip * C iq iq * M ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS P 0) / 4 + C ip ip * C iq iq * M iq ip * M iq iq * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), R (-1)] (colS P 1) / 2 + C ip ip * P ip iq * M ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2) + (C ip ip ^ (4 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) -
    C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1, R 1] (colS C 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (3 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1),
    C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3,
    R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂,
    R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂,
    R 3] (colS P 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
    R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3),
    M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    C ip ip ^ (3 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) - C ip ip ^ (2 : ℕ) *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip ^ (2 : ℕ) * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂,
    R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂,
    R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1),
    P.toBlocks₂₂, R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂,
    R (-3)] (colS M 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂,
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - 2 * C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1,
    R 1] (colS P 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS C 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - 2 *
    C ip ip ^ (2 : ℕ) * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
    R (-1), R (-1)] (colS C 1) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3),
    R (-3)] (colS M 1) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), P.toBlocks₂₂,
    R (-3)] (colS M 1) - 2 * C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS M 0) + C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS C 0) - C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) *
    pathSq R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) + C ip ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS C 1) + C ip ip * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) + C ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) + C ip ip *
    C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) + C ip ip ^ (2 : ℕ) * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) - C ip ip * C iq iq *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) -
    C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1),
    R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip * C iq iq * M iq ip *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip *
    C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂,
    R 1] (colS P 1) - C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C ip ip * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip * C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS C 1) + 2 * C ip ip ^ (2 : ℕ) *
    P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1),
    R (-1)] (colS M 0) - C ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1),
    M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) - C ip ip * P ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * P ip iq *
    M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    C ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂,
    R (-1)] (colS M 0) - C ip ip * P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1),
    R (-1)] (colS C 1) - C ip ip * M iq ip * pathSq R 1 (rowS C 0) (colS P 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) -
    C ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW (rowS P 0) [R (-1), R (-1),
    R (-1)] (colS M 0) - C ip ip * M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * C iq iq * P ip iq * M iq ip * pathW (rowS P 0)
    [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **The group `resA6x4e` is the expanded sum of its contributions**: the critical-row and
stable-row parts of `(X (solveR ν R m t))_p` for the listed terms `t` of the
right-hand sides of `ModalSixthOrder.resC5…` (with the sign they carry there). -/
@[tmio T, powerlib_foundation] theorem resA6x4e_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6x4e ν R C P M =
      -(P ip ip * solveR ν R (-1) (C ip ip • resC4m1 ν R C P M) ip) + -(rowS P 0 ⬝ᵥ (fun y => solveR
      ν R (-1) (C ip ip • resC4m1 ν R C P M) (Sum.inr y))) := by
  rw [resA6x4e]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [resC4m1, elim_smul, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field
  · rw [resC4m1, elim_smul, solveR_m1]
    simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1,
      pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, Sum.elim_inr]
    poly_field

end powerlib.ParametricResonance.ModalSixthExpandedA4
