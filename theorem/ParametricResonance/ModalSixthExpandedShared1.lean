import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalSixthOrder

/-! # Block cores at sixth order: the c₅(1) contributions shared by `a₆` and `b₆`, part 1

`ModalSixthOrder.resA6` and `resB6` read the fifth-order harmonics `c₅(1)` and `c₅(−1)` both:
`a₆ = (C c₅(1) + A₊ c₅(−1) + A₋ c₅(3))_p` and `b₆ = (C c₅(−1) + A₊ c₅(−3) + A₋ c₅(1))_q`. This file
expands, once for both, the contributions to c₅(1) of the terms t₁ = `C *ᵥ resC4p1 ν R C P M`, t₂ =
`P *ᵥ resC4m1 ν R C P M`, t₃ = `M *ᵥ resC4p3 ν R C P M` of `ModalSixthOrder.resC5p1` (6508
monomials), each an explicit polynomial in the critical entries `X_ab` (`X = C, A₊, A₋`), the
critical unit `(jν)⁻¹` and the path words `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`,
`path2`, `ModalFourthOrder.pathW`) through at most five resolvents `R(m) = (jmν − A_s)⁻¹`:

* the critical row `q` (the row `p` vanishes: `BlockThirdOrderClosedForm.solveR_p1_ip`), without
  the factor `C_pq` (in `a₆`) or `(A₋)_qq` (in `b₆`): `c5p1q1`, `c5p1q2`, `c5p1q3`;
* the stable rows dotted with a row vector `u` (path words are linear in their first vector;
  `u = rowS C 0` in `a₆`, `u = rowS M 1` in `b₆`): `c5p1s1`, `c5p1s2`, `c5p1s3`;
* `c5p1q1_eq`, `c5p1q2_eq`, `c5p1q3_eq`, `c5p1s1_eq`, `c5p1s2_eq`, `c5p1s3_eq`: each shared
  polynomial is its contribution (proof: the harmonics in resolvent form, the solve by parts,
  distribution of `mulVec` and `dotProduct`, and `ring`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)`, any row vector `u`
  and modal matrices `C`, `A₊`, `A₋`; an identity of polynomials in non-commuting path words.
* Used by the groups `resA6x1a`, `resA6x1b`, `resA6x1c`, `resA6x1d`, `resA6x2a`, `resA6x2b` of `a₆`
  and `resB6x6a`, `resB6x6b`, `resB6x6c`, `resB6x6d`, `resB6x7a`, `resB6x7b` of `b₆`
  (`ModalSixthExpandedA1`, `ModalSixthExpandedA2`, `ModalSixthExpandedB6`, `ModalSixthExpandedB7`);
  the whole coefficients: `ModalSixthExpanded.resA6_expanded`, `resB6_expanded`.
* Generic mathematics; no model family.

Source: split off the groups `ModalSixthExpandedA1`, `ModalSixthExpandedA2`, `ModalSixthExpandedB6`,
`ModalSixthExpandedB7` (the wave-15 expansion of `a₆`, `b₆` as sums of path words,
`theorem/ParametricResonance/ModalSixthExpanded.lean`), where each of these contributions was
expanded twice, once for `a₆` and once for `b₆`. The shared polynomials were produced by a generator
outside the library from those expanded groups: it factors out the critical factor, or puts `u` in
place of the row vector, and checks in exact rational arithmetic that the factor times the shared
polynomial, or the shared polynomial at the row vector, reproduces the monomials of both groups;
proved here by `ring`. `ModalSixthOrder.resC5p1`, `ModalSixthOrder.resC5m1`,
`BlockThirdOrderClosedForm.solveR_p1`, `BlockThirdOrderClosedForm.solveR_m1`,
`ModalThirdOrder.mulVec_elim`, `ModalThirdOrder.elim_smul`
(`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`).

Results.
* `c5p1q1`, `c5p1q2`, `c5p1q3` — the critical row `q` of c₅(1) for the terms (definitions).
* `c5p1s1`, `c5p1s2`, `c5p1s3` — the stable rows of c₅(1) for the terms, dotted with `u`
  (definitions).
* `c5p1q1_eq`, `c5p1q2_eq`, `c5p1q3_eq`, `c5p1s1_eq`, `c5p1s2_eq`, `c5p1s3_eq` — each shared
  polynomial is its contribution.

Corrections.
None: an expansion of `ModalSixthOrder.resC5p1` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedShared1

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (pathW)
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthOrder

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the critical row `q` for the term `C *ᵥ resC4p1 ν R C P M`, expanded** (1081
monomials): `solveR ν R 1 t iq` for the term `t` of `ModalSixthOrder.resC5p1`, distributed into
monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`; read
as `C_pq · c5p1q1` in `resA6x1a` and `(A₋)_qq · c5p1q1` in `resB6x6a`. -/
def c5p1q1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C iq ip * C iq iq ^ (4 : ℕ) / 32 + 7 * C iq iq ^ (3 : ℕ) * P iq ip *
    M iq iq / 256 - 3 * C ip ip * C iq ip * C iq iq ^ (3 : ℕ) / 32 - C ip ip ^ (3 : ℕ) * C iq ip *
    C iq iq / 32 + 3 * C ip ip ^ (2 : ℕ) * C iq ip * C iq iq ^ (2 : ℕ) / 32 - 7 * C ip ip *
    C iq iq ^ (2 : ℕ) * P iq ip * M iq iq / 128 + 7 * C ip ip ^ (2 : ℕ) * C iq iq * P iq ip *
    M iq iq / 256 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * C iq iq ^ (2 : ℕ) / 32 + 3 * C iq ip *
    C iq iq ^ (2 : ℕ) * P ip ip * M iq iq / 128 + 3 * C iq ip ^ (2 : ℕ) * C iq iq * P ip iq *
    M iq iq / 64 - 3 * C iq ip * C iq iq ^ (2 : ℕ) * P iq iq * M iq iq / 128 + C iq iq * P ip ip *
    P iq ip * M iq iq ^ (2 : ℕ) / 192 + C iq iq ^ (3 : ℕ) * P ip ip * M iq ip / 32 + C iq iq *
    P ip ip ^ (2 : ℕ) * M iq ip * M iq iq / 128 - C iq iq * P iq ip * P iq iq *
    M iq iq ^ (2 : ℕ) / 192 - C iq iq ^ (3 : ℕ) * P iq ip * M ip ip / 32 - 7 * C iq iq *
    P iq ip ^ (2 : ℕ) * M ip iq * M iq iq / 256 - C iq iq ^ (3 : ℕ) * P iq iq * M iq ip / 32 + 3 *
    C iq iq * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq / 128 + 3 * C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * C iq iq / 32 - 3 * C ip ip * C iq ip * C iq iq * P ip ip * M iq iq / 128 +
    3 * C ip ip * C iq ip * C iq iq * P iq iq * M iq iq / 128 - C ip ip * C iq iq ^ (2 : ℕ) *
    P ip ip * M iq ip / 16 + C ip ip ^ (2 : ℕ) * C iq iq * P ip ip * M iq ip / 32 -
    C ip ip ^ (2 : ℕ) * C iq iq * P iq ip * M ip ip / 32 + C ip ip * C iq iq ^ (2 : ℕ) * P iq ip *
    M ip ip / 16 - C ip ip ^ (2 : ℕ) * C iq iq * P iq iq * M iq ip / 32 + C ip ip *
    C iq iq ^ (2 : ℕ) * P iq iq * M iq ip / 16 - C ip iq * C iq ip * C iq iq * P iq ip *
    M iq iq / 32 + 3 * C ip iq * C iq iq ^ (2 : ℕ) * P iq ip * M iq ip / 128 + C iq ip ^ (2 : ℕ) *
    C iq iq * P ip ip * M ip iq / 64 - C iq ip ^ (2 : ℕ) * C iq iq * P ip iq * M ip ip / 16 +
    C iq ip * C iq iq ^ (2 : ℕ) * P ip iq * M iq ip / 8 - 13 * C iq ip * C iq iq ^ (2 : ℕ) *
    P iq ip * M ip iq / 128 + C iq ip * C iq iq ^ (2 : ℕ) * P iq iq * M ip ip / 32 +
    C iq ip ^ (2 : ℕ) * C iq iq * P iq iq * M ip iq / 64 + C iq iq * P ip ip * P ip iq *
    M iq ip ^ (2 : ℕ) / 8 - C iq iq * P ip ip * P iq ip * M ip ip ^ (2 : ℕ) / 64 - C iq iq *
    P ip ip * P iq iq * M iq ip * M iq iq / 64 + C iq iq * P ip ip ^ (2 : ℕ) * M ip ip *
    M iq ip / 64 + 5 * C iq iq * P ip iq * P iq ip * M iq ip * M iq iq / 64 - C iq iq * P ip iq *
    P iq iq * M iq ip ^ (2 : ℕ) / 8 - C iq iq * P iq ip * P iq iq * M ip ip ^ (2 : ℕ) / 64 +
    C iq iq * P iq ip * P iq iq * M ip ip * M iq iq / 64 + C iq iq * P iq ip ^ (2 : ℕ) * M ip ip *
    M ip iq / 32 - C iq iq * P iq iq ^ (2 : ℕ) * M ip ip * M iq ip / 32 - 3 * C ip ip * C ip iq *
    C iq iq * P iq ip * M iq ip / 128 - C ip ip * C iq ip * C iq iq * P ip iq * M iq ip / 8 + 13 *
    C ip ip * C iq ip * C iq iq * P iq ip * M ip iq / 128 - C ip ip * C iq ip * C iq iq * P iq iq *
    M ip ip / 32 - 5 * C ip iq * C iq ip * C iq iq * P ip ip * M iq ip / 64 + C ip iq * C iq ip *
    C iq iq * P iq ip * M ip ip / 64 + 7 * C ip iq * C iq ip * C iq iq * P iq iq * M iq ip / 64 -
    17 * C iq iq * P ip ip * P iq ip * M ip iq * M iq ip / 384 - 11 * C iq iq * P ip iq * P iq ip *
    M ip ip * M iq ip / 128 + 17 * C iq iq * P iq ip * P iq iq * M ip iq * M iq ip / 384) +
    ci ν ^ (4 : ℕ) * (C iq iq ^ (3 : ℕ) * path1 R 1 (rowS C 1) (colS C 0) / 16 + 3 *
    C iq iq ^ (2 : ℕ) * M iq iq * path1 R 3 (rowS C 1) (colS P 0) / 64 + C iq iq ^ (3 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + 3 * C iq iq ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + C iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS P 0) / 96 + C iq iq ^ (3 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C ip ip * C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - 3 * C ip ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - C ip ip * C iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - 3 * C ip ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - C ip ip * C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - 3 * C ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 64 + C ip ip ^ (2 : ℕ) * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 128 - C ip iq * C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - C iq ip ^ (2 : ℕ) * C iq iq *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + 3 * C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - C iq ip ^ (2 : ℕ) * C iq iq *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - C iq ip ^ (2 : ℕ) * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 32 - C iq ip * C iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 + C iq ip ^ (2 : ℕ) * P ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 + C iq iq ^ (2 : ℕ) * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + C iq iq * P ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 32 + C iq iq ^ (2 : ℕ) * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C iq iq * P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS M 0) / 32 + C iq iq * P ip ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 32 + C iq iq * P ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 32 - 3 * C iq iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 - C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + 5 * C iq iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 64 + 7 * C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 128 + C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq iq * P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - 3 * C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + 3 * C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 32 + C iq iq * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 - 3 * C iq iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - C iq iq * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - C iq iq ^ (2 : ℕ) * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C iq iq ^ (2 : ℕ) * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C iq iq * P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C iq iq * P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C iq iq * P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C iq iq ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C iq iq * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 32 - C iq iq ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + C iq iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS P 0) / 32 + C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) / 8 + C iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) / 64 - 3 * C iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 64 - C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 96 + P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 32 - P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS P 0) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 64 + P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 0) / 32 + P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) / 8 + P iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 48 - P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 128 - P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) / 32 - 3 * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 64 + C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C ip ip * C iq ip * C iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip * C iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + C ip ip * C iq ip * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip * C iq ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - C ip ip * C iq ip * P ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - 3 * C ip ip * C iq ip * P iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 + C ip ip * C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C ip ip * C iq iq * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - C ip ip * C iq iq * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip ip * C iq iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * C iq iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 16 + C ip ip * C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - 3 * C ip ip * C iq iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + C ip ip * C iq iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * C iq iq * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C ip ip * C iq iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip ip * C iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C ip ip * C iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C ip ip * C iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + C ip ip * C iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C ip ip * P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C ip iq * C iq ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - C ip iq * C iq ip * C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 32 + C ip iq * C iq ip * P iq iq *
    path1 R 1 (rowS C 1) (colS M 0) / 32 + 3 * C ip iq * C iq iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 64 + C ip iq * C iq iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 32 - C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C ip iq * C iq iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 32 - C iq ip * C iq iq * P ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 + C iq ip * C iq iq * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + 3 * C iq ip * C iq iq * P ip ip *
    path1 R 1 (rowS C 1) (colS M 1) / 64 + C iq ip * C iq iq * P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * C iq iq * P ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + C iq ip * C iq iq * P ip ip *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq ip * C iq iq * P ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 8 + C iq ip * C iq iq * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C iq ip * C iq iq * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C iq ip * C iq iq * P ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - C iq ip * C iq iq * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 - C iq ip * C iq iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C iq ip * C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C iq ip * C iq iq * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + C iq ip * C iq iq * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + 5 * C iq ip * C iq iq * P iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - C iq ip * C iq iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C iq ip * C iq iq * P iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * C iq iq * P iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C iq ip * C iq iq * P iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq ip * C iq iq * M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 - C iq ip * C iq iq * M ip ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C iq ip * C iq iq * M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C iq ip * C iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq ip * C iq iq * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C iq ip * C iq iq * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C iq ip * C iq iq * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + C iq ip * C iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + C iq ip * C iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + C iq ip * C iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) / 16 + C iq ip * C iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + C iq ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 8 - 3 * C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 + C iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C iq iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + C iq iq * P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C iq iq * P ip ip * P iq ip *
    path1 R 3 (rowS M 1) (colS M 1) / 48 - C iq iq * P ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - C iq iq * P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C iq iq * P ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) / 16 + C iq iq * P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 8 - C iq iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq iq * P ip ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 0) / 16 + C iq iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq iq * P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) / 16 - C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C iq iq * P ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS M 0) / 64 + C iq iq * P ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C iq iq * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C iq iq * P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq * P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C iq iq * P iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C iq iq * P iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + C iq iq * P iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS M 1) / 96 + C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C iq iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C iq iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq iq * P iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - 3 * C iq iq * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - 3 * C iq iq * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 - 3 * C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 + C iq iq * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 32 + C iq iq * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 32 + C iq iq * P iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 32 + C iq iq * P iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C iq iq * P iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C iq iq * P iq iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - 3 * C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - C iq iq * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C iq iq * P iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - C iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 0) / 16 + C iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) / 32 + C iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 + C iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) / 48 + C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 + P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 8 - P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 96 + P ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 64 - 3 * P ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 64 + P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 64 - P ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 8 - P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 8 - P iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + P iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 96 + P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 32) + ci ν ^ (3 : ℕ) * (C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) ^ (2 : ℕ) / 8 + C iq iq ^ (2 : ℕ) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 + C iq iq ^ (2 : ℕ) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 + C iq iq ^ (2 : ℕ) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 +
    C iq iq * M iq iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 + C iq iq * M iq iq *
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 + C iq iq ^ (2 : ℕ) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 0) / 8 + C iq iq ^ (2 : ℕ) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS C 0) / 8 + C iq iq * M iq iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 +
    C iq iq * M iq iq * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 16 + C iq iq * M iq iq *
    path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 + C iq iq * M iq iq * path2 R 1 (-1)
    (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 + C iq iq ^ (2 : ℕ) * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS M 0) / 8 + C iq iq ^ (2 : ℕ) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS C 0) / 8 + P ip ip ^ (2 : ℕ) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 16 -
    P iq ip * M iq iq ^ (2 : ℕ) * pathSq R 1 (rowS C 1) (colS P 1) / 16 + P iq ip * M iq iq * path2
    R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M iq iq * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M iq iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂
    (colS M 1) / 16 + M ip ip ^ (2 : ℕ) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 0) / 16 -
    M iq ip * M iq iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 1) / 8 + M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 + M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 + C ip ip ^ (2 : ℕ) *
    C iq ip * pathSq R 1 (rowS C 1) (colS C 1) / 8 + C ip ip * C iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - C ip ip * C iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 1) / 8 - C ip ip * C iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 -
    C ip ip * C iq ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 8 - C ip ip *
    C iq iq ^ (2 : ℕ) * pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * C iq iq * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - C ip ip * C iq iq ^ (2 : ℕ) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * C iq iq * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 - C ip ip * C iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * C iq iq * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 - C ip ip * C iq iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 - C ip ip * C iq iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip ip * C iq iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - C ip ip * C iq iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 - C ip ip * C iq iq * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * C iq iq * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * P iq ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 32 - C ip ip * P iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS M 1) / 32 - C ip ip * P iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 32 -
    C ip ip * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 - C ip ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 - C ip ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 32 - C ip iq *
    C iq ip ^ (2 : ℕ) * pathSq R 1 (rowS C 1) (colS C 1) / 8 + C ip iq * C iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 - C ip iq * P iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * P iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS M 0) / 16 + C ip iq * P iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 16 -
    C ip iq * M iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 - C ip iq * M iq ip *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 16 + C ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 - C ip iq *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 1) (colS C 0) / 8 - C iq ip * C iq iq *
    M iq iq * pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * C iq iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 - C iq ip * C iq iq * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 - C iq ip * C iq iq * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 - C iq ip * C iq iq * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    C iq ip * C iq iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 4 + C iq ip * C iq iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip * C iq iq * path2 R 1 (-1)
    (rowS C 1) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip * C iq iq * path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) / 8 - C iq ip * C iq iq * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 +
    C iq ip * C iq iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 + C iq ip * C iq iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 - C iq ip * C iq iq * path2 R (-1) (-1)
    (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - C iq ip * C iq iq * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) / 8 + C iq ip * C iq iq * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂
    (colS M 1) / 8 + C iq ip * C iq iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 8 +
    C iq ip * P ip ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P ip ip *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P ip iq * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * P ip iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 - C iq ip * P iq iq * M iq iq * pathSq R 1 (rowS C 1) (colS C 1) / 8 + C iq ip *
    P iq iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P iq iq * path2 R 1 3
    (rowS C 1) M.toBlocks₂₂ (colS C 1) / 16 + C iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - C iq ip * M ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS P 0) / 8 - C iq ip * M ip iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 -
    C iq ip * path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 0) (colS P 0) / 16 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 3 (rowS C 0) (colS P 1) / 8 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 (rowS C 1) (colS C 1) / 8 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 1) / 8 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 1) / 16 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 0) (colS C 0) / 16 + C iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 1) / 16 - C iq ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + C iq iq * P ip ip *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 8 + C iq iq * P ip ip * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) / 8 + C iq iq * P ip ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS C 0) / 8 + C iq iq * P ip ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 +
    C iq iq * P ip ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C iq iq * P ip ip *
    path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P iq ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS C 0) / 8 + 3 * C iq iq * P iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS M 1) / 32 + 3 * C iq iq * P iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 32 -
    C iq iq * P iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 - C iq iq * P iq ip *
    path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 - C iq iq * P iq ip * path2 R 1 (-1)
    (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + C iq iq * P iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS C 1) / 16 + C iq iq * P iq ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 16 +
    C iq iq * P iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 16 - C iq iq * P iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + C iq iq * P iq ip * path2 R (-1) 1
    (rowS P 1) M.toBlocks₂₂ (colS M 1) / 16 - C iq iq * P iq iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P iq iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 - C iq iq * P iq iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 -
    C iq iq * P iq iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - C iq iq * P iq iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - C iq iq * P iq iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C iq iq * M ip ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS P 0) / 8 - C iq iq * M ip ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 -
    C iq iq * M ip ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 - C iq iq * M ip ip *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 - C iq iq * M ip ip * path2 R (-1) 1
    (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 - C iq iq * M ip ip * path2 R (-1) (-3) (rowS P 1)
    P.toBlocks₂₂ (colS M 0) / 8 - C iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS P 0) (colS P 1) / 8 - C iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 + C iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 + C iq iq * M iq ip * path2 R 3 3 (rowS C 0)
    C.toBlocks₂₂ (colS P 0) / 8 + C iq iq * M iq ip * path2 R 3 1 (rowS C 0) P.toBlocks₂₂
    (colS C 0) / 8 - C iq iq * M iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 8 -
    C iq iq * M iq ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 8 + C iq iq * M iq ip *
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 8 - C iq iq * M iq ip * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS P 1) / 8 + C iq iq * M iq ip * path2 R 1 1 (rowS P 0) C.toBlocks₂₂
    (colS C 0) / 8 + C iq iq * M iq ip * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 +
    C iq iq * M iq ip * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 - C iq iq * M iq ip *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 8 - C iq iq * M iq ip * path2 R (-1) 1
    (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 - C iq iq * M iq ip * path2 R (-1) (-3) (rowS P 1)
    P.toBlocks₂₂ (colS M 1) / 8 - C iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - C iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C iq iq * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + C iq iq * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 - C iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS P 0) / 8 - C iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + C iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 1) / 4 - C iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C iq iq * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C iq iq * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 + C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 1) / 4 + C iq iq * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 + 3 * C iq iq * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + 3 * C iq iq * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C iq iq * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS C 1) (colS P 1) / 8 - C iq iq * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq iq * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 1) / 8 - C iq iq * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - C iq iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 0) / 16 - C iq iq * path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq iq * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + C iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq iq * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 3 (rowS P 0) (colS P 0) / 16 + C iq iq * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 24 + C iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + P ip ip * P iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS M 1) / 24 - P ip ip * M iq ip * M iq iq * pathSq R 1 (rowS C 1) (colS P 1) / 8 + P ip ip *
    M iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 8 + P ip ip * M iq ip * path2 R 1 3
    (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M iq ip * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 1) / 8 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS M 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 3 (rowS C 0) (colS C 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 1 (rowS C 1) (colS M 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 - P ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 5 (rowS M 0) (colS P 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS M 0) / 8 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS M 0) / 8 + P ip ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 0) / 16 + P ip ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 5 (rowS M 1) (colS P 0) / 16 + P ip ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS M 0) / 16 - P ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS M 0) / 8 + P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + P ip iq * P iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS M 0) / 32 - P ip iq * M iq ip * M iq iq * pathSq R 1 (rowS C 1) (colS P 0) / 8 + P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS M 0) / 8 + P ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 + P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 1) (colS M 0) / 8 + P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + P iq ip * P iq iq *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 48 - P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS C 1) (colS P 1) / 16 + P iq ip * M ip ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq ip * M ip ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 1) / 8 - P iq ip * M ip ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 -
    P iq ip * M ip ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 8 - P iq ip ^ (2 : ℕ) *
    M ip iq * pathSq R 1 (rowS C 1) (colS M 1) / 32 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + P iq ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 3 (rowS C 0) (colS C 1) / 16 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 1) / 8 + P iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 1 (rowS C 1) (colS M 1) / 16 - P iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + P iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P iq ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 5 (rowS M 0) (colS P 1) / 16 + P iq ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS M 1) / 16 + P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 1) / 32 - P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 32 + P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 5 (rowS M 1) (colS P 1) / 32 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS M 1) / 32 - P iq ip * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS M 1) / 16 - P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 16 + P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - P iq iq * M iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 1) / 8 - P iq iq * M iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 -
    P iq iq * M iq ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 8 + P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS M 1) / 16 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 - P iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq iq *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 1) (colS M 1) / 16 + M ip ip * M iq ip *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 1) / 8 - M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 - M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS C 1) (colS P 0) / 8 - M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) / 8 - M ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 0) / 8 + M ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 16 - M ip ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 0) / 16 + M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 - M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 - M ip iq * M iq ip *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS P 0) / 32 - M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 24 - M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 1) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS C 1) (colS P 0) / 8 - M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS C 1) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 (rowS P 0) (colS C 0) / 8 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 (rowS C 1) (colS C 1) / 8 - M iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 32 - M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) / 32 - M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS C 1) (colS P 0) / 8 + C ip ip * C ip iq *
    C iq ip * pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * C ip iq * P iq ip *
    pathSq R 1 (rowS C 1) (colS M 0) / 16 + C ip ip * C iq ip * C iq iq *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip * C iq iq *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 + C ip ip * C iq ip * C iq iq *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip * C iq ip * C iq iq *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq ip * P ip ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 16 - C ip ip * C iq ip * P ip iq *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 - C ip ip * C iq ip * P iq iq *
    pathSq R 1 (rowS C 1) (colS M 1) / 16 + C ip ip * C iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 - C ip ip * C iq iq * P ip ip *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 - C ip ip * C iq iq * P ip ip *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 + C ip ip * C iq iq * P iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - 3 * C ip ip * C iq iq * P iq ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 32 + C ip ip * C iq iq * P iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * C iq iq * P iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 + C ip ip * C iq iq * P iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * C iq iq * P iq iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C iq iq * M ip ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 + C ip ip * C iq iq * M ip ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 - C ip ip * C iq iq * M iq ip *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 + C ip ip * C iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - C ip ip * C iq iq * M iq ip *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 + C ip ip * C iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 - C ip ip * P ip ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 + C ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 + C ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 32 + C ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 - C ip iq * C iq ip * C iq iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip iq * C iq ip * C iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * C iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip * P ip ip *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 - C ip iq * C iq ip * P iq ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 16 + C ip iq * C iq ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C ip iq * C iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + C ip iq * P iq ip * M ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 + C ip iq * P iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C iq ip * C iq iq * M ip ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C iq ip * C iq iq * M ip ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C iq ip * C iq iq * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 + C iq ip * C iq iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C iq ip * P ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 - C iq ip * P ip iq * M ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C iq ip * P ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 - C iq ip * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 1) / 16 + C iq ip * P iq iq * M ip ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 - C iq ip * P iq iq * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 16 + C iq iq * P ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C iq iq * P ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C iq iq * P ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - 3 * C iq iq * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 32 - C iq iq * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 - C iq iq * P iq ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 + C iq iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C iq iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C iq iq * P iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 1) / 8 + C iq iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C iq iq * P iq iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C iq iq * P iq iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C iq iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 + C iq iq * P iq iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 + P ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 - P ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS M 0) / 16 - P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 16 + P ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS M 1) / 32 - P ip iq * P iq iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS M 0) / 8 + P ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 8 + P iq ip * M ip ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS P 0) / 16 + P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 32 - P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 0) / 8) + ci ν ^ (2 : ℕ) * (-C iq ip * M iq iq * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq ip * M iq iq * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq ip * M iq iq * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq ip * M iq iq * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq iq * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq iq * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 4 + P ip ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + P iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 + P iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 + P iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 8 + P iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 8 + P iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 8 + P iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 - M ip ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 - M ip ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - M ip ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 4 - M ip ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - M ip ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - M ip ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + M iq ip * M iq iq * pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 + M iq ip * M iq iq * pathW
    (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 4 + path1 R 3 (rowS C 0) (colS P 0) *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS C 0) (colS P 0) * path2 R 1
    3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 1
    (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1)
    (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 - M iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 1) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 1) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 3 3 (rowS C 0)
    C.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 3 1 (rowS C 0)
    P.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 5 3 (rowS M 0)
    P.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 1 (rowS P 0)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 3 (rowS P 0)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 (-1) (rowS P 0)
    P.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 3 3 (rowS C 1)
    C.toBlocks₂₂ (colS P 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 3 1 (rowS C 1)
    P.toBlocks₂₂ (colS C 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 5 3 (rowS M 1)
    P.toBlocks₂₂ (colS P 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 3 (rowS P 1)
    M.toBlocks₂₂ (colS P 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 (-1) (rowS P 1)
    P.toBlocks₂₂ (colS M 0) / 8 - path1 R 1 (rowS C 1) (colS P 0) * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) / 4 - path1 R 1 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS C 0) / 4 - path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS C 0) / 4 - path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 3 (rowS M 0)
    M.toBlocks₂₂ (colS P 0) / 4 - path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 (-1) (rowS M 0)
    P.toBlocks₂₂ (colS M 0) / 4 - path1 R 1 (rowS C 1) (colS P 0) * path2 R (-3) (-1) (rowS P 0)
    M.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS M 1) / 8 + path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS C 1) / 8 - path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS P 0) / 4 - path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS C 0) / 4 - path1 R (-1) (rowS M 0) (colS M 0) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS P 0) / 8 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 1) / 4 + path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 1) / 4 + path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 1) / 4 - path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS P 1) / 4 + path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS M 0) / 8 + path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS M 1) / 8 + path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS C 1) / 8 + path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS M 1) / 12 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1
    (rowS C 1) C.toBlocks₂₂ (colS C 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 3
    (rowS C 1) M.toBlocks₂₂ (colS P 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1)
    (rowS C 1) P.toBlocks₂₂ (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS C 1) / 4 + C ip ip * C iq ip * M iq iq * pathW (rowS C 1) [R 1, R 1, R 1]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 1) / 4 + C ip ip ^ (2 : ℕ) * C iq iq * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 4 +
    C ip ip ^ (2 : ℕ) * C iq iq * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 +
    C ip ip ^ (2 : ℕ) * C iq iq * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    C ip ip * C iq iq * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip *
    C iq iq * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * C iq iq *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C iq iq * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * C iq iq * pathW (rowS C 1)
    [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * C iq iq * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * C iq iq * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * C iq iq * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C iq iq * pathW (rowS M 1) [R 3,
    R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * C iq iq * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * C iq iq * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C iq iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C iq iq * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * C iq iq * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS C 0) / 4 - C ip ip * P ip ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS M 0) / 4 - C ip ip * P ip ip * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS M 1) / 8 -
    C ip ip * P iq ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 - C ip ip *
    P iq ip * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 8 - C ip ip * P iq ip *
    pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 - C ip ip * P iq ip * pathW
    (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 - C ip ip ^ (2 : ℕ) * M ip ip * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip ip * M ip ip * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - C ip ip * path1 R 1 (rowS C 1) (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 + C ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * M iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + C iq ip * C iq iq * M iq iq * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS P 1) / 4 + C iq ip * P ip iq * M iq iq * pathW (rowS C 1) [R 1, R 1, R 1]
    (colS C 0) / 4 + C iq ip * M ip ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 + C iq ip * M ip ip * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 4 + C iq ip * M ip ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 4 + C iq ip * M ip ip * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS P 1) / 4 + C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 - P iq ip * M ip iq * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + M ip iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 + M ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS P 0) / 8 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 + M iq ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + M iq ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + M iq ip * path1 R 1 (rowS C 1) (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C ip iq * C iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS C 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1]
    (colS P 0) / 4 - C ip ip * C iq ip * M ip ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 4 +
    C ip ip * C iq iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 4 + C ip ip *
    C iq iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip *
    P iq ip * M ip iq * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 4 + C ip ip * P iq iq *
    M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 1) / 4 - C ip iq * C iq iq * M iq ip * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS P 0) / 4 - C ip iq * P ip ip * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS C 0) / 4 + C ip iq * P iq iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1]
    (colS C 0) / 4 - C iq ip * C iq iq * M ip ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 4 -
    C iq ip * P ip iq * M ip ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 4 + C iq ip *
    P ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 1) / 4 + C iq iq * P ip iq *
    M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 4 + C iq iq * P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 + C iq iq * P ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C iq iq * P iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1] (colS C 1) / 4 + P ip ip * P ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1]
    (colS M 0) / 4 + P ip iq * P iq ip * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS M 1) / 8 -
    P ip iq * M ip ip * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1] (colS P 0) / 4) + ci ν * (pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 +
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 +
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS C 1)
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    C ip ip ^ (3 : ℕ) * pathW (rowS C 1) [R 1, R 1, R 1, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) *
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS C 1) [R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    C ip ip * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW (rowS C 1)
    [R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - M iq ip * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 -
    M iq ip * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 - M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW
    (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip *
    pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip *
    pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW
    (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 1 (rowS C 1) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂
    (colS P 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 1 (rowS C 1) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂
    (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1, R 1]
    (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1)
    [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS C 0) + C ip ip * pathSq R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 + C ip ip * pathSq R 1 (rowS C 1) (colS C 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 2 + C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 + C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 + C ip ip * pathSq R 1 (rowS C 1) (colS P 1) *
    pathSq R 1 (rowS M 1) (colS C 0) / 2 - C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1)
    [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 1)
    [R 1, R 1, R 1, R 1] (colS P 1) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1)
    [R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 + M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 + M iq ip * pathSq R 1 (rowS C 1) (colS P 1) *
    pathSq R 1 (rowS M 1) (colS P 1) / 2 + M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 - C ip ip * C iq iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, R 1] (colS P 1) / 2 - C ip ip * P ip iq * M iq ip * pathW (rowS C 1) [R 1,
    R 1, R 1, R 1] (colS C 0) - C iq iq * P ip iq * M iq ip * pathW (rowS C 1) [R 1, R 1, R 1, R 1]
    (colS C 0) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1q1` is the critical row `q` of c₅(1) for its term**: `c5p1q1 ν R C P M` is
`solveR ν R 1 t iq` for the term `t = C *ᵥ resC4p1 ν R C P M` of `ModalSixthOrder.resC5p1`. -/
@[tmio T, powerlib_foundation] theorem c5p1q1_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1q1 ν R C P M = solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) iq := by
  rw [c5p1q1, resC4p1, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the stable rows for the term `C *ᵥ resC4p1 ν R C P M`, dotted with a row vector `u`,
expanded** (1110 monomials): `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t` of
`ModalSixthOrder.resC5p1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS C 0` (`C_{p·}`) in `resA6x1b` and at `u = rowS M 1` (`(A₋)_{q·}`) in
`resB6x6b`. -/
def c5p1s1 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (3 : ℕ) * C iq ip * path1 R 1 u (colS C 1) / 16 + C iq ip *
    C iq iq ^ (3 : ℕ) * path1 R 1 u (colS C 1) / 16 + 3 * C ip ip * C ip iq * C iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 16 - 3 * C ip ip * C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 16 + 3 * C ip ip ^ (2 : ℕ) * C iq ip * C iq iq *
    path1 R 1 u (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 16 - C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R 1 u (colS C 1) / 16 + 7 * C ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 128 - C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R 1 u (colS C 1) / 16 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * C iq iq *
    path1 R 1 u (colS C 1) / 16 + C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    path1 R 1 u (colS C 1) / 32 - C iq ip ^ (2 : ℕ) * P ip iq * M ip ip *
    path1 R 1 u (colS C 1) / 8 + 3 * C iq ip ^ (2 : ℕ) * P ip iq * M iq iq *
    path1 R 1 u (colS C 1) / 32 + C iq ip ^ (2 : ℕ) * P iq iq * M ip iq *
    path1 R 1 u (colS C 1) / 32 + C iq iq ^ (2 : ℕ) * P ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 16 - C iq iq ^ (2 : ℕ) * P iq ip * M ip ip *
    path1 R 1 u (colS C 1) / 16 + 7 * C iq iq ^ (2 : ℕ) * P iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 128 - C iq iq ^ (2 : ℕ) * P iq iq * M iq ip *
    path1 R 1 u (colS C 1) / 16 + P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 4 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 32 + P ip ip * P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 96 + P ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 64 - P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 4 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 32 - P iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) / 96 + P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    path1 R 1 u (colS C 1) / 16 - 7 * P iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    path1 R 1 u (colS C 1) / 128 - P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 16 + 3 * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 64 - 3 * C ip ip * C ip iq * P iq ip * M iq ip *
    path1 R 1 u (colS C 1) / 64 - 3 * C ip ip * C iq ip * P ip ip * M iq iq *
    path1 R 1 u (colS C 1) / 64 - C ip ip * C iq ip * P ip iq * M iq ip *
    path1 R 1 u (colS C 1) / 4 + 13 * C ip ip * C iq ip * P iq ip * M ip iq *
    path1 R 1 u (colS C 1) / 64 - C ip ip * C iq ip * P iq iq * M ip ip *
    path1 R 1 u (colS C 1) / 16 + 3 * C ip ip * C iq ip * P iq iq * M iq iq *
    path1 R 1 u (colS C 1) / 64 - C ip ip * C iq iq * P ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 8 + C ip ip * C iq iq * P iq ip * M ip ip *
    path1 R 1 u (colS C 1) / 8 - 7 * C ip ip * C iq iq * P iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 64 + C ip ip * C iq iq * P iq iq * M iq ip *
    path1 R 1 u (colS C 1) / 8 - 5 * C ip iq * C iq ip * P ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 32 + C ip iq * C iq ip * P iq ip * M ip ip *
    path1 R 1 u (colS C 1) / 32 - C ip iq * C iq ip * P iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 16 + 7 * C ip iq * C iq ip * P iq iq * M iq ip *
    path1 R 1 u (colS C 1) / 32 + 3 * C ip iq * C iq iq * P iq ip * M iq ip *
    path1 R 1 u (colS C 1) / 64 + 3 * C iq ip * C iq iq * P ip ip * M iq iq *
    path1 R 1 u (colS C 1) / 64 + C iq ip * C iq iq * P ip iq * M iq ip *
    path1 R 1 u (colS C 1) / 4 - 13 * C iq ip * C iq iq * P iq ip * M ip iq *
    path1 R 1 u (colS C 1) / 64 + C iq ip * C iq iq * P iq iq * M ip ip *
    path1 R 1 u (colS C 1) / 16 - 3 * C iq ip * C iq iq * P iq iq * M iq iq *
    path1 R 1 u (colS C 1) / 64 - 17 * P ip ip * P iq ip * M ip iq * M iq ip *
    path1 R 1 u (colS C 1) / 192 - P ip ip * P iq iq * M iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 32 - 11 * P ip iq * P iq ip * M ip ip * M iq ip *
    path1 R 1 u (colS C 1) / 64 + 5 * P ip iq * P iq ip * M iq ip * M iq iq *
    path1 R 1 u (colS C 1) / 32 + P iq ip * P iq iq * M ip ip * M iq iq *
    path1 R 1 u (colS C 1) / 32 + 17 * P iq ip * P iq iq * M ip iq * M iq ip *
    path1 R 1 u (colS C 1) / 192) + ci ν ^ (3 : ℕ) * (C ip ip ^ (2 : ℕ) * C iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * P iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 64 + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + C iq ip * C iq iq ^ (2 : ℕ) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + C iq ip ^ (2 : ℕ) * P ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 - C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 1) * path1 R 1 u (colS C 1) / 8 - C iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 1) / 8 - C iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 u (colS C 1) / 8 + C iq iq ^ (2 : ℕ) * P iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 64 + C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 + P ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS M 0) / 16 - P iq ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 64 - P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS C 1) / 16 - 3 * P iq iq ^ (2 : ℕ) *
    M iq ip * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 + P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS P 0) * path1 R 1 u (colS C 1) / 16 - M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS C 1) / 4 + M iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 - C ip ip * C ip iq * P iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 32 + C ip ip * C ip iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - C ip ip * C iq ip * P ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 - C ip ip * C iq ip * P ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - 3 * C ip ip * C iq ip * P iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 + C ip ip * C iq ip * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 + C ip ip * C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 4 + C ip ip * C iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 4 - C ip ip * C iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 4 - C ip ip * C iq iq * P iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 - C ip ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 - C ip ip * C iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 4 - C ip ip * P ip ip * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 - C ip ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 - C ip ip * P ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 + C ip ip * P iq ip * M ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 - 3 * C ip ip * P iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 32 + C ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 - 3 * C ip ip * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 u (colS C 1) / 32 + C ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 - 3 * C ip ip * P iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 32 + C ip ip * P iq iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + C ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C ip ip * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS C 1) / 8 + C ip ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 - C ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) / 8 + C ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 - C ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 - 3 * C ip ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 - 3 * C ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 32 - C ip iq * C iq ip * P ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 16 + C ip iq * C iq ip * P iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 16 - C ip iq * C iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 - C ip iq * C iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 - C ip iq * C iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 4 + C ip iq * C iq iq * P iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 32 - C ip iq * C iq iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 + C ip iq * P iq ip * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 16 + C ip iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 16 + C ip iq * P iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 + C ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 16 + C iq ip * C iq iq * P ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 + C iq ip * C iq iq * P ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 + 3 * C iq ip * C iq iq * P iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 - C iq ip * C iq iq * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 - C iq ip * C iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 4 + C iq ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 4 - C iq ip * C iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 4 + C iq ip * C iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 4 + C iq ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 4 + C iq ip * P ip ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 16 - C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 u (colS C 1) / 16 + C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 - C iq ip * P ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS C 0) / 8 + C iq ip * P ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip * P ip iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq ip * P ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P ip iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 - 3 * C iq ip * P iq ip * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 16 - C iq ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * path1 R 1 u (colS C 1) / 16 - C iq ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS C 1) / 8 - C iq ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS C 1) / 8 - C iq ip * P iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq iq * M ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 - C iq ip * P iq iq * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P iq iq *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 u (colS C 1) / 16 - C iq ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 u (colS C 1) / 8 + C iq ip * P iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * P iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) * path1 R 1 u (colS C 1) / 8 - C iq ip * M ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) / 8 + C iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 - C iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 - C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS C 1) / 8 - C iq ip * M ip iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 - C iq ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 16 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 u (colS C 1) / 8 + C iq ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 1) / 8 + C iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 1 u (colS C 1) / 8 + C iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * path1 R 1 u (colS C 1) / 8 + C iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) / 16 - C iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 + C iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 1) / 16 + C iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 16 + C iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 16 - C iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 + C iq iq * P ip ip * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + C iq iq * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + C iq iq * P ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 - C iq iq * P iq ip * M ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + 3 * C iq iq * P iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 32 - C iq iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 + 3 * C iq iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 u (colS C 1) / 32 - C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 + 3 * C iq iq * P iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 32 - C iq iq * P iq iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 - C iq iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 - C iq iq * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 - C iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS C 1) / 8 - C iq iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + C iq iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) / 8 - C iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 + C iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 - C iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 + 3 * C iq iq * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 + 3 * C iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 32 + P ip ip * P ip iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 - P ip ip * P iq ip * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 48 + P ip ip * P iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 48 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 + P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R 1 u (colS C 1) / 16 + P ip ip * P iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS M 1) / 24 + P ip ip * P iq iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - P ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 - P ip ip * M ip iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 32 - P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS C 0) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 - P ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 4 + P ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 5 (rowS M 0) (colS P 0) / 8 + P ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 - P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 8 + P ip ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS C 0) / 16 + P ip ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 5 (rowS M 1) (colS P 0) / 16 + P ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 16 - 3 * P ip iq * P iq ip *
    M ip ip * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 32 + P ip iq * P iq ip * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 32 + P ip iq * P iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 16 + P ip iq * P iq ip * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS M 0) / 32 + P ip iq * P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 1 u (colS C 1) / 8 - P ip iq * P iq iq * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 - P ip iq * M ip ip * M iq ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + P ip iq * M iq ip * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 + P ip iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 4 - P iq ip * P iq iq * M ip ip *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + P iq ip * P iq iq * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 48 + P iq ip * P iq iq * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 24 + P iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R 1 u (colS C 1) / 16 - P iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 u (colS C 1) / 16 + P iq ip * P iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS M 1) / 48 + P iq ip * M ip ip * M ip iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 - P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 + P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 u (colS C 1) / 8 - P iq ip * M ip ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + P iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 - P iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 8 - P iq ip * M ip iq * M iq iq *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 16 - 3 * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 16 - 3 * P iq ip * M ip iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 - 3 * P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 16 + P iq ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS C 1) / 16 + P iq ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 5 (rowS M 0) (colS P 1) / 16 + P iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS C 1) / 16 - 3 * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 32 + P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 16 + P iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS C 1) / 32 - 3 * P iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 + P iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 16 + P iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 - 3 * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 32 + P iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 32 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 16 + P iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 + P iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) * path1 R 1 u (colS C 1) / 8 + P iq iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 8 + P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 8 + P iq iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 + P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) / 8 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 4 + P iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 8 - P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 16 - P iq iq * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 - P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) / 16 - M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 0) * path1 R 1 u (colS C 1) / 8 + M ip ip * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS P 0) (colS P 0) / 16 + M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) * path1 R 1 u (colS C 1) / 8 - M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS C 1) / 16 + M ip iq * M iq ip *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS P 1) (colS P 0) / 24 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) * path1 R 1 u (colS C 1) / 32 + M iq ip * M iq iq *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS P 0) (colS P 0) / 32 - 3 * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS C 1) / 32) + ci ν ^ (2 : ℕ) *
    (P ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 0) / 8 +
    M ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 0) / 8 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - C ip ip *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    C ip ip ^ (2 : ℕ) * P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 - C ip ip *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 16 - C ip ip *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 16 - C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - C ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 +
    C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) * pathSq R 1 (rowS C 1) (colS C 0) / 4 +
    C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) / 4 +
    C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 - C ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 - C ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - C ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - C ip iq *
    C iq ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C ip iq * P iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 8 + C ip iq * P iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 8 - C ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + C ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 + C iq ip *
    C iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip *
    C iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip *
    C iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip *
    P ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 + C iq ip *
    P ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 + C iq ip *
    P ip iq * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 + C iq ip *
    P ip iq * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 4 + C iq ip *
    P iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 + C iq ip *
    P iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 +
    C iq ip ^ (2 : ℕ) * M ip iq * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq ip *
    M ip iq * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 - C iq ip *
    M ip iq * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 3 (rowS C 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 - C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 + C iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 (rowS P 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 16 + C iq iq *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 16 + C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 + C iq iq *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + C iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + P ip ip *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 1) / 12 + P ip ip *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + P ip ip *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + P ip ip *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 3 (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + P ip ip *
    path1 R 3 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - P ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 5 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + P ip ip *
    path1 R 5 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + P ip ip *
    path1 R 1 (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + P ip iq *
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 0) / 16 + P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    P iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 1) / 24 - P iq ip *
    M ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 - P iq ip * M ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq ip * M ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq ip ^ (2 : ℕ) * M ip iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 - P iq ip * M iq iq ^ (2 : ℕ) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 8 + P iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 8 + P iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 8 + P iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 8 - P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 3 (rowS C 0) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R 3 (rowS C 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 8 - P iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 5 (rowS M 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 - P iq ip *
    path1 R 1 u (colS C 1) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R 5 (rowS M 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 -
    P iq iq ^ (2 : ℕ) * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 - P iq iq *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq iq *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 - P iq iq *
    path1 R 1 u (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + P iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 + M ip ip *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 4 - M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 - M ip ip *
    path1 R 1 (rowS P 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + M ip ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 8 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 (rowS P 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 8 - M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - M ip iq *
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 0) / 16 - M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 + M ip iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 12 - M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M iq ip *
    M iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 4 + M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 -
    M iq ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) * pathSq R 1 (rowS P 0) (colS P 1) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 4 + M iq ip *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS C 1) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 4 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 4 + M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 4 - M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 4 + M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + M iq iq *
    path1 R 1 u (colS C 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 8 + M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 24 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 -
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 4 + path1 R 1 u (colS C 1) * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS C 1) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS C 1) (colS C 1) *
    path1 R 1 u (colS C 1) / 4 - path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 1) / 4 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 8 + path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS C 1) / 8 - path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS C 1) / 4 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R 1 u (colS C 1) / 4 - path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS C 1) / 4 + path1 R 1 u (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 8 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS C 1) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS C 1) / 4 - path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 - path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 4 -
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 0) *
    path1 R 1 u (colS C 1) / 8 - path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS C 1) / 4 + path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 4 + path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 8 + path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 8 + path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 12 +
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 + path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 1) / 4 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 1) * path1 R 1 u (colS C 1) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 u (colS C 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS C 1) / 4 + C ip ip * C ip iq * C iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C ip iq * P iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 8 - C ip ip * C iq ip * C iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip * C iq ip * P ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 - C ip ip * C iq ip * P ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - C ip ip * C iq ip * P iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 + C ip ip * C iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip ip * C iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 0) (colS P 0) / 4 - C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C ip ip * C iq iq * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 - C ip ip * C iq iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * C iq iq * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C iq iq * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * P ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip * P ip ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS M 0) / 4 - C ip ip * P ip ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 + C ip ip * P iq ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C ip ip * P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 16 - C ip ip * P iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 8 + C ip ip * P iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * P iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS M 1) / 8 + C ip ip * P iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * P iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 + C ip ip * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C ip ip * P iq iq * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * P iq iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * M ip ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip ip * M ip ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C ip ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 + C ip ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C ip ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 + C ip ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C ip ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - C ip ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 - C ip iq * C iq ip * C iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip iq * C iq ip * P ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - C ip iq * C iq ip * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 + C ip iq * C iq ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C ip iq * C iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 - C ip iq * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip iq * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * C iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * C iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip iq * P iq ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 + C ip iq * P iq ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip iq * P iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 + C ip iq * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C iq ip * C iq iq * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C iq ip * P ip ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C iq ip * P ip iq * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C iq ip * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C iq ip * P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 8 + C iq ip * P iq iq * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C iq ip * P iq iq * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - C iq ip * P iq iq * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 + C iq ip * M ip ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + C iq ip * M ip ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + C iq ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 0) (colS P 1) / 4 + C iq ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 - C iq ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - C iq ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq iq * P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 16 + P ip ip * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - P ip ip * P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 8 - P ip ip * M ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 - P ip ip * M iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P ip iq * P iq ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 1) / 16 - P ip iq * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 + P ip iq * M ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 - P ip iq * M iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P iq ip * M ip ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 8 + P iq ip * M ip ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * M ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 16 - P iq ip * M ip iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * M ip iq * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * M ip iq * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + P iq ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + P iq ip * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq iq * M ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq iq * M ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + P iq iq * M iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS C 1) (colS C 1) / 4 + P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 + P iq iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 4 + M ip iq * M iq ip * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 - M iq ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 + M iq ip * M iq iq * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 4) + ci ν * (C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 +
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 1) / 2 + C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 +
    P ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS C 0) / 2 + P ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 2 + P ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 + P ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 +
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 1) / 4 + P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 + P iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 + P iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 4 + P iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 +
    P iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS M 1) / 4 - M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 -
    M ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 +
    path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 1) / 4 + path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS P 0) / 4 + path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS C 1)
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R 1 u (colS C 1) *
    pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS M 1)
    [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS C 1) * pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS C 1) *
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
    path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS C 1) * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + path1 R 1 u (colS C 1) *
    pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS P 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + path1 R 1 (rowS P 0) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + path1 R 3 (rowS P 0) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 0) / 4 +
    path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 1) / 4 + path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 + path1 R 3 (rowS P 1) (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS M 1) / 6 +
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 +
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 -
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS C 1) * path2 R 1 3
    (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS M 1) * path2 R 3 3
    (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 1 u C.toBlocks₂₂ (colS M 1) * path2 R 3 1
    (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 - path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - path2 R 1 1 u C.toBlocks₂₂ (colS P 0) * path2 R 1 3
    (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 - path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS M 0) * path2 R 5 3
    (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS C 1) * path2 R 3 3
    (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS C 1) * path2 R 3 1
    (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 + path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 + path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS M 0) * path2 R 1 3
    (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 2 + path2 R 1 1 u C.toBlocks₂₂ (colS M 1) * path2 R 5 3
    (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 4 + path2 R 1 1 u C.toBlocks₂₂ (colS M 1) * path2 R 1 3
    (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 4 - path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂
    (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * C iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip ^ (2 : ℕ) *
    P ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 - C ip ip * P ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * P iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * M ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 +
    C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 0) / 2 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) *
    pathW (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) *
    pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS C 1) *
    pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * path1 R 1 u (colS C 1) *
    pathW (rowS C 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip *
    path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    C ip ip * path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW (rowS C 1)
    [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * path1 R 1 u (colS C 1) *
    pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip *
    path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 -
    C ip ip * path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS C 1) *
    pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip *
    path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip *
    pathSq R 3 (rowS C 0) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 2 + C ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - C ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 - C ip ip *
    pathSq R 3 (rowS C 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 4 + C ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - C ip ip *
    pathSq R 3 (rowS M 1) (colS P 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 - C ip ip *
    pathSq R 1 (rowS P 0) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 2 - C ip ip *
    pathSq R 1 (rowS P 1) (colS C 0) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 4 - C ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 - C ip iq *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip iq *
    C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    C ip iq * C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip iq * C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 -
    C ip iq * C iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 +
    C ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 0) / 2 + C ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 0) / 2 + C ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 +
    C iq ip * M ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 +
    C iq ip * M ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 + C iq ip * M ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 2 + C iq ip * M ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 - C iq ip * M iq iq * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - C iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 -
    C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 -
    C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 +
    P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M ip iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * M ip iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 -
    P iq ip * path1 R 1 (rowS C 0) (colS M 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    P iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS M 1) / 4 - P iq iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 2 - P iq iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 2 - P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 - P iq iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 -
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 +
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 0) / 2 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 +
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 + M ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 -
    M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 4 + M iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip * M iq iq * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 2 + M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 -
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 2 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW (rowS C 1)
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip *
    path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 -
    M iq ip * path1 R 1 u (colS C 1) * pathW (rowS C 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW (rowS M 1)
    [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip *
    path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    M iq ip * path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip *
    path1 R 1 u (colS C 1) * pathW (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 + M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 + M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS P 0) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 0) / 2 + M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) * path2 R 1 1 u C.toBlocks₂₂ (colS P 0) / 2 - M iq ip *
    pathSq R 1 (rowS P 1) (colS P 1) * path2 R 1 1 u C.toBlocks₂₂ (colS M 1) / 4 - M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R 1 1 u C.toBlocks₂₂ (colS C 1) / 2 - M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS C 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS C 1) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 u (colS C 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 - path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS C 1) (colS C 0) / 2 -
    path1 R 1 u (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 2 - path1 R 1 u (colS C 1) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS C 1) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 2 + C ip ip * C ip iq * C iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) - C ip ip * C ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 - C ip ip * C iq ip * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * C iq ip * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * P iq ip * M ip iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C ip ip * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 + C ip ip * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip iq * C iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 - C ip iq * P ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C ip iq * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 - C iq ip * C iq iq * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C iq ip * C iq iq * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 - C iq ip * P ip iq * M ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C iq ip * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 + C iq ip * P ip iq * M iq iq * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + C iq iq * P iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 1) / 2 + C iq iq * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + P ip ip * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS M 0) / 2 + P ip iq * P iq ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS M 1) / 4 - P ip iq * M ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 0) / 2 + P ip iq * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS C 1) [R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * path1 R 1 u (colS C 1) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2) + (pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip ^ (3 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) + C ip ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) + C ip ip ^ (2 : ℕ) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) + C ip ip ^ (2 : ℕ) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    C ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) -
    C ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    C ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) -
    C ip ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) - M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R 1 3
    (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R
    1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) - path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R 1 1 (rowS M 1) C.toBlocks₂₂
    (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R 1 3 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R 1 (-1)
    (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - path2 R
    (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) - path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) + C ip ip * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + 2 * C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + 2 * C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) +
    C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) + C ip ip * pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) + C ip ip * pathSq R 1 (rowS M 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) + C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) - C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) + C iq iq * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) +
    C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, R 1]
    (colS P 1) + P ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS C 0) + P ip iq * M iq ip * pathW u [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3, R 3]
    (colS P 0) + P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW
    u [R 1, C.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) + P ip iq * M iq ip * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) + P ip iq * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) + P ip iq * M iq ip *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS C 0) + M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) +
    M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u
    [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW u [R 1, C.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) + M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) +
    M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) +
    M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) + M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip * C iq iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS P 1) - 2 * C ip ip * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS C 0) - C iq iq * P ip iq * M iq ip * pathW u [R 1,
    C.toBlocks₂₂, R 1, R 1, R 1, R 1] (colS C 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1s1 u` is the stable part of c₅(1) for its term, dotted with `u`**: `c5p1s1 u ν R C P M`
is `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t = C *ᵥ resC4p1 ν R C P M` of `ModalSixthOrder.resC5p1`.
-/
@[tmio T, powerlib_foundation] theorem c5p1s1_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1s1 u ν R C P M = u ⬝ᵥ fun y => solveR ν R 1 (C *ᵥ resC4p1 ν R C P M) (Sum.inr y) := by
  rw [c5p1s1, resC4p1, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the critical row `q` for the term `P *ᵥ resC4m1 ν R C P M`, expanded** (921
monomials): `solveR ν R 1 t iq` for the term `t` of `ModalSixthOrder.resC5p1`, distributed into
monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`; read
as `C_pq · c5p1q2` in `resA6x1c` and `(A₋)_qq · c5p1q2` in `resB6x6c`. -/
def c5p1q2 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C ip iq * P iq ip ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) / 64 + 3 * C ip ip *
    P iq ip ^ (2 : ℕ) * M ip iq * M iq iq / 128 + C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    M iq iq / 64 + C iq ip * P ip iq * P iq ip * M iq iq ^ (2 : ℕ) / 16 + C iq ip *
    P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) / 32 - 3 * C iq iq * P iq ip ^ (2 : ℕ) * M ip iq *
    M iq iq / 128 + C ip ip * C ip iq * C iq ip * P iq ip * M iq iq / 16 - C ip ip ^ (2 : ℕ) *
    C ip iq * P iq ip * M iq ip / 32 - C ip ip ^ (2 : ℕ) * C iq ip * P iq ip * M ip iq / 32 - 3 *
    C ip ip * P iq ip ^ (2 : ℕ) * M ip ip * M ip iq / 128 - C ip iq * C iq ip * C iq iq * P iq ip *
    M iq iq / 16 + C ip iq * C iq ip ^ (2 : ℕ) * P iq ip * M ip iq / 32 + C ip iq ^ (2 : ℕ) *
    C iq ip * P iq ip * M iq ip / 32 - C ip iq * C iq iq ^ (2 : ℕ) * P iq ip * M iq ip / 32 - 9 *
    C ip iq * P ip ip * P iq ip * M iq ip * M iq iq / 128 - C ip iq * P ip iq * P iq ip *
    M iq ip ^ (2 : ℕ) / 8 + C ip iq * P iq ip * P iq iq * M iq ip * M iq iq / 16 + 3 * C ip iq *
    P iq ip ^ (2 : ℕ) * M ip iq * M iq ip / 128 - C iq ip * C iq iq ^ (2 : ℕ) * P iq ip *
    M ip iq / 32 + C iq ip * P ip ip * P iq ip * M ip iq * M iq iq / 128 - 3 * C iq ip * P ip iq *
    P iq ip * M ip ip * M iq iq / 32 + C iq ip * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) / 64 -
    C iq ip * P iq ip * P iq iq * M ip iq * M iq iq / 64 + 3 * C iq iq * P iq ip ^ (2 : ℕ) *
    M ip ip * M ip iq / 128 + C ip ip * C ip iq * C iq iq * P iq ip * M iq ip / 16 + C ip ip *
    C iq ip * C iq iq * P iq ip * M ip iq / 16 + C ip ip * P ip ip * P iq ip * M ip iq *
    M iq ip / 256 + C ip iq * P ip ip * P iq ip * M ip ip * M iq ip / 128 - C ip iq * P iq ip *
    P iq iq * M ip ip * M iq ip / 32 - 3 * C iq ip * P ip ip * P iq ip * M ip ip * M ip iq / 128 -
    17 * C iq ip * P ip iq * P iq ip * M ip iq * M iq ip / 128 - C iq ip * P iq ip * P iq iq *
    M ip ip * M ip iq / 64 - C iq iq * P ip ip * P iq ip * M ip iq * M iq ip / 256) +
    ci ν ^ (4 : ℕ) * (-C iq ip * M iq iq ^ (2 : ℕ) * path1 R (-1) (rowS P 1) (colS P 1) / 16 -
    P iq ip ^ (2 : ℕ) * M iq iq * path1 R (-1) (rowS C 0) (colS M 1) / 32 - P iq ip ^ (2 : ℕ) *
    M iq iq * path1 R 1 (rowS M 0) (colS C 1) / 32 + C ip ip ^ (2 : ℕ) * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C ip ip * P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 64 - 3 * C ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 64 - C ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip iq * C iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip iq * P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) / 32 + C ip iq * P iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip iq * P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + 3 * C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 + C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C iq ip * P ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - C iq ip * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C iq ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C iq ip * P iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - C iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS P 1) / 32 + C iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 - C iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 - C iq iq * P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + 3 * C iq iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 64 + C iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS C 0) / 32 + P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 - P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 + P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 - P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 32 + P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 8 + P iq ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 + C ip ip * C ip iq * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip ip * C iq ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C ip ip * C iq ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C ip ip * C iq ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip * C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip ip * P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C ip ip * P ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 + C ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 128 - C ip iq * C iq ip * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip iq * C iq ip * P iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * C iq iq * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq * C iq iq * P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip iq * C iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip iq * P ip ip * P iq ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - C ip iq * P ip ip * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip iq * P iq ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - C ip iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 - C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 + C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 - C iq ip * C iq iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C iq ip * C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C iq ip * C iq iq * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C iq ip * P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C iq ip * P ip ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - C iq ip * P ip iq * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - C iq ip * P ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C iq ip * P ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + C iq ip * P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip * P iq ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - C iq ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C iq ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 - C iq ip * P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C iq ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P iq ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - 5 * C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 + C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + 3 * C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS P 0) / 64 + 7 * C iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) / 64 + C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C iq iq * P ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C iq iq * P iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C iq iq * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C iq iq * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C iq iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C iq iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C iq iq * P iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 1) / 16 - C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 128 - P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 + P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - P ip ip * P iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 + P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - P ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 - P ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 - P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + 3 * P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 + 3 * P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + 3 * P ip ip * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - P ip ip * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + 3 * P ip ip * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 - P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 64 - P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - P ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 - P ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 8 + P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 - P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 8 - P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + 3 * P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 32 - P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - P iq ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 - P iq ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - P iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + 3 * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 - P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 + 3 * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64) + ci ν ^ (3 : ℕ) * (C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) ^ (2 : ℕ) / 8 + C iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 - P iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 16 - P iq ip ^ (2 : ℕ) * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS M 1) / 16 - P iq ip ^ (2 : ℕ) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂
    (colS M 1) / 16 - P iq ip ^ (2 : ℕ) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 16 +
    P iq ip * M iq iq * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    M iq iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 16 + M ip ip ^ (2 : ℕ) * path2 R
    (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS P 0) / 16 + M ip ip ^ (2 : ℕ) * path2 R (-1) (-3)
    (rowS P 1) P.toBlocks₂₂ (colS C 0) / 16 - M iq ip * M iq iq * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS P 1) / 8 - M iq ip * M iq iq * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂
    (colS C 1) / 8 + M iq iq * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - M iq iq * path1 R (-1) (rowS P 1) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + M iq iq * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 + C ip ip * C iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq ip * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * C iq ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS C 1) / 8 + C ip ip * P iq ip ^ (2 : ℕ) * pathSq R 1 (rowS M 0) (colS M 1) / 16 - C ip ip *
    P iq ip * M iq iq * pathSq R (-1) (rowS P 1) (colS M 1) / 16 - C ip ip * P iq ip * path2 R (-1)
    1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 32 - C ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 + C ip ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 - C ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C ip iq * C iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip iq * P iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 - C ip iq * P iq ip * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 - C ip iq * P iq ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 - C ip iq * P iq ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 -
    C ip iq * P iq ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip iq * P iq ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P iq ip * path2 R (-1) 1
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P iq ip * path2 R (-3) (-1) (rowS P 1)
    M.toBlocks₂₂ (colS M 0) / 8 - C ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 - C ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 - C ip iq * M iq ip * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M iq ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS P 0) / 8 - C ip iq * M iq ip * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) / 8 -
    C ip iq * path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 0) / 16 - C iq ip *
    C iq iq * M iq iq * pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C iq ip * C iq iq * path2 R (-1)
    (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * C iq iq * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P ip ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS M 1) / 16 + C iq ip * P ip iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 +
    C iq ip * P iq ip * M iq iq * pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C iq ip * P iq ip *
    M iq iq * pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * P iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C iq ip * P iq ip * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS C 1) / 8 - C iq ip * P iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 -
    C iq ip * P iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 - C iq ip * P iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 + C iq ip * P iq iq * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS M 1) / 16 - C iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C iq ip * M ip iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 - C iq ip * M ip iq * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 8 - C iq ip * M ip iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS P 0) / 8 - C iq ip * M ip iq * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 -
    C iq ip * path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 (rowS C 0) (colS C 0) / 8 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 0) / 8 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 (rowS C 1) (colS C 1) / 8 - C iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 1) / 16 - C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 0) / 16 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 - C iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R (-1) (rowS P 1) (colS P 1) / 8 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 1) / 8 + C iq iq *
    P iq ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 32 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) / 8 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS P 1) / 8 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 1) / 8 - P ip ip *
    P iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 + P ip ip * P iq ip * path2 R
    (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 - P ip ip * P iq ip * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS M 0) / 8 - P ip ip * P iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂
    (colS C 0) / 8 + P ip ip * P iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 +
    P ip ip * P iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 - P ip ip * M iq ip *
    M iq iq * pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P ip ip * M iq ip * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 + P ip ip * M iq ip * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 1) / 8 + P ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS M 0) / 8 - P ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS M 0) / 8 + P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + P ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip iq * P iq ip * path2 R (-3) (-1) (rowS C 1)
    M.toBlocks₂₂ (colS M 0) / 8 + P ip iq * P iq ip * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂
    (colS M 0) / 8 + P ip iq * P iq ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 -
    P ip iq * M iq ip * M iq iq * pathSq R (-1) (rowS P 1) (colS C 0) / 8 + P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 1) (colS C 0) / 8 - P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 1) (colS C 1) / 16 + P iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 - P iq ip * M ip ip * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 - P iq ip * M ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 - P iq ip * M ip ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    P iq ip * M ip ip * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    M ip ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 + P iq ip * M ip ip * path2 R
    (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS P 0) / 8 + P iq ip * M ip ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 8 - P iq ip * M ip ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 -
    P iq ip * M ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 - P iq ip * M ip ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - P iq ip * M ip ip * path2 R (-1) 1
    (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + P iq ip * M ip ip * path2 R (-3) (-3) (rowS P 0)
    C.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂
    (colS C 0) / 8 - P iq ip * M ip ip * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * M ip ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 8 + P iq ip ^ (2 : ℕ) *
    M ip iq * pathSq R (-1) (rowS C 0) (colS M 0) / 16 + P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - P iq ip * M ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 0) / 8 - P iq ip * M ip iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 -
    P iq ip * M ip iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 - P iq ip * M ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - P iq ip * M ip iq * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 0) / 8 - P iq ip * M ip iq * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂
    (colS M 0) / 8 - P iq ip * M ip iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 -
    P iq ip * M iq ip * M iq iq * pathSq R (-1) (rowS C 0) (colS P 1) / 8 - P iq ip * M iq ip *
    M iq iq * pathSq R (-3) (rowS P 0) (colS C 1) / 8 - P iq ip * M iq ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 - P iq ip * M iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS P 1) / 8 - P iq ip * M iq ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂
    (colS M 1) / 8 - P iq ip * M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 -
    P iq ip * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 - P iq ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 - P iq ip * M iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS C 0) (colS M 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 16 + P iq ip * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - P iq ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 1) / 8 + P iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS M 1) / 16 - P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 - P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + P iq ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 1) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 - P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 - P iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS M 1) / 16 - P iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) / 16 - P iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P iq ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 + P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - P iq iq * M iq ip * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS M 1) / 8 - P iq iq * M iq ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS C 1) / 8 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - P iq iq * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + M ip ip * M iq ip * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS P 1) / 8 + M ip ip * M iq ip * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂
    (colS C 1) / 8 - M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 0) / 16 + M ip ip * path1 R (-1) (rowS P 1) (colS P 0) *
    path1 R (-3) (rowS C 0) (colS M 0) / 16 - M ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS P 1) (colS P 1) *
    path1 R (-3) (rowS C 1) (colS M 0) / 8 + M ip ip * path1 R (-1) (rowS P 1) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS M 0) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS P 0) / 16 + M ip ip * path1 R (-1) (rowS M 1) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 - M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 - M ip iq * M iq ip * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS P 0) / 32 - M ip iq * M iq ip * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂
    (colS C 0) / 32 - M ip iq * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 - M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 0) / 32 - M ip iq * path1 R (-1) (rowS P 1) (colS P 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 32 - M ip iq * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - M ip iq * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + M iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 - M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS C 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS P 0) *
    path1 R (-3) (rowS C 0) (colS M 1) / 32 - M iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS P 1) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS P 1) *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 + M iq ip * path1 R (-1) (rowS P 1) (colS P 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS P 0) / 32 - M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS P 1) / 8 + M iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 1) / 8 + C ip ip * C ip iq * C iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * C ip iq * P iq ip *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * C ip iq * P iq ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 + C ip ip * C iq ip * P iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 + C ip ip * C iq ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * C iq ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + C ip ip * P ip ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 - C ip ip * P ip ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * P ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * P ip iq * P iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 + C ip ip * P iq ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 + C ip ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + C ip ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 + C ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 + C ip ip * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + 5 * C ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 32 + C ip ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C ip ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS P 1) / 8 - C ip iq * C iq ip * C iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip iq * C iq ip * P iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip iq * C iq ip * P iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + C ip iq * P iq ip * M ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 - C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 + C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - C ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 + C ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 + C ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 + C iq ip * P ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 - C iq ip * P ip iq * M ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C iq ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip * P iq ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * P iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C iq ip * P iq ip * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C iq ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 1) / 16 + C iq ip * P iq iq * M ip ip *
    pathSq R (-1) (rowS P 1) (colS M 1) / 8 - C iq ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 - C iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS P 0) / 16 - C iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS P 1) / 16 - C iq iq * P iq ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 32 + C iq iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C iq iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS P 0) / 32 - P ip ip * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 - P ip ip * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 16 + P ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - P ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 + P ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - P ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + P ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8 + P iq ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 + P iq ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + P iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 1) (colS C 0) / 16 + P iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 + P iq ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 - P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS P 0) / 16 + P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 + 5 * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 32 - P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 0) / 8) + ci ν ^ (2 : ℕ) * (-C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * pathW (rowS P 1)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 4 + P ip ip * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + P ip ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 4 + P ip ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS C 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0)
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + P iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 8 + P iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 8 - M ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 4 - M ip ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 4 + M iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 + M iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 4 + M iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + M iq ip * M iq iq * pathW
    (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 +
    path1 R 3 (rowS C 0) (colS P 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    path1 R 1 (rowS C 1) (colS C 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 +
    path1 R 1 (rowS C 1) (colS C 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 +
    path1 R 3 (rowS C 1) (colS P 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 +
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS P 1) / 4 -
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 -
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 -
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS P 0) / 8 -
    path1 R (-1) (rowS M 0) (colS M 0) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 8 +
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 1) (colS P 1) / 4 - M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 +
    path1 R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 -
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS P 1) / 4 -
    path1 R (-1) (rowS M 1) (colS M 0) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 4 +
    path1 R 1 (rowS P 0) (colS C 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 -
    M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 4 +
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 1) / 4 +
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    path1 R (-1) (rowS P 1) (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 -
    path1 R (-1) (rowS P 1) (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 -
    path1 R (-1) (rowS P 1) (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 -
    path1 R (-1) (rowS P 1) (colS P 1) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS P 1) (colS P 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 -
    path1 R (-1) (rowS P 1) (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 +
    C ip ip * C iq ip * M iq iq * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 1) / 4 -
    C ip ip * C iq ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 -
    C ip ip * C iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - C ip ip *
    C iq ip * pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip *
    C iq ip * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip *
    P ip ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - C ip ip * P ip ip *
    pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) *
    P iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) *
    P iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip ip * P iq ip * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS M 1) / 8 - C ip ip * P iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip ip * M iq ip * M iq iq * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 + C ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + C ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 + C ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 4 + C ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * path1 R (-1) (rowS P 1) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip ip * path1 R (-1) (rowS P 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS M 0) / 8 + C ip ip * path1 R (-1) (rowS P 1) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS M 0) / 4 - C ip iq * C iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip iq * C iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip iq * C iq ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip iq * C iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C iq ip * C iq iq * M iq iq * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P ip iq * M iq iq * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + C iq ip * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C iq iq * M iq ip * M iq iq * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS P 1) / 4 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - P iq ip * M ip iq * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - P iq ip * M ip iq * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - P iq ip * M ip iq * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 - P iq ip * M ip iq * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip * M iq ip * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M ip ip * path1 R 1 (rowS M 1) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 + M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 8 + M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 + M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 + M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 + M iq ip * path1 R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 4 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS P 0) / 8 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS P 1) / 4 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 0) / 4 + M iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + M iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + M iq ip * path1 R (-1) (rowS P 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - M iq ip * path1 R (-1) (rowS P 1) (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + M iq ip * path1 R (-1) (rowS P 1) (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 8 + M iq ip * path1 R (-1) (rowS P 1) (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + M iq ip * path1 R (-1) (rowS P 1) (colS P 1) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 + M iq ip * path1 R (-1) (rowS P 1) (colS P 1) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 + C ip ip * C ip iq * C iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip * C iq ip * M ip ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P iq ip * M ip iq * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS C 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS P 1) / 4 - C ip ip * P iq ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS M 1) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 1) / 4 - C ip ip * M ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS P 0) / 8 - C ip iq * C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 0) / 4 - C ip iq * P ip ip * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 + C ip iq * P iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 - C iq ip * C iq iq * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - C iq ip * P ip iq * M ip ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 + C iq ip * P ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1]
    (colS P 1) / 4 - C iq iq * P iq ip * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)]
    (colS M 1) / 4 + C iq iq * P iq iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)]
    (colS M 1) / 4 - C iq iq * M ip iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)]
    (colS P 0) / 8 - P ip iq * P iq ip * M iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)]
    (colS M 0) / 4 - P ip iq * P iq ip * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4 -
    P ip iq * M ip ip * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 0) / 4) + ci ν *
    (pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
    pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 + pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 +
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 + pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 +
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS P 1)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip ^ (3 : ℕ) * pathW (rowS P 1) [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1]
    (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip * pathW
    (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip *
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip *
    pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    C ip ip * pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW
    (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip *
    pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * pathW (rowS P 1)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - M iq ip * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 -
    M iq ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - M iq ip * pathW (rowS P 1)
    [R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip *
    pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    M iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    M iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - M iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW (rowS P 1)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - M iq ip * pathW
    (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 -
    M iq ip * pathW (rowS P 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip *
    pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    M iq ip * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS P 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW
    (rowS P 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW
    (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 2 -
    pathSq R (-1) (rowS P 1) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip ip * M iq ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C ip ip * M iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 + C ip ip * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip ip * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C ip ip * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C ip ip * M iq ip *
    pathW (rowS P 1) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C ip ip *
    M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    C ip ip * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS M 0) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) +
    C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) * pathSq R 1 (rowS C 0) (colS C 0) / 2 + C ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 1) (colS C 1) / 2 + C ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 1) (colS M 0) / 2 -
    C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C iq iq * M iq ip * pathW (rowS P 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C iq iq * M iq ip * pathW (rowS P 1) [R (-1), M.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) / 2 + C iq iq * M iq ip * pathW (rowS P 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) / 2 + C iq iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq iq * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq iq * M iq ip *
    pathW (rowS P 1) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq iq *
    M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    C iq iq * M iq ip * pathW (rowS P 1) [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + P ip iq * M iq ip * pathW (rowS P 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + P ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip iq * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW
    (rowS P 1) [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip iq * M iq ip *
    pathW (rowS P 1) [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS P 1) [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW
    (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW (rowS P 1) [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS P 1) [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS P 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW (rowS P 1)
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M iq ip * pathSq R (-1) (rowS P 1) (colS M 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 2 + M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 2 + M iq ip * pathSq R (-1) (rowS P 1) (colS C 1) *
    pathSq R 1 (rowS M 1) (colS P 1) / 2 + M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 2 + M iq ip * pathSq R (-1) (rowS P 1) (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 2 - C ip ip * C iq iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * P ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C iq iq * P ip iq * M iq ip * pathW (rowS P 1)
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1q2` is the critical row `q` of c₅(1) for its term**: `c5p1q2 ν R C P M` is
`solveR ν R 1 t iq` for the term `t = P *ᵥ resC4m1 ν R C P M` of `ModalSixthOrder.resC5p1`. -/
@[tmio T, powerlib_foundation] theorem c5p1q2_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1q2 ν R C P M = solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) iq := by
  rw [c5p1q2, resC4m1, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the stable rows for the term `P *ᵥ resC4m1 ν R C P M`, dotted with a row vector `u`,
expanded** (925 monomials): `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t` of `ModalSixthOrder.resC5p1`,
distributed into monomials in the critical entries, `(jν)⁻¹` and path words (`u` is the first vector
of one path word in each monomial), grouped by the powers of `(jν)⁻¹`; read at `u = rowS C 0`
(`C_{p·}`) in `resA6x1d` and at `u = rowS M 1` (`(A₋)_{q·}`) in `resB6x6d`. -/
def c5p1s2 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * path1 R 1 u (colS P 0) / 16 -
    C ip ip ^ (2 : ℕ) * C iq ip * M ip iq * path1 R 1 u (colS P 0) / 16 + C ip iq *
    C iq ip ^ (2 : ℕ) * M ip iq * path1 R 1 u (colS P 0) / 16 + C ip iq ^ (2 : ℕ) * C iq ip *
    M iq ip * path1 R 1 u (colS P 0) / 16 - C ip iq * C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS P 0) / 16 - C ip iq * P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) / 4 - C ip iq * P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) / 32 - C iq ip * C iq iq ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS P 0) / 16 + C iq ip * P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) / 32 + C iq ip * P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) / 8 + C iq ip * P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) / 16 + C ip ip * C ip iq * C iq ip * M iq iq *
    path1 R 1 u (colS P 0) / 8 + C ip ip * C ip iq * C iq iq * M iq ip *
    path1 R 1 u (colS P 0) / 8 + C ip ip * C iq ip * C iq iq * M ip iq *
    path1 R 1 u (colS P 0) / 8 + C ip ip * P ip ip * M ip iq * M iq ip *
    path1 R 1 u (colS P 0) / 128 - 3 * C ip ip * P iq ip * M ip ip * M ip iq *
    path1 R 1 u (colS P 0) / 64 + 3 * C ip ip * P iq ip * M ip iq * M iq iq *
    path1 R 1 u (colS P 0) / 64 - C ip iq * C iq ip * C iq iq * M iq iq *
    path1 R 1 u (colS P 0) / 8 + C ip iq * P ip ip * M ip ip * M iq ip *
    path1 R 1 u (colS P 0) / 64 - 9 * C ip iq * P ip ip * M iq ip * M iq iq *
    path1 R 1 u (colS P 0) / 64 + C ip iq * P iq ip * M ip ip * M iq iq *
    path1 R 1 u (colS P 0) / 32 + 3 * C ip iq * P iq ip * M ip iq * M iq ip *
    path1 R 1 u (colS P 0) / 64 - C ip iq * P iq iq * M ip ip * M iq ip *
    path1 R 1 u (colS P 0) / 16 + C ip iq * P iq iq * M iq ip * M iq iq *
    path1 R 1 u (colS P 0) / 8 - 3 * C iq ip * P ip ip * M ip ip * M ip iq *
    path1 R 1 u (colS P 0) / 64 + C iq ip * P ip ip * M ip iq * M iq iq *
    path1 R 1 u (colS P 0) / 64 - 3 * C iq ip * P ip iq * M ip ip * M iq iq *
    path1 R 1 u (colS P 0) / 16 - 17 * C iq ip * P ip iq * M ip iq * M iq ip *
    path1 R 1 u (colS P 0) / 64 - C iq ip * P iq iq * M ip ip * M ip iq *
    path1 R 1 u (colS P 0) / 32 - C iq ip * P iq iq * M ip iq * M iq iq *
    path1 R 1 u (colS P 0) / 32 - C iq iq * P ip ip * M ip iq * M iq ip *
    path1 R 1 u (colS P 0) / 128 + 3 * C iq iq * P iq ip * M ip ip * M ip iq *
    path1 R 1 u (colS P 0) / 64 - 3 * C iq iq * P iq ip * M ip iq * M iq iq *
    path1 R 1 u (colS P 0) / 64) + ci ν ^ (3 : ℕ) * (C ip ip ^ (2 : ℕ) * C iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - C ip iq * C iq ip ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 + C ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M iq ip ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 + C iq ip * C iq iq ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - C iq ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 - P ip ip * M ip ip ^ (2 : ℕ) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 16 + M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) * path1 R 1 u (colS P 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R 1 u (colS P 0) / 16 - M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 16 + C ip ip * C ip iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C ip ip * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 + C ip ip * C iq ip * M ip iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + C ip ip * C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - C ip ip * P ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 + C ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C ip ip * P iq ip * M ip ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - 3 * C ip ip * P iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 32 + C ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) / 32 + C ip ip * P iq iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 + C ip ip * M ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 + C ip ip * M ip iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 64 + C ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 + C ip ip * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C ip ip * M iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 + C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 + C ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 - C ip iq * C iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 - C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 u (colS P 0) / 8 - C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * path1 R 1 u (colS P 0) / 8 - C ip iq * C iq iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 - C ip iq * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C ip iq * C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C ip iq * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 16 + C ip iq * P iq ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 16 - C ip iq * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 + C ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 - C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 u (colS P 0) / 16 + C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 32 - C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C ip iq * M ip ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + 3 * C ip iq * M iq ip *
    M iq iq * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 32 - C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 u (colS P 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 u (colS P 0) / 4 - C ip iq * M iq ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 - C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * path1 R 1 u (colS P 0) / 8 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 u (colS P 0) / 4 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * path1 R 1 u (colS P 0) / 8 - C ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C ip iq * M iq iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C iq ip * C iq iq * M ip iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 - C iq ip * C iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 - C iq ip * C iq iq *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C iq ip * P ip ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) / 16 + C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) / 16 + C iq ip * P ip iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 - C iq ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C iq ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 + C iq ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) * path1 R 1 u (colS P 0) / 8 - 3 * C iq ip * P iq ip *
    M ip iq * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P iq iq * M ip ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - C iq ip * P iq iq * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 16 - C iq ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) / 16 + 3 * C iq ip * M ip ip *
    M ip iq * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 32 + C iq ip * M ip ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 - C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 - C iq ip * M ip ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS P 1) / 8 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + 7 * C iq ip * M ip iq *
    M iq ip * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 32 - C iq ip * M ip iq * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 32 + C iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS P 0) / 8 + C iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 u (colS P 0) / 8 - C iq ip * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS P 0) / 8 - C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 - C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + C iq iq * P ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - C iq iq * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - C iq iq * P iq ip * M ip ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 + 3 * C iq iq * P iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 32 - C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) / 32 - C iq iq * P iq iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 - C iq iq * M ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 - C iq iq * M ip iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 64 - C iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - C iq iq * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C iq iq * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + C iq iq * M iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 - C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - C iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 - C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 - P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 8 + P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 - P ip ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) / 16 - P ip ip * M ip ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS C 0) / 8 - P ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) / 16 - P ip ip * M ip iq * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 32 - P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 + 3 * P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 32 + 3 * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 32 - P ip ip * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS C 0) / 8 - P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + 3 * P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 32 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 + 3 * P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 32 - P ip iq * M ip ip * M iq ip *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 - P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 8 - P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 + P ip iq * M iq ip * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 4 + P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 u (colS P 0) / 4 - P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) / 4 + P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R 1 u (colS P 0) / 4 + P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 4 + P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) / 4 + P iq ip * M ip ip * M ip iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 16 - P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 16 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 8 + P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - P iq ip * M ip ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS C 1) / 16 - P iq ip * M ip iq * M iq iq *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 16 + P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 16 - P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) * path1 R 1 u (colS P 0) / 16 + P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) / 16 - P iq ip * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) / 16 - P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 16 + M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS P 0) / 8 - M ip ip * M ip iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS C 1) (colS P 0) / 16 - M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS P 0) / 16 + M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 u (colS P 0) / 8 - M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R 1 u (colS P 0) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) * path1 R 1 u (colS P 0) / 8 - M ip iq * M iq ip *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 + 3 * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R 1 u (colS P 0) / 32 - M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 + 3 * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 32 - M ip iq * M iq iq *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS C 1) (colS P 0) / 16 - M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS P 0) / 16 + M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R 1 u (colS P 0) / 4 + M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) * path1 R 1 u (colS P 0) / 4) + ci ν ^ (2 : ℕ) *
    (M ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 +
    M ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 -
    C ip ip * C iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 -
    C ip ip * C iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    C ip ip * P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 -
    C ip ip * M ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 -
    C ip ip * path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C ip ip * path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C ip iq * C iq ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 +
    C ip iq * P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 -
    C ip iq * M iq ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 -
    C ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 -
    C ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 -
    C ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 -
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 -
    C ip iq * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    C ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 +
    C iq ip * C iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    C iq ip * C iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 +
    C iq ip * P ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 +
    C iq ip * P ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 +
    C iq ip * P iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 +
    C iq ip ^ (2 : ℕ) * M ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 -
    C iq ip * M ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 -
    C iq ip * M ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 -
    C iq ip * M ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    C iq ip * M iq iq ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 -
    C iq ip * path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-1) (rowS C 0) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    C iq ip * path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R 1 (rowS M 0) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    C iq ip * path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    C iq ip * path1 R (-1) (rowS M 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 8 -
    C iq ip * path1 R (-1) (rowS M 0) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 4 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 +
    C iq ip * path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    C iq ip * path1 R (-1) (rowS M 1) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    C iq ip * path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    C iq iq * P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 +
    C iq iq * path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    C iq iq * path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    C iq iq * path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 +
    C iq iq * path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    P ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 +
    P ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 +
    P ip ip * path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    P ip ip * path1 R 1 (rowS M 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R (-1) (rowS M 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 -
    P ip ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip ip * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 8 -
    P ip ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 -
    P ip ip * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 +
    P ip ip * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 +
    P ip ip * path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    P ip iq * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 4 +
    P ip iq * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 4 +
    P ip iq * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 4 +
    P ip iq * path1 R (-1) (rowS M 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    P iq ip * M ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 -
    P iq ip * M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 -
    P iq ip * M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    P iq ip * M iq iq ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 8 +
    P iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 8 +
    P iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 -
    P iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    P iq ip * path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    P iq ip * path1 R 1 (rowS M 0) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 8 -
    P iq ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 1) / 8 -
    P iq ip * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 1) / 8 +
    P iq ip * path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 -
    P iq iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 -
    P iq iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    M ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 +
    M ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 -
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS C 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip * path1 R (-3) (rowS C 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 -
    M ip ip * path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    M ip ip * path1 R (-3) (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 +
    M ip ip * path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip * path1 R 1 (rowS M 0) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS M 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 8 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 -
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 +
    M ip ip * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-1) (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    M ip ip * path1 R (-3) (rowS P 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M ip ip * path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    M ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 -
    M ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 -
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 16 -
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 16 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 -
    M ip iq * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M ip iq * path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 -
    M iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 +
    M iq ip * path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 +
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 16 -
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 +
    M iq ip * path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 16 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R 1 u (colS P 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 -
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 +
    M iq ip * path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 -
    M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 4 -
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 4 +
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 -
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 -
    M iq iq * path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 4 +
    M iq iq * path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 8 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 - path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 - path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 u (colS P 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 4 + path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 - path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) / 4 -
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 + path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 u (colS P 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS P 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS P 0) / 4 - path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS P 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 u (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 - path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 1 u (colS P 0) / 8 + path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R 1 u (colS P 0) / 4 -
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) * path1 R 1 u (colS P 0) / 4 -
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 u (colS P 0) * path1 R 3 (rowS C 1) (colS P 0) / 8 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 u (colS P 0) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 u (colS P 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 u (colS P 0) / 4 -
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 + path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS P 0) / 4 - path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) / 4 -
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 1 u (colS P 0) / 4 - path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 - path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS P 0) / 8 - path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 + path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) * path1 R 1 u (colS P 0) / 8 -
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS P 0) / 4 + path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 1) * path1 R 1 u (colS P 0) / 4 + C ip ip * C ip iq * C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C ip iq *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 + C ip ip * C ip iq *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip * C iq ip * C iq iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C iq ip * M ip iq * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip ip * C iq ip * M iq iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C iq ip *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS C 1) / 4 - C ip ip * P ip ip * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip * P ip ip *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS M 0) / 4 - C ip ip * P ip ip *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS M 0) (colS M 0) / 8 - C ip ip * P ip iq *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS M 1) (colS M 0) / 4 + C ip ip * P iq ip * M ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 + C ip ip * P iq ip * M ip iq * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 - C ip ip * P iq ip * M iq iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 8 + C ip ip * P iq ip *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS M 1) / 8 + C ip ip * P iq iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C ip ip * M ip ip * M iq ip * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 + C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS C 0) (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R 3 (rowS M 0) (colS P 0) / 4 + C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * M ip ip *
    path1 R 1 u (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 0) / 4 + C ip ip * M ip iq *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS C 1) (colS C 0) / 4 + C ip ip * M ip iq *
    path1 R 1 u (colS P 0) * pathSq R 3 (rowS M 1) (colS P 0) / 4 + C ip ip * M ip iq *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS P 1) (colS M 0) / 4 + C ip ip * M iq ip * M iq iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 - C ip iq * C iq ip * C iq iq * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C ip iq * C iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip iq * C iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 + C ip iq * C iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip iq * C iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + C ip iq * P iq ip * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 + C ip iq * P iq ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C ip iq * P iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 + C ip iq * P iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip iq * M ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 - C ip iq * M iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 - C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 1) (colS C 1) / 4 - C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C iq ip * C iq iq * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P ip ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C iq ip * P ip iq * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 + C iq ip * P ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P iq ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 8 + C iq ip * P iq iq * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P iq iq * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 8 - C iq ip * P iq iq * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 4 - C iq ip * M ip ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 - C iq ip * M ip ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 4 - C iq ip * M ip ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C iq ip * M ip ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq ip * M ip ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 8 + C iq ip * M ip iq * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 8 + C iq ip * M iq iq * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq ip * M iq iq * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq ip * M iq iq * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq iq * P iq ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 16 + C iq iq * M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 16 + C iq iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 + C iq iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 + C iq iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip ip * M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 8 - P ip ip * M iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P ip ip * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 8 - P ip ip * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS M 0) (colS C 1) / 8 + P ip iq * M ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 - P ip iq * M iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS C 1) (colS M 1) / 4 + P ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS M 1) (colS C 1) / 4 + P iq ip * M ip ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 8 + P iq ip * M ip ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq ip * M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 16 + P iq ip * M ip iq * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + P iq ip * M ip iq * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - P iq iq * M ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 + P iq iq * M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 4 + P iq iq * M iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + P iq iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 1) / 4 + P iq iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 1) / 4 + M ip ip * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 4 + M ip ip * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 - M ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS P 0) / 8 + M ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - M ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS C 0) / 8 + M ip iq * M iq ip * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip * M iq iq * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS P 1) / 4 - M iq ip * M iq iq * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS C 1) / 4) + ci ν * (C iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 +
    C iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 1) / 2 + C iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    P ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS M 0) / 2 + P ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + P iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 +
    P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 1) / 4 + P iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 - M ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 -
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 - M ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 0) / 2 +
    path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS M 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 +
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 0) / 4 - path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - path1 R 1 u (colS P 0) * pathW
    (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - path1 R 1 u (colS P 0) * pathW
    (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 - path1 R 1 u (colS P 0) * pathW
    (rowS M 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 -
    path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R 1 u (colS P 0) *
    pathW (rowS M 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - path1 R 1 u (colS P 0) * pathW
    (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)]
    (colS C 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + path1 R 1 (rowS P 1) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 +
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 - path2 R (-1) 1
    (rowS C 0) M.toBlocks₂₂ (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 - path2 R (-3)
    (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 +
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 +
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 +
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 - path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂
    (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 -
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 -
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 -
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 - path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂
    (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 - path2 R (-1) 1 (rowS M 0)
    M.toBlocks₂₂ (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 - path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 +
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 +
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 +
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 + path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 - path2 R (-1) (-1) (rowS M 1)
    C.toBlocks₂₂ (colS M 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 - path2 R (-1) 1
    (rowS M 1) M.toBlocks₂₂ (colS C 0) * path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 +
    C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip *
    P ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip *
    P ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 -
    C ip ip * P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 -
    C ip ip * P iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip * M ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip *
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 +
    C ip ip * M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 + C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS P 0) / 4 - C ip ip ^ (2 : ℕ) * path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, R 1, R 1] (colS C 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW
    (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip ip * path1 R 1 u (colS P 0) *
    pathW (rowS C 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip *
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    C ip ip * path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW
    (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip ip * path1 R 1 u (colS P 0) *
    pathW (rowS M 0) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip ip *
    path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip ip * path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), M.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip * path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS P 1) / 2 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + C ip ip * pathSq R (-1) (rowS C 0) (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 - C ip ip * pathSq R 1 (rowS C 1) (colS C 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 + C ip ip * pathSq R 1 (rowS M 0) (colS C 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 + C ip ip * pathSq R (-1) (rowS M 0) (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 - C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 + C ip ip * pathSq R (-1) (rowS M 1) (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 - C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 - C ip iq * C iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq * C iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip iq * C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    C ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 +
    C ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 0) / 2 + C ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 +
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 0) / 2 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 + C iq ip * M ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * M ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    C iq ip * M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - C iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip * M iq iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip *
    M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 -
    C iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 -
    C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 -
    P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - P iq ip * M ip iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P iq ip * M ip iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P iq ip * M ip iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P iq ip * M ip iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 -
    P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 4 + P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - P iq iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - P iq iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 1) / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 0) / 2 + M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + M ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 + M ip iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 -
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 4 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 - M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 +
    M iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS P 1) / 2 + M iq ip * M iq iq * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + M iq ip * M iq iq * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 + M iq ip * M iq iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 0) / 2 + M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 + M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS P 1) / 2 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + M iq ip * path1 R 1 u (colS P 0) *
    pathW (rowS C 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 +
    M iq ip * path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW
    (rowS C 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW
    (rowS M 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + M iq ip * path1 R 1 u (colS P 0) *
    pathW (rowS M 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), C.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq ip * path1 R 1 u (colS P 0) * pathW
    (rowS P 0) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 + M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 + M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 1) / 2 + M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 + M iq ip * pathSq R (-3) (rowS C 0) (colS M 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 - M iq ip * pathSq R 1 (rowS C 1) (colS P 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 + M iq ip * pathSq R (-3) (rowS C 1) (colS M 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 + M iq ip * pathSq R 1 (rowS M 0) (colS P 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 + M iq ip * pathSq R (-1) (rowS M 0) (colS C 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 0) / 4 + M iq ip * pathSq R (-1) (rowS M 1) (colS C 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS P 1) / 2 + M iq ip * pathSq R (-3) (rowS P 0) (colS M 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS C 0) / 2 - M iq ip * pathSq R (-1) (rowS P 1) (colS C 1) *
    path2 R 1 (-1) u P.toBlocks₂₂ (colS M 1) / 2 - M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS P 1) / 2 + M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 - M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 + path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 2 + path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 2 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 + path1 R 1 u (colS P 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 0) (colS M 0) / 2 +
    path1 R 1 u (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS P 0) * pathSq R (-1) (rowS C 0) (colS C 1) / 2 +
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 2 + path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS P 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS P 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 + C ip ip * C ip iq * C iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * C ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * C iq ip *
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    C iq ip * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip ip * P iq ip * M ip iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip * P iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * M ip iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M iq ip * M iq iq * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip * M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip *
    M iq ip * path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C ip ip *
    M iq ip * path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    C ip iq * C iq iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 0) / 2 - C ip iq * P ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip iq * P iq iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * C iq iq * M ip ip * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * C iq iq * M iq iq *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * P ip iq *
    M ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip *
    P ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 1) / 2 +
    C iq ip * P ip iq * M iq iq * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C iq iq * P iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq iq * M ip iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 0) / 4 - C iq iq * M iq ip * M iq iq * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS P 1) / 2 - C iq iq * M iq ip *
    path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq *
    M iq ip * path1 R 1 u (colS P 0) * pathW (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 2 - C iq iq *
    M iq ip * path1 R 1 u (colS P 0) * pathW (rowS P 0) [R (-3), R (-3), R (-3)] (colS M 1) / 2 -
    P ip iq * M ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 0) / 2 - P ip iq * M iq ip * path1 R 1 u (colS P 0) * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - P ip iq * M iq ip * path1 R 1 u (colS P 0) * pathW (rowS M 0)
    [R 1, R 1, R 1] (colS C 0) / 2) + (pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip ^ (3 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip ^ (2 : ℕ) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) + C ip ip ^ (2 : ℕ) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) -
    C ip ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW
    u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
    M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 1) - path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R 1 3
    (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R 3 1 (rowS M 0)
    P.toBlocks₂₂ (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R 1 1
    (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - path2 R (-3)
    (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) +
    C ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) + C ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    C ip ip * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) + C ip ip * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + 2 * C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + 2 * C ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + 2 * C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C ip ip * pathSq R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip *
    pathSq R 1 (rowS M 1) (colS C 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) +
    C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C iq iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) +
    C iq iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) + C iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathW u
    [R 1, P.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C iq iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    C iq iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) + C iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) + C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) - P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + P ip iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) +
    P ip iq * M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) + P ip iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS M 0) + M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) + M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) +
    M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) + M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW
    u [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq * M iq ip * pathW u [R 1,
    P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS C 1) - 2 * C ip ip * P ip iq * M iq ip *
    pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C iq iq * P ip iq *
    M iq ip * pathW u [R 1, P.toBlocks₂₂, R (-1), R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1s2 u` is the stable part of c₅(1) for its term, dotted with `u`**: `c5p1s2 u ν R C P M`
is `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t = P *ᵥ resC4m1 ν R C P M` of `ModalSixthOrder.resC5p1`.
-/
@[tmio T, powerlib_foundation] theorem c5p1s2_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1s2 u ν R C P M = u ⬝ᵥ fun y => solveR ν R 1 (P *ᵥ resC4m1 ν R C P M) (Sum.inr y) := by
  rw [c5p1s2, resC4m1, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the critical row `q` for the term `M *ᵥ resC4p3 ν R C P M`, expanded** (1227
monomials): `solveR ν R 1 t iq` for the term `t` of `ModalSixthOrder.resC5p1`, distributed into
monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`; read
as `C_pq · c5p1q3` in `resA6x2a` and `(A₋)_qq · c5p1q3` in `resB6x7a`. -/
def c5p1q3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C ip ip ^ (3 : ℕ) * P iq ip * M iq iq / 512 - C ip iq * P iq ip ^ (2 : ℕ) *
    M iq iq ^ (2 : ℕ) / 768 + C iq ip * P ip ip ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) / 384 - 5 * C iq ip *
    P iq iq ^ (2 : ℕ) * M iq iq ^ (2 : ℕ) / 384 + C iq iq ^ (3 : ℕ) * P iq ip * M iq iq / 512 +
    C ip ip ^ (2 : ℕ) * C iq ip * P ip ip * M iq iq / 256 - 3 * C ip ip * C iq ip ^ (2 : ℕ) *
    P ip iq * M iq iq / 128 + 7 * C ip ip ^ (2 : ℕ) * C iq ip * P iq iq * M iq iq / 256 - 3 *
    C ip ip * C iq iq ^ (2 : ℕ) * P iq ip * M iq iq / 512 + 3 * C ip ip ^ (2 : ℕ) * C iq iq *
    P iq ip * M iq iq / 512 - 5 * C ip ip * P ip ip * P iq ip * M iq iq ^ (2 : ℕ) / 1152 - C ip ip *
    P ip ip ^ (2 : ℕ) * M iq ip * M iq iq / 256 - 11 * C ip ip * P iq ip * P iq iq *
    M iq iq ^ (2 : ℕ) / 576 + 3 * C ip ip * P iq ip ^ (2 : ℕ) * M ip iq * M iq iq / 512 + 7 *
    C ip ip * P iq iq ^ (2 : ℕ) * M iq ip * M iq iq / 256 - C ip iq * C iq ip ^ (2 : ℕ) * P ip ip *
    M iq iq / 64 - C ip iq * C iq ip ^ (2 : ℕ) * P iq iq * M iq iq / 64 - 3 * C ip iq *
    P ip ip ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) / 128 + C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    M iq iq / 256 - 5 * C ip iq * P iq iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) / 128 + C iq ip *
    C iq iq ^ (2 : ℕ) * P ip ip * M iq iq / 256 + 3 * C iq ip ^ (2 : ℕ) * C iq iq * P ip iq *
    M iq iq / 128 + 7 * C iq ip * C iq iq ^ (2 : ℕ) * P iq iq * M iq iq / 256 + C iq ip * P ip ip *
    P iq iq * M iq iq ^ (2 : ℕ) / 96 + C iq ip * P ip ip ^ (2 : ℕ) * M ip ip * M iq iq / 128 + 7 *
    C iq ip * P ip iq * P iq ip * M iq iq ^ (2 : ℕ) / 384 + C iq ip * P ip iq ^ (2 : ℕ) *
    M iq ip ^ (2 : ℕ) / 8 + 3 * C iq ip * P iq iq ^ (2 : ℕ) * M ip ip * M iq iq / 128 + 5 *
    C iq iq * P ip ip * P iq ip * M iq iq ^ (2 : ℕ) / 1152 + C iq iq * P ip ip ^ (2 : ℕ) * M iq ip *
    M iq iq / 256 + 11 * C iq iq * P iq ip * P iq iq * M iq iq ^ (2 : ℕ) / 576 - 3 * C iq iq *
    P iq ip ^ (2 : ℕ) * M ip iq * M iq iq / 512 - 7 * C iq iq * P iq iq ^ (2 : ℕ) * M iq ip *
    M iq iq / 256 + C ip ip * C ip iq * C iq ip * P iq ip * M iq iq / 128 + C ip ip ^ (2 : ℕ) *
    C ip iq * P iq ip * M iq ip / 256 - C ip ip * C iq ip * C iq iq * P ip ip * M iq iq / 128 - 7 *
    C ip ip * C iq ip * C iq iq * P iq iq * M iq iq / 128 + C ip ip ^ (2 : ℕ) * C iq ip * P ip iq *
    M iq ip / 32 - 3 * C ip ip * P ip ip * P iq iq * M iq ip * M iq iq / 128 - C ip ip * P ip iq *
    P iq ip * M iq ip * M iq iq / 32 + 3 * C ip ip * P iq ip * P iq iq * M ip ip * M iq iq / 128 -
    C ip iq * C iq ip * C iq iq * P iq ip * M iq iq / 128 - 3 * C ip iq * C iq ip ^ (2 : ℕ) *
    P ip iq * M iq ip / 64 - C ip iq ^ (2 : ℕ) * C iq ip * P iq ip * M iq ip / 64 + C ip iq *
    C iq iq ^ (2 : ℕ) * P iq ip * M iq ip / 256 - C ip iq * P ip ip * P iq ip * M iq ip *
    M iq iq / 128 + 5 * C ip iq * P ip ip * P iq iq * M iq ip ^ (2 : ℕ) / 64 + 5 * C ip iq *
    P ip iq * P iq ip * M iq ip ^ (2 : ℕ) / 64 + 5 * C ip iq * P iq ip * P iq iq * M iq ip *
    M iq iq / 128 - 5 * C ip iq * P iq ip ^ (2 : ℕ) * M ip iq * M iq ip / 768 + C iq ip *
    C iq iq ^ (2 : ℕ) * P ip iq * M iq ip / 32 + 13 * C iq ip * P ip ip * P ip iq * M iq ip *
    M iq iq / 128 - C iq ip * P ip ip * P iq ip * M ip iq * M iq iq / 384 + C iq ip *
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip / 48 - 3 * C iq ip * P ip iq * P iq ip * M ip ip *
    M iq iq / 128 - 5 * C iq ip * P ip iq * P iq iq * M iq ip * M iq iq / 128 - 11 * C iq ip *
    P iq ip * P iq iq * M ip iq * M iq iq / 384 + C iq ip * P iq iq ^ (2 : ℕ) * M ip iq *
    M iq ip / 192 + 3 * C iq iq * P ip ip * P iq iq * M iq ip * M iq iq / 128 + C iq iq * P ip iq *
    P iq ip * M iq ip * M iq iq / 32 - 3 * C iq iq * P iq ip * P iq iq * M ip ip * M iq iq / 128 +
    3 * C ip ip * C ip iq * C iq ip * P ip ip * M iq ip / 128 - 3 * C ip ip * C ip iq * C iq ip *
    P iq iq * M iq ip / 128 - C ip ip * C ip iq * C iq iq * P iq ip * M iq ip / 128 - C ip ip *
    C iq ip * C iq iq * P ip iq * M iq ip / 16 + 5 * C ip ip * P ip ip * P iq ip * M ip iq *
    M iq ip / 1152 + 7 * C ip ip * P ip iq * P iq ip * M ip ip * M iq ip / 256 - 5 * C ip ip *
    P iq ip * P iq iq * M ip iq * M iq ip / 1152 - 3 * C ip iq * C iq ip * C iq iq * P ip ip *
    M iq ip / 128 + 3 * C ip iq * C iq ip * C iq iq * P iq iq * M iq ip / 128 + 11 * C ip iq *
    P ip ip * P iq ip * M ip ip * M iq ip / 384 - 5 * C ip iq * P iq ip * P iq iq * M ip ip *
    M iq ip / 384 - 5 * C iq ip * P ip ip * P ip iq * M ip ip * M iq ip / 128 - C iq ip * P ip ip *
    P iq iq * M ip iq * M iq ip / 96 - 19 * C iq ip * P ip iq * P iq ip * M ip iq * M iq ip / 384 +
    9 * C iq ip * P ip iq * P iq iq * M ip ip * M iq ip / 128 - 5 * C iq iq * P ip ip * P iq ip *
    M ip iq * M iq ip / 1152 - 7 * C iq iq * P ip iq * P iq ip * M ip ip * M iq ip / 256 + 5 *
    C iq iq * P iq ip * P iq iq * M ip iq * M iq ip / 1152) + ci ν ^ (4 : ℕ) * (C ip ip ^ (2 : ℕ) *
    M iq iq * path1 R 3 (rowS C 1) (colS P 0) / 128 + C ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 128 - 5 * C ip ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS P 0) / 576 + C iq ip ^ (2 : ℕ) * M iq iq *
    path1 R 3 (rowS C 0) (colS P 1) / 32 + C iq ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS P 0) (colS C 1) / 32 + C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 0) (colS P 0) / 192 - C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS P 1) / 64 + C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS P 1) / 96 + C iq iq ^ (2 : ℕ) * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 128 + C iq iq ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 128 + 5 * C iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS P 0) / 576 + P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 3 (rowS C 1) (colS M 0) / 64 + P ip ip * M iq iq ^ (2 : ℕ) *
    path1 R 5 (rowS C 1) (colS P 0) / 96 + P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 5 (rowS M 1) (colS C 0) / 64 + P ip ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS C 0) / 96 - P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS C 0) (colS M 1) / 128 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 96 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 1) / 64 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 5 (rowS C 1) (colS P 1) / 192 - P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R 3 (rowS M 0) (colS C 1) / 128 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 96 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 1) / 64 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS P 1) (colS C 1) / 192 + P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 0) / 48 - 3 * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + P iq iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) / 48 - C ip ip * C iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 64 - 3 * C ip ip * C iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 64 + C ip ip ^ (2 : ℕ) * C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 64 - 3 * C ip ip * C iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 64 - C ip ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - C ip ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - C ip ip * P ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 64 - C ip ip * P ip ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 64 - C ip ip * P ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 64 + C ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 - C ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 + C ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + C ip ip ^ (2 : ℕ) * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 128 - 3 * C ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 64 - C ip ip * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 + C ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 - C ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 - 3 * C ip ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 64 - 3 * C ip ip * P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 64 - 3 * C ip ip * P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 64 + C ip ip * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 64 - C ip ip * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) / 16 - C ip ip * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) / 128 + C ip ip * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 128 - C ip iq * C iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 64 + C ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 64 + C ip iq * P iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS M 1) / 96 - C ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 64 + C ip iq * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 64 + C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 64 - C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 64 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS P 0) (colS P 0) / 64 - C ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 64 - 3 * C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS P 1) / 64 + C ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) / 64 + C iq ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 64 + 3 * C iq ip * C iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 64 + C iq ip * C iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 64 + 3 * C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 64 - 3 * C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + C iq ip * P ip ip * M iq iq *
    path1 R 3 (rowS C 0) (colS C 0) / 32 + C iq ip * P ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - 3 * C iq ip * P ip ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + C iq ip * P ip ip * M iq iq *
    path1 R 5 (rowS M 0) (colS P 0) / 32 + C iq ip * P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS M 1) / 96 + C iq ip * P ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 32 + C iq ip * P ip ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 + C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS P 0) (colS M 0) / 32 - 3 * C iq ip * P ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + C iq ip * P ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + C iq ip * P ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 32 + C iq ip ^ (2 : ℕ) * P ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C iq ip * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 1) / 64 + C iq ip * P iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS C 1) / 64 - C iq ip * P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 1) / 64 + C iq ip * P iq ip * M iq iq *
    path1 R 5 (rowS M 0) (colS P 1) / 64 + C iq ip * P iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS M 1) / 64 - C iq ip * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 64 - 3 * C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 32 + C iq ip * P iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - 3 * C iq ip * P iq iq * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + C iq ip * P iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS M 1) / 96 + C iq ip * P iq iq * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 - 3 * C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 32 - C iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS P 0) (colS P 0) / 32 + C iq ip * M ip ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) / 64 + C iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 64 - C iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 32 + C iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) / 96 - 7 * C iq ip * M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS P 1) / 64 + C iq ip * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 1) / 64 + C iq iq * P ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 0) / 64 + C iq iq * P ip ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 0) / 64 + C iq iq * P ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) / 64 - C iq iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 128 + 3 * C iq iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 - C iq iq * P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + C iq iq * P iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + 3 * C iq iq * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 64 + 3 * C iq iq * P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 64 + 3 * C iq iq * P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 64 - C iq iq * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 0) / 64 + C iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) / 16 + C iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) / 128 - C iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 128 - P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS M 0) / 64 + P ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + P ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS M 1) / 96 + P ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64 - P ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS C 0) / 64 + P ip ip * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 96 + P ip ip * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS C 1) / 96 + P ip ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS M 0) / 32 + P ip ip * P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 32 - P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 + P ip ip * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS C 0) (colS M 0) / 32 + P ip ip * M iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 64 + P ip ip * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R 5 (rowS C 0) (colS P 0) / 64 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 5 (rowS M 0) (colS C 0) / 32 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + P ip ip * M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 64 + P ip ip * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 1) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS C 0) / 64 + P ip ip * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 32 + P ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS M 0) / 128 + P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 128 + P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 128 + P ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 0) / 32 + P ip iq * P iq ip * M iq iq *
    path1 R 5 (rowS M 1) (colS C 0) / 128 + P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 - P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS P 1) / 8 + 3 * P ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 + 3 * P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS C 1) / 8 - P iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + P iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 64 + P iq ip * P iq iq * M iq iq *
    path1 R 3 (rowS C 1) (colS M 1) / 192 - P iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + 7 * P iq ip * P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 192 + P iq ip * P iq iq * M iq iq *
    path1 R 5 (rowS M 1) (colS C 1) / 192 + P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS C 0) (colS P 0) / 64 - P iq ip * M ip ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 64 - P iq ip * M ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 64 + P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS C 0) / 64 - P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 32 - P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 128 - P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + P iq ip * M iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS P 1) / 128 + P iq ip * M iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 1) / 32 + P iq ip * M iq ip * M iq iq *
    path1 R 5 (rowS C 0) (colS P 1) / 128 + P iq ip * M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 1) / 32 + P iq ip * M iq ip * M iq iq *
    path1 R 3 (rowS P 0) (colS C 1) / 128 + P iq ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS C 1) / 128 - P iq iq * M ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) / 32 - P iq iq * M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 32 + P iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 32 - P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 1) / 8 - 3 * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 64 - 3 * P iq iq * M iq ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) / 64 - 3 * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - P iq iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 1) / 8 - 3 * P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) / 64 - 3 * P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 64 - C ip ip * C ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 64 - C ip ip * C ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - C ip ip * C iq ip * C iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * C iq ip * P ip ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 - C ip ip * C iq ip * P ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - 3 * C ip ip * C iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 64 - C ip ip * C iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) / 16 - C ip ip * C iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) / 16 - C ip ip * C iq iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 - C ip ip * P ip ip * P iq ip *
    path1 R 3 (rowS M 1) (colS M 1) / 144 - C ip ip * P ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * P ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS M 0) / 128 - C ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - 5 * C ip ip * P iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS M 1) / 576 + C ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 64 - C ip ip * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 64 - C ip ip * P iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 64 + C ip ip * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) / 144 - C ip iq * C iq ip * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 32 + C ip iq * C iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS C 0) / 32 - C ip iq * C iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + C ip iq * C iq ip * M iq ip *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 32 + C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS P 1) (colS C 1) / 32 + C ip iq * C iq iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 64 + C ip iq * C iq iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + 5 * C ip iq * P ip ip * P iq ip *
    path1 R 3 (rowS M 1) (colS M 0) / 192 - C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R 3 (rowS C 1) (colS C 0) / 32 - C ip iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R 5 (rowS M 1) (colS P 0) / 32 + C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS M 0) / 32 - C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * P iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS M 0) / 192 - 3 * C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - 3 * C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + C ip iq * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 0) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 5 (rowS M 1) (colS P 1) / 64 + C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) / 32 - 3 * C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + C ip iq * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS P 0) / 32 + C ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) / 96 + C iq ip * C iq iq * P ip ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + C iq ip * C iq iq * P ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + 3 * C iq ip * C iq iq * P iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 64 + C iq ip * C iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + C iq ip * C iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) / 16 + 3 * C iq ip * P ip ip * P ip iq *
    path1 R 3 (rowS M 1) (colS M 0) / 64 + C iq ip * P ip ip * P iq iq *
    path1 R 3 (rowS M 1) (colS M 1) / 96 - C iq ip * P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip * P ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 32 - C iq ip * P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C iq ip * P ip ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 32 + C iq ip * P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 32 - C iq ip * P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + 5 * C iq ip * P ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS M 1) / 192 + C iq ip * P ip iq * P iq iq *
    path1 R 3 (rowS M 1) (colS M 0) / 64 - C iq ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C iq ip * P ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) / 16 + C iq ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C iq ip * P ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq ip * P ip iq * M iq ip *
    path1 R 5 (rowS M 0) (colS P 0) / 16 + 3 * C iq ip * P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) / 16 - C iq ip * P ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + C iq ip * P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - 3 * C iq ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 32 + C iq ip * P iq iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 32 + C iq ip * P iq iq * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 32 + C iq ip * P iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 32 + C iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) / 16 + C iq ip * M ip ip * M iq ip *
    path1 R 3 (rowS P 0) (colS P 1) / 32 - C iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS P 0) / 16 + C iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) / 96 + C iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS P 1) / 48 + C iq iq * P ip ip * P iq ip *
    path1 R 3 (rowS M 1) (colS M 1) / 144 + C iq iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq iq * P ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS M 0) / 128 + C iq iq * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C iq iq * P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C iq iq * P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + 5 * C iq iq * P iq ip * P iq iq *
    path1 R 3 (rowS M 1) (colS M 1) / 576 - C iq iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq iq * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) / 64 + C iq iq * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS P 1) / 64 + C iq iq * P iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) / 64 - C iq iq * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) / 144 + P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + P ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + 3 * P ip ip * P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 16 - P ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 96 - P ip ip * P iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + P ip ip * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS M 1) / 48 - P ip ip * P iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + P ip ip * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS C 1) / 48 + P ip ip * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 - P ip ip * M ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + P ip ip * M ip ip * M iq ip *
    path1 R 5 (rowS C 0) (colS P 0) / 32 - P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 32 + P ip ip * M ip ip * M iq ip *
    path1 R 3 (rowS P 0) (colS C 0) / 32 + P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R 5 (rowS C 1) (colS P 0) / 48 - P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS C 0) / 48 - 3 * P ip iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 64 + P ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS C 0) (colS M 0) / 64 - P ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + P ip iq * P iq ip * M iq ip *
    path1 R 5 (rowS M 0) (colS C 0) / 64 + 3 * P ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) / 64 - P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - P ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip iq * P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS C 0) / 8 - P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + P ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 64 - P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - P iq ip * P iq iq * M ip ip *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * P iq iq * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 96 + P iq ip * P iq iq * M iq ip *
    path1 R 3 (rowS C 0) (colS M 1) / 96 + P iq ip * P iq iq * M iq ip *
    path1 R 5 (rowS M 0) (colS C 1) / 96 - P iq ip * M ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + P iq ip * M ip ip * M iq ip *
    path1 R 5 (rowS C 0) (colS P 1) / 64 - P iq ip * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) / 16 + P iq ip * M ip ip * M iq ip *
    path1 R 3 (rowS P 0) (colS C 1) / 64 - P iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 96 + P iq ip * M ip iq * M iq ip *
    path1 R 5 (rowS C 1) (colS P 1) / 96 - P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 96 + P iq ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 1) (colS C 1) / 96 + P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 96 + P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 96) + ci ν ^ (3 : ℕ) * (M iq iq ^ (2 : ℕ) * path2 R 5 3
    (rowS C 1) P.toBlocks₂₂ (colS P 0) / 48 + M iq iq ^ (2 : ℕ) * path2 R 3 3 (rowS P 1)
    C.toBlocks₂₂ (colS P 0) / 48 + M iq iq ^ (2 : ℕ) * path2 R 3 1 (rowS P 1) P.toBlocks₂₂
    (colS C 0) / 48 + C ip ip ^ (2 : ℕ) * M iq iq * pathSq R 3 (rowS C 1) (colS P 0) / 32 +
    C ip ip ^ (2 : ℕ) * M iq iq * pathSq R 1 (rowS P 1) (colS C 0) / 32 - C ip ip *
    M iq iq ^ (2 : ℕ) * pathSq R 3 (rowS P 1) (colS P 0) / 48 - C ip ip * M iq iq * path2 R 3 3
    (rowS C 1) C.toBlocks₂₂ (colS P 0) / 32 - C ip ip * M iq iq * path2 R 3 1 (rowS C 1)
    P.toBlocks₂₂ (colS C 0) / 32 - C ip ip * M iq iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂
    (colS P 0) / 32 - C ip ip * M iq iq * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 32 -
    C ip ip * M iq iq * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 32 - C ip ip * M iq iq *
    path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 + C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) ^ (2 : ℕ) / 8 - C iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 + C iq ip * M iq iq * path2 R 3 3 (rowS C 0) C.toBlocks₂₂
    (colS P 0) / 16 + C iq ip * M iq iq * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 16 +
    C iq ip * M iq iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 16 + C iq ip * M iq iq *
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 1) / 16 + C iq ip * M iq iq * path2 R 5 3 (rowS M 0)
    P.toBlocks₂₂ (colS P 0) / 16 + C iq ip * M iq iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂
    (colS P 1) / 16 + C iq ip * M iq iq * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 16 +
    C iq ip * M iq iq * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 16 + C iq ip * M iq iq *
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 16 + C iq ip * M iq iq * path2 R 1 1
    (rowS P 1) C.toBlocks₂₂ (colS C 1) / 16 + C iq ip * M iq iq * path2 R 1 3 (rowS P 1)
    M.toBlocks₂₂ (colS P 1) / 16 + C iq ip * M iq iq * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂
    (colS M 1) / 16 + C iq iq * M iq iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 32 +
    C iq iq * M iq iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 32 + C iq iq * M iq iq *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 32 + C iq iq * M iq iq * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 32 + C iq iq * M iq iq * path2 R 1 3 (rowS P 1) M.toBlocks₂₂
    (colS P 0) / 32 + C iq iq * M iq iq * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 32 +
    P ip ip * M iq iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 16 + P ip ip * M iq iq *
    path2 R 3 5 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 16 + P ip ip * M iq iq * path2 R 3 1 (rowS C 1)
    P.toBlocks₂₂ (colS M 0) / 16 + P ip ip ^ (2 : ℕ) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS M 0) / 16 + P ip ip ^ (2 : ℕ) * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 16 +
    P ip ip * M iq iq * path2 R 5 5 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 16 + P ip ip * M iq iq *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 16 + P ip ip * M iq iq * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS M 0) / 16 + P ip ip * M iq iq * path2 R 1 3 (rowS P 1) M.toBlocks₂₂
    (colS C 0) / 16 - P iq ip * M iq iq * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 32 -
    P iq ip * M iq iq * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 32 - P iq ip * M iq iq *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 32 + P iq ip * M iq iq * path2 R 3 3
    (rowS C 1) C.toBlocks₂₂ (colS C 1) / 32 + P iq ip * M iq iq * path2 R 3 5 (rowS C 1)
    M.toBlocks₂₂ (colS P 1) / 32 + P iq ip * M iq iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂
    (colS M 1) / 32 - P iq ip * M iq iq * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 32 -
    P iq ip * M iq iq * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 32 + P iq ip * M iq iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M iq iq * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M iq iq * path2 R 5 5 (rowS M 1) C.toBlocks₂₂
    (colS P 1) / 32 + P iq ip * M iq iq * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 32 -
    P iq ip * M iq iq * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 32 - P iq ip *
    M iq iq * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 32 + P iq ip * M iq iq * path2 R 1
    1 (rowS P 1) C.toBlocks₂₂ (colS M 1) / 32 + P iq ip * M iq iq * path2 R 1 3 (rowS P 1)
    M.toBlocks₂₂ (colS C 1) / 32 + P iq iq * M iq iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 0) / 16 + P iq iq * M iq iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 16 +
    P iq iq * M iq iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 16 + P iq iq * M iq iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 16 + P iq iq * M iq iq * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 0) / 16 + P iq iq * M iq iq * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂
    (colS M 0) / 16 + P iq iq * M iq iq * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 16 -
    M ip ip * M iq iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 0) / 16 - M ip ip * M iq iq *
    path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 16 - M ip ip * M iq iq * path2 R 1 (-1)
    (rowS P 1) P.toBlocks₂₂ (colS C 0) / 16 - M iq ip ^ (2 : ℕ) * path2 R 3 1 (rowS C 0)
    P.toBlocks₂₂ (colS P 1) / 8 + M iq ip * M iq iq * path2 R 5 3 (rowS C 0) P.toBlocks₂₂
    (colS P 0) / 32 - M iq ip * M iq iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) / 32 -
    M iq ip ^ (2 : ℕ) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) / 8 - M iq ip ^ (2 : ℕ) *
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 8 + M iq ip * M iq iq * path2 R 3 3
    (rowS P 0) C.toBlocks₂₂ (colS P 0) / 32 + M iq ip * M iq iq * path2 R 3 1 (rowS P 0)
    P.toBlocks₂₂ (colS C 0) / 32 - M iq ip * M iq iq * path2 R 1 1 (rowS P 1) C.toBlocks₂₂
    (colS P 1) / 32 - M iq ip * M iq iq * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 32 -
    M iq iq * path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS C 1) (colS P 0) / 32 - M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS P 1) (colS C 0) / 32 + M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS C 1) (colS C 0) / 16 + M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 5 (rowS M 1) (colS P 0) / 16 + M iq iq *
    path1 R 1 (rowS P 1) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 16 - M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS P 1) (colS P 0) / 16 + M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS C 1) (colS P 1) / 16 + M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS P 1) (colS C 1) / 16 + M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS C 1) (colS C 0) / 16 + M iq iq *
    path1 R 3 (rowS C 1) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS C 1) (colS C 1) / 32 + M iq iq *
    path1 R 3 (rowS C 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 32 + M iq iq *
    path1 R 3 (rowS C 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 - M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 32 + M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 16 + M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 5 (rowS M 1) (colS P 1) / 32 - M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 32 + M iq iq *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 + M iq iq *
    path1 R 3 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 3 (rowS C 1) (colS P 1) / 16 - M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS P 1) (colS P 1) / 32 - M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS P 1) (colS P 0) / 16 - M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 32 - M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 1) (colS P 1) / 32 + M iq iq *
    path1 R 3 (rowS M 1) (colS C 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 16 + M iq iq *
    path1 R 3 (rowS P 0) (colS P 0) * path1 R 5 (rowS M 1) (colS C 0) / 32 + M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) * path1 R 5 (rowS M 1) (colS C 1) / 48 + M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 5 (rowS M 1) (colS P 0) / 16 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 5 (rowS M 1) (colS P 1) / 32 + M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 (rowS P 1) (colS M 0) / 16 - M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) / 32 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 (rowS P 1) (colS M 1) / 32 + M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS P 1) (colS C 1) / 16 - C ip ip * C iq ip *
    M iq iq * pathSq R 3 (rowS C 0) (colS P 0) / 16 - C ip ip * C iq ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 1) / 16 + C ip ip ^ (2 : ℕ) * C iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * C iq ip * M iq iq *
    pathSq R 1 (rowS P 0) (colS C 0) / 16 - C ip ip * C iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 1) / 16 - C ip ip * C iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS P 1) / 8 - C ip ip * C iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 -
    C ip ip * C iq iq * M iq iq * pathSq R 3 (rowS C 1) (colS P 0) / 32 - C ip ip * C iq iq *
    M iq iq * pathSq R 1 (rowS P 1) (colS C 0) / 32 - C ip ip * P ip ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS C 0) / 16 - C ip ip * P ip ip ^ (2 : ℕ) *
    pathSq R 3 (rowS M 1) (colS M 0) / 16 - C ip ip * P ip ip * M iq iq *
    pathSq R 5 (rowS M 1) (colS P 0) / 16 - C ip ip * P ip ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS M 0) / 16 + C ip ip * P iq ip * M iq iq *
    pathSq R 1 (rowS C 0) (colS C 0) / 32 - C ip ip * P iq ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS C 1) / 32 + C ip ip * P iq ip * M iq iq *
    pathSq R 3 (rowS M 0) (colS P 0) / 32 + C ip ip ^ (2 : ℕ) * P iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 32 - C ip ip * P iq ip * M iq iq *
    pathSq R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * P iq ip * M iq iq *
    pathSq R 5 (rowS M 1) (colS P 1) / 32 + C ip ip * P iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS M 0) / 32 - C ip ip * P iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS M 1) / 32 - C ip ip * P iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS C 1) / 32 - C ip ip * P iq ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 32 -
    C ip ip * P iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 32 - C ip ip * P iq iq *
    M iq iq * pathSq R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * P iq iq * M iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * P iq iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * M ip ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 0) / 16 - C ip ip * M iq ip * M iq iq *
    pathSq R 3 (rowS P 0) (colS P 0) / 32 + C ip ip * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 1) / 32 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 - C ip ip * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 72 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - C ip iq * C iq ip ^ (2 : ℕ) *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 - C ip iq * P iq ip * M iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * P iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS C 0) / 16 + C ip iq * P iq ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 16 +
    C ip iq * P iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 0) / 16 + C ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS P 0) (colS P 0) / 8 + C ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 0) / 16 - C ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 + C ip iq * M iq ip * path2 R 3 3 (rowS C 1) C.toBlocks₂₂
    (colS P 0) / 16 + C ip iq * M iq ip * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 -
    C ip iq * M iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 + C ip iq * M iq ip *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 + C ip iq * M iq ip * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 16 + C ip iq * M iq ip * path2 R 1 3 (rowS P 1) M.toBlocks₂₂
    (colS P 0) / 16 + C ip iq * M iq ip * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 +
    C ip iq * path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq *
    path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 48 + C iq ip * C iq iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 + C iq ip * C iq iq * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 1) / 8 + C iq ip * P ip ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS C 1) / 16 + C iq ip * P ip ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 16 +
    C iq ip * P ip ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS M 1) / 16 + C iq ip * P ip iq *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 + C iq ip * P ip iq * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 8 + C iq ip * P ip iq * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS M 0) / 8 - C iq ip * P iq iq * M iq iq * pathSq R 3 (rowS M 1) (colS P 1) / 8 + C iq ip *
    P iq iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq iq * path2 R 3 5
    (rowS M 1) M.toBlocks₂₂ (colS P 1) / 16 + C iq ip * P iq iq * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS M 1) / 16 + C iq ip * M ip ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 - C iq ip * M ip iq * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS P 0) / 8 - 3 * C iq ip * M iq ip * M iq iq * pathSq R 1 (rowS P 0) (colS P 1) / 16 +
    C iq ip * M iq ip * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 1) / 8 + C iq ip * M iq ip *
    path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 1) / 8 + C iq ip * M iq ip * path2 R 5 3 (rowS M 0)
    P.toBlocks₂₂ (colS P 1) / 8 + C iq ip * M iq ip * path2 R 1 1 (rowS P 0) C.toBlocks₂₂
    (colS C 1) / 8 + C iq ip * M iq ip * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 1) / 8 +
    C iq ip * M iq ip * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 8 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 + C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip *
    path1 R 3 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS C 1) / 16 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip *
    path1 R 1 (rowS P 1) (colS C 1) * path1 R 3 (rowS M 1) (colS C 1) / 16 + C iq ip *
    path1 R 3 (rowS M 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 1) / 16 + C iq ip *
    path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 48 + C iq ip *
    path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 1) / 24 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq iq * P iq ip *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 32 + C iq iq * P iq ip * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 1) / 32 + C iq iq * P iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS M 1) / 32 + C iq iq * M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS P 0) (colS P 1) / 8 + C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS M 1) (colS C 1) / 32 + C iq iq *
    path1 R 3 (rowS M 1) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 72 + C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * P iq ip *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 24 + P ip ip * P iq ip * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS C 1) / 24 + P ip ip * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 + P ip ip * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 - P ip ip * M iq ip * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 - P ip ip * M iq ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 - P ip ip * M iq ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * M iq ip * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M iq ip *
    path2 R 3 5 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M iq ip * path2 R 3 1 (rowS C 0)
    P.toBlocks₂₂ (colS M 0) / 8 - P ip ip * M iq ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) / 8 - P ip ip * M iq ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 +
    P ip ip * M iq ip * path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M iq ip *
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M iq ip * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) / 8 + P ip ip * M iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS C 1) / 8 + P ip ip * M iq ip * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 +
    P ip ip * M iq ip * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * M iq ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - P ip ip * M iq ip * path2 R (-1) 1
    (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip * path1 R 3 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS M 0) / 16 + P ip ip * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 5 (rowS C 0) (colS P 0) / 16 + P ip ip * path1 R 1 (rowS C 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * path1 R 3 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P ip ip * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 5 (rowS C 1) (colS P 0) / 24 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 5 (rowS M 0) (colS P 0) / 8 + P ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + P ip ip * path1 R 1 (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip ip * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R 5 (rowS M 1) (colS P 0) / 16 + P ip ip * path1 R 1 (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS M 0) / 16 + P ip ip * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 3 (rowS P 0) (colS C 0) / 16 + P ip ip * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS C 0) / 24 + P ip iq * P iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS M 0) / 32 + P ip iq * P iq ip * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 32 +
    P ip iq * M iq ip ^ (2 : ℕ) * pathSq R 3 (rowS C 0) (colS P 0) / 8 - P ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS C 1) (colS P 1) / 8 + P ip iq * M iq ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 32 + P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 + P ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 32 - P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P ip iq * M iq ip * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 + P ip iq * M iq ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 + P ip iq * M iq ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 +
    P ip iq * M iq ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + P ip iq * M iq ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + P ip iq * M iq ip * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + P ip iq * M iq ip * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 + P ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip iq * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS M 0) / 32 + P ip iq * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + P ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + P ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS M 0) / 32 + P iq ip * P iq iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂
    (colS M 1) / 48 + P iq ip * P iq iq * path2 R 3 5 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 48 -
    P iq ip * M ip ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 - P iq ip * M ip ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 - P iq ip * M ip iq * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 32 - P iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R 3 (rowS M 1) (colS C 1) / 32 - P iq ip * M ip iq * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 32 + P iq ip * M iq ip * M iq iq *
    pathSq R 1 (rowS C 0) (colS P 1) / 32 + P iq ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 1) / 32 + P iq ip * M iq ip * path2 R 3 3 (rowS C 0)
    C.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M iq ip * path2 R 3 5 (rowS C 0) M.toBlocks₂₂
    (colS P 1) / 16 + P iq ip * M iq ip * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS M 1) / 16 +
    P iq ip * M iq ip * path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M iq ip *
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M iq ip * path2 R 1 1 (rowS P 0)
    C.toBlocks₂₂ (colS M 1) / 16 + P iq ip * M iq ip * path2 R 1 3 (rowS P 0) M.toBlocks₂₂
    (colS C 1) / 16 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * path1 R 3 (rowS C 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + P iq ip * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS M 1) / 24 + P iq ip * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 5 (rowS C 0) (colS P 1) / 32 - P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + P iq ip * path1 R 3 (rowS C 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 5 (rowS C 1) (colS P 1) / 48 - P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 5 (rowS M 0) (colS P 1) / 16 + P iq ip * path1 R 1 (rowS P 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + P iq ip * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 1) / 16 + P iq ip * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R 5 (rowS M 1) (colS P 1) / 32 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * path1 R 1 (rowS P 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * path1 R 3 (rowS M 1) (colS M 0) *
    path1 R 3 (rowS P 0) (colS C 1) / 32 + P iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS M 1) / 24 + P iq ip * path1 R 3 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS C 1) / 48 - P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R 3 (rowS C 0) (colS P 1) / 8 - P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 16 - P iq iq * M iq ip * M iq iq *
    pathSq R 3 (rowS C 1) (colS P 1) / 16 - P iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 - P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS P 0) (colS C 1) / 8 - P iq iq * M iq ip * M iq iq *
    pathSq R 1 (rowS P 1) (colS C 1) / 16 - P iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 16 - P iq iq * M iq ip * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) / 8 - P iq iq * M iq ip * path2 R 3 1 (rowS M 1) P.toBlocks₂₂
    (colS C 1) / 8 + P iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P iq iq * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS M 1) / 48 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + P iq iq * path1 R 3 (rowS M 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS M 1) / 48 - M ip ip * M iq ip * path2 R 3 1 (rowS C 0) P.toBlocks₂₂
    (colS P 0) / 8 + M ip ip * M iq ip * path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) / 16 -
    M ip ip * M iq ip * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 0) / 8 - M ip ip * M iq ip *
    path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 + M ip ip * M iq ip * path2 R 3 3
    (rowS P 0) C.toBlocks₂₂ (colS P 0) / 16 + M ip ip * M iq ip * path2 R 3 1 (rowS P 0)
    P.toBlocks₂₂ (colS C 0) / 16 - M ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 - M ip ip * path1 R 1 (rowS P 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 0) / 8 + M ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    path1 R 3 (rowS P 0) (colS P 0) / 16 - M ip ip * path1 R 1 (rowS P 1) (colS P 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 - M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 1) / 8 + M ip iq * M iq ip * path2 R 5 3 (rowS C 1) P.toBlocks₂₂
    (colS P 0) / 24 + M ip iq * M iq ip * path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 24 +
    M ip iq * M iq ip * path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) / 24 + M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) * path1 R 3 (rowS P 1) (colS P 0) / 24 - M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 - M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS P 0) (colS C 0) / 8 + M iq ip *
    path1 R 3 (rowS C 0) (colS C 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS C 0) (colS C 0) / 8 + M iq ip *
    path1 R 3 (rowS C 0) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 + M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 3 (rowS C 0) (colS C 1) / 16 + M iq ip *
    path1 R 3 (rowS C 0) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 16 + M iq ip *
    path1 R 3 (rowS C 0) (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 24 - M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 5 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS C 0) (colS P 1) / 8 + M iq ip *
    path1 R 3 (rowS C 0) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 3 (rowS C 0) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS P 0) (colS C 1) / 8 - M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 5 (rowS M 0) (colS P 1) / 16 + M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 - M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) / 8 - M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS P 0) (colS P 0) / 8 - M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) * path1 R 5 (rowS M 0) (colS C 0) / 16 + M iq ip *
    path1 R 3 (rowS P 1) (colS P 0) * path1 R 5 (rowS M 0) (colS C 1) / 24 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 5 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 5 (rowS M 0) (colS P 1) / 16 - M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS P 1) / 8 - M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 3 (rowS M 1) (colS C 0) / 8 + M iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * path1 R 3 (rowS P 0) (colS P 0) / 32 - M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 3 (rowS M 1) (colS C 1) / 32 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 3 (rowS M 1) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 (rowS P 0) (colS M 0) / 8 - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) / 8 + M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS P 0) (colS C 1) / 8 + M iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + C ip ip * C ip iq *
    C iq ip * pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * C ip iq * P iq ip *
    pathSq R 3 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq * M iq ip *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - C ip ip * C ip iq * M iq ip *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 - C ip ip * C iq ip * C iq iq *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * C iq ip * P ip ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 - C ip ip * C iq ip * P ip iq *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 - C ip ip * C iq ip * P iq iq *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 - C ip ip * C iq ip * M iq ip *
    pathSq R 3 (rowS C 0) (colS P 1) / 8 - C ip ip * C iq ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS C 1) / 8 - C ip ip * C iq iq * P iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 32 - C ip ip * P ip ip * P iq ip *
    pathSq R 3 (rowS M 1) (colS M 1) / 24 + C ip ip * P ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * P ip ip * M iq ip *
    pathSq R 3 (rowS C 0) (colS C 0) / 8 + C ip ip * P ip ip * M iq ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * P ip ip * M iq ip *
    pathSq R 5 (rowS M 0) (colS P 0) / 8 - C ip ip * P ip ip * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C ip ip * P ip ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS M 0) / 8 + C ip ip * P ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip * P ip iq * P iq ip *
    pathSq R 3 (rowS M 1) (colS M 0) / 32 - C ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * P ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P iq ip * P iq iq *
    pathSq R 3 (rowS M 1) (colS M 1) / 48 + C ip ip * P iq ip * M ip ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 + C ip ip * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 32 - C ip ip * P iq ip * M iq ip *
    pathSq R 3 (rowS C 0) (colS C 1) / 16 - C ip ip * P iq ip * M iq ip *
    pathSq R 5 (rowS M 0) (colS P 1) / 16 - C ip ip * P iq ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS M 1) / 16 + C ip ip * P iq iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 + C ip ip * M ip ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS P 0) / 8 - C ip ip * M ip ip * M iq ip *
    pathSq R 3 (rowS P 0) (colS P 0) / 16 - C ip ip * M ip iq * M iq ip *
    pathSq R 3 (rowS P 1) (colS P 0) / 24 - C ip iq * C iq ip * C iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip iq * C iq ip * P ip ip *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 - C ip iq * C iq ip * P iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 16 - C ip iq * C iq ip * M iq ip *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 - C ip iq * C iq ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 + C ip iq * P iq ip * M ip ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * P iq ip * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 + C ip iq * P iq iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C iq ip * P ip ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 - C iq ip * P ip iq * M ip ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 + C iq ip * P ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C iq ip * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P iq iq * M ip ip *
    pathSq R 3 (rowS M 1) (colS P 1) / 8 - C iq ip * P iq iq * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 16 + C iq ip * M ip ip * M iq ip *
    pathSq R 1 (rowS P 0) (colS P 1) / 8 - C iq iq * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 32 + P ip ip * P ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 - P ip ip * P iq ip * M ip iq *
    pathSq R 3 (rowS M 1) (colS C 0) / 16 + P ip iq * P iq ip * M iq ip *
    pathSq R 3 (rowS M 1) (colS C 1) / 32 - P ip iq * P iq iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS C 0) / 8 - P iq ip * M ip iq * M iq ip *
    pathSq R 3 (rowS C 0) (colS P 0) / 16 - P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS P 0) (colS C 0) / 16) + ci ν ^ (2 : ℕ) * (M iq iq * pathW (rowS C 1) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS C 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 8 + M iq iq * pathW (rowS C 1) [R 3,
    M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS C 1) [R 3,
    P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 + M iq iq * pathW (rowS C 1) [R 3,
    P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS C 1) [R 3,
    P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 + M iq iq * pathW (rowS M 1) [R 5,
    C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS M 1) [R 5,
    P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS M 1) [R 5,
    P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + M iq iq * pathW (rowS P 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * M iq iq * pathW
    (rowS C 1) [R 3, R 3, R 3] (colS P 0) / 8 + C ip ip ^ (2 : ℕ) * M iq iq * pathW (rowS P 1) [R 1,
    R 1, R 1] (colS C 0) / 8 - C ip ip * M iq iq * pathW (rowS C 1) [R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 8 - C ip ip * M iq iq * pathW (rowS C 1) [R 3, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 8 - C ip ip * M iq iq * pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS M 1) [R 5, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 8 - C ip ip * M iq iq * pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 8 - C iq ip * M iq iq * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 - C iq ip * M iq iq * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 1) / 4 + C iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 1) / 4 + P ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS C 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5]
    (colS P 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS M 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5]
    (colS P 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS C 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 0) / 4 + P ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS C 0) / 4 + P iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS C 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5]
    (colS P 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS M 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5]
    (colS P 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS C 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 1) / 8 + P iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS C 1) / 8 - M ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS P 0) / 4 - M ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS P 0) / 4 - M ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 0) / 4 - M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 - M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 4 - M iq ip * M iq iq * pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 8 - M iq ip * M iq iq * pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 8 - M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 - M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 4 - M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 4 - M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 4 - M iq ip * M iq iq * pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 8 - M iq ip * M iq iq * pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 8 - M iq ip * M iq iq * pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) / 8 - M iq ip * M iq iq * pathW (rowS P 1) [R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 8 + M iq ip * pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 4 + M iq ip * pathW (rowS C 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 4 + M iq ip * pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS C 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + M iq ip * pathW (rowS M 0) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + M iq ip * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 4 - M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - M iq iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 + path1 R 3 (rowS C 0) (colS P 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS C 0) (colS P 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS C 0) (colS P 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) / 4 + path1 R 1 (rowS C 1) (colS C 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 1) / 4 + path1 R 3 (rowS C 1) (colS P 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS C 1) / 8 + path1 R 3 (rowS C 1) (colS P 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 1) / 8 + path1 R 3 (rowS C 1) (colS P 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS M 1) / 8 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 - path1 R 1 (rowS M 0) (colS C 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS P 0) / 4 - M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - M iq iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 - M iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 3 3 (rowS C 0)
    C.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 3 1 (rowS C 0)
    P.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 5 3 (rowS M 0)
    P.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 1 (rowS P 0)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 3 (rowS P 0)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 (-1) (rowS P 0)
    P.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 3 3 (rowS C 1)
    C.toBlocks₂₂ (colS P 0) / 8 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 3 1 (rowS C 1)
    P.toBlocks₂₂ (colS C 0) / 8 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 5 3 (rowS M 1)
    P.toBlocks₂₂ (colS P 0) / 8 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 8 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 3 (rowS P 1)
    M.toBlocks₂₂ (colS P 0) / 8 + path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 (-1) (rowS P 1)
    P.toBlocks₂₂ (colS M 0) / 8 + path1 R 3 (rowS M 1) (colS M 0) * path2 R 5 3 (rowS C 0)
    P.toBlocks₂₂ (colS P 0) / 8 + path1 R 3 (rowS M 1) (colS M 0) * path2 R 3 3 (rowS P 0)
    C.toBlocks₂₂ (colS P 0) / 8 + path1 R 3 (rowS M 1) (colS M 0) * path2 R 3 1 (rowS P 0)
    P.toBlocks₂₂ (colS C 0) / 8 + path1 R 3 (rowS M 1) (colS M 1) * path2 R 5 3 (rowS C 1)
    P.toBlocks₂₂ (colS P 0) / 12 + path1 R 3 (rowS M 1) (colS M 1) * path2 R 3 3 (rowS P 1)
    C.toBlocks₂₂ (colS P 0) / 12 + path1 R 3 (rowS M 1) (colS M 1) * path2 R 3 1 (rowS P 1)
    P.toBlocks₂₂ (colS C 0) / 12 + path1 R 3 (rowS M 1) (colS P 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) / 4 + path1 R 3 (rowS M 1) (colS P 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 1) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R (-1) (-1) (rowS P 1)
    C.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 1) (colS P 1) * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS P 0) (colS C 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS P 0) (colS C 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS P 0) (colS C 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS P 0) (colS P 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS M 0) / 8 + path1 R 3 (rowS P 0) (colS P 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS C 0) / 8 - M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - M iq iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 + path1 R 1 (rowS P 1) (colS C 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS C 1) / 8 + path1 R 1 (rowS P 1) (colS C 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS P 1) / 8 + path1 R 1 (rowS P 1) (colS C 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS M 1) / 8 + path1 R 3 (rowS P 1) (colS P 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS M 1) / 12 + path1 R 3 (rowS P 1) (colS P 0) * path2 R 3 5 (rowS M 1)
    M.toBlocks₂₂ (colS C 1) / 12 + path1 R (-1) (rowS P 1) (colS M 0) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) / 4 + path1 R (-1) (rowS P 1) (colS M 0) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 1) / 4 + C ip ip ^ (2 : ℕ) * C iq ip * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS C 1) / 4 - C ip ip * C iq ip * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3]
    (colS P 1) / 4 - C ip ip * C iq ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 1) / 4 + C ip ip ^ (2 : ℕ) * P ip ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS C 0) / 4 -
    C ip ip * P ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 - C ip ip *
    P ip ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, R 5] (colS P 0) / 4 - C ip ip * P ip ip *
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS M 0) / 4 - C ip ip * P ip ip * pathW
    (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 4 - C ip ip * P ip ip * pathW (rowS M 1)
    [R 3, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 4 - C ip ip * P ip ip * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * P iq ip * pathW (rowS M 1) [R 3,
    R 3, R 3] (colS C 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3]
    (colS C 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, R 5]
    (colS P 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS M 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3]
    (colS C 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, R 3, M.toBlocks₂₂, R 5]
    (colS P 1) / 8 - C ip ip * P iq ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS M 1) / 8 + C ip ip * M ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 0) / 4 + C ip ip * M ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 0) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS C 0) [R 3, R 3, R 3] (colS P 0) / 4 +
    C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0) [R 1, R 1, R 1] (colS C 0) / 4 + C ip ip *
    M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, R 1, R 1] (colS P 1) / 4 + C ip ip * M iq ip *
    M iq iq * pathW (rowS P 1) [R 1, R 1, R 1] (colS P 1) / 8 - C ip ip * M iq ip * pathW (rowS C 0)
    [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R 3,
    R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 5,
    P.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 5,
    R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - C ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS C 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - C ip ip * path1 R 3 (rowS M 1) (colS C 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 - C ip ip * path1 R 3 (rowS M 1) (colS M 0) *
    pathSq R 3 (rowS P 0) (colS P 0) / 8 - C ip ip * path1 R 3 (rowS M 1) (colS M 1) *
    pathSq R 3 (rowS P 1) (colS P 0) / 12 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 - C ip ip * path1 R 3 (rowS P 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS M 0) / 8 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - C ip ip * path1 R 3 (rowS P 1) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS M 1) / 12 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C ip iq * C iq ip * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip iq * C iq ip * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip iq * C iq ip * pathW (rowS M 1) [R 3,
    R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip iq * C iq ip * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * M iq ip * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS P 0) / 4 + C ip iq * M iq ip * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + C iq ip * P ip iq * M iq iq * pathW (rowS M 1) [R 3,
    R 3, R 3] (colS P 0) / 4 + C iq ip * M ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 + C iq ip * M ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + C iq iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1,
    R 1, R 1] (colS P 1) / 4 + C iq iq * M iq ip * M iq iq * pathW (rowS P 1) [R 1, R 1, R 1]
    (colS P 1) / 8 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 - P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 + P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0) [R 3,
    R 3, R 3] (colS P 0) / 4 + P ip iq * M iq ip * M iq iq * pathW (rowS C 1) [R 3, R 3, R 3]
    (colS P 0) / 8 + P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R 1, R 1, R 1] (colS C 0) / 4 +
    P ip iq * M iq ip * M iq iq * pathW (rowS P 1) [R 1, R 1, R 1] (colS C 0) / 8 - P iq ip *
    M ip iq * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 - P iq ip * M ip iq *
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 8 - P iq ip * M ip iq * pathW
    (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 8 - P iq ip * M ip iq * pathW (rowS M 1)
    [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - P iq iq * M iq ip * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - P iq iq * M iq ip * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 1) / 4 - P iq iq * M iq ip * pathW (rowS M 1) [R 3,
    R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq iq * M iq ip * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - M ip iq * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 - M iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - M iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 - M iq ip * path1 R 3 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 - M iq ip * path1 R 3 (rowS M 1) (colS C 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 - M iq ip * path1 R 3 (rowS M 1) (colS P 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 - M iq ip * path1 R 3 (rowS M 1) (colS P 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
    pathSq R 3 (rowS M 1) (colS C 0) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - M iq ip * path1 R 1 (rowS P 1) (colS P 1) *
    pathSq R 3 (rowS M 1) (colS C 1) / 8 - M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    pathSq R 3 (rowS M 1) (colS P 1) / 4 + C ip ip * C ip iq * C iq ip * pathW (rowS M 1) [R 3,
    R 3, R 3] (colS P 0) / 2 + C ip ip * P iq ip * M ip iq * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS P 0) / 4 + C ip ip * P iq iq * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 1) / 4 -
    C ip iq * P ip ip * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 + C ip iq *
    P iq iq * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 - C iq ip * P ip iq *
    M ip ip * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 4 + C iq ip * P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3] (colS P 1) / 4 + C iq iq * P iq iq * M iq ip * pathW (rowS M 1) [R 3,
    R 3, R 3] (colS P 1) / 4 + P ip ip * P ip iq * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS C 0) / 4 + P ip iq * P iq ip * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS C 1) / 8) + ci ν * (pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + pathW (rowS M 1)
    [R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1)
    [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1)
    [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip ^ (3 : ℕ) * pathW (rowS M 1) [R 3, R 3, R 3, R 3] (colS P 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 +
    C ip ip ^ (2 : ℕ) * pathW (rowS M 1) [R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, M.toBlocks₂₂, R 5, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - M iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - M iq ip * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - M iq ip * pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * pathW (rowS M 1)
    [R 3, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW (rowS M 1)
    [R 3, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * pathW (rowS M 1)
    [R 3, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1)
    [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) * pathW
    (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1)
    [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) * pathW
    (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - path1 R 3 (rowS M 0) (colS P 0) *
    pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 - path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1)
    [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) * pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS M 0) / 2 - pathSq R 3 (rowS M 1) (colS P 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂
    (colS C 0) / 2 + C ip ip * M iq ip * pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 2 + C ip ip * M iq ip * pathW (rowS M 1) [R 3, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS P 1) / 2 + C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS P 0) + C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS P 0) + C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW (rowS M 1) [R 3, R 3, R 3]
    (colS P 0) + C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS M 1) (colS P 0) / 2 +
    C ip ip * pathSq R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS M 1) (colS P 0) / 2 + C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS M 1) (colS P 0) / 2 + C iq iq * M iq ip *
    pathW (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, C.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW (rowS M 1) [R 3, R 3, R 3] (colS P 0) / 2 + M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 + M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * P ip iq *
    M iq ip * pathW (rowS M 1) [R 3, R 3, R 3, R 3] (colS P 0) - C iq iq * P ip iq * M iq ip * pathW
    (rowS M 1) [R 3, R 3, R 3, R 3] (colS P 0) / 2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1q3` is the critical row `q` of c₅(1) for its term**: `c5p1q3 ν R C P M` is
`solveR ν R 1 t iq` for the term `t = M *ᵥ resC4p3 ν R C P M` of `ModalSixthOrder.resC5p1`. -/
@[tmio T, powerlib_foundation] theorem c5p1q3_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1q3 ν R C P M = solveR ν R 1 (M *ᵥ resC4p3 ν R C P M) iq := by
  rw [c5p1q3, resC4p3, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(1) at the stable rows for the term `M *ᵥ resC4p3 ν R C P M`, dotted with a row vector `u`,
expanded** (1244 monomials): `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t` of
`ModalSixthOrder.resC5p1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS C 0` (`C_{p·}`) in `resA6x2b` and at `u = rowS M 1` (`(A₋)_{q·}`) in
`resB6x7b`. -/
def c5p1s3 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (4 : ℕ) * (-C ip ip ^ (3 : ℕ) * P iq ip * path1 R 1 u (colS M 1) / 256 +
    C iq iq ^ (3 : ℕ) * P iq ip * path1 R 1 u (colS M 1) / 256 + C ip ip ^ (2 : ℕ) * C ip iq *
    P iq ip * path1 R 1 u (colS M 0) / 128 + C ip ip ^ (2 : ℕ) * C iq ip * P ip ip *
    path1 R 1 u (colS M 1) / 128 + C ip ip ^ (2 : ℕ) * C iq ip * P ip iq *
    path1 R 1 u (colS M 0) / 16 - 3 * C ip ip * C iq ip ^ (2 : ℕ) * P ip iq *
    path1 R 1 u (colS M 1) / 64 + 7 * C ip ip ^ (2 : ℕ) * C iq ip * P iq iq *
    path1 R 1 u (colS M 1) / 128 - 3 * C ip ip * C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 1 u (colS M 1) / 256 + 3 * C ip ip ^ (2 : ℕ) * C iq iq * P iq ip *
    path1 R 1 u (colS M 1) / 256 - C ip ip * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 1) / 128 + 3 * C ip ip * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS M 1) / 256 + 7 * C ip ip * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 1) / 128 - C ip iq * C iq ip ^ (2 : ℕ) * P ip ip *
    path1 R 1 u (colS M 1) / 32 - 3 * C ip iq * C iq ip ^ (2 : ℕ) * P ip iq *
    path1 R 1 u (colS M 0) / 32 - C ip iq ^ (2 : ℕ) * C iq ip * P iq ip *
    path1 R 1 u (colS M 0) / 32 - C ip iq * C iq ip ^ (2 : ℕ) * P iq iq *
    path1 R 1 u (colS M 1) / 32 + C ip iq * C iq iq ^ (2 : ℕ) * P iq ip *
    path1 R 1 u (colS M 0) / 128 - 3 * C ip iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 0) / 64 + C ip iq * P iq ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 u (colS M 1) / 128 - 5 * C ip iq * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS M 0) / 384 - C ip iq * P iq ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 u (colS M 1) / 384 - 5 * C ip iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 0) / 64 + C iq ip * C iq iq ^ (2 : ℕ) * P ip ip *
    path1 R 1 u (colS M 1) / 128 + C iq ip * C iq iq ^ (2 : ℕ) * P ip iq *
    path1 R 1 u (colS M 0) / 16 + 3 * C iq ip ^ (2 : ℕ) * C iq iq * P ip iq *
    path1 R 1 u (colS M 1) / 64 + 7 * C iq ip * C iq iq ^ (2 : ℕ) * P iq iq *
    path1 R 1 u (colS M 1) / 128 + C iq ip * P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 u (colS M 1) / 64 + C iq ip * P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS M 0) / 24 + C iq ip * P ip ip ^ (2 : ℕ) * M iq iq *
    path1 R 1 u (colS M 1) / 192 + C iq ip * P ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 0) / 4 + 3 * C iq ip * P iq iq ^ (2 : ℕ) * M ip ip *
    path1 R 1 u (colS M 1) / 64 + C iq ip * P iq iq ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS M 0) / 96 - 5 * C iq ip * P iq iq ^ (2 : ℕ) * M iq iq *
    path1 R 1 u (colS M 1) / 192 + C iq iq * P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 1) / 128 - 3 * C iq iq * P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 u (colS M 1) / 256 - 7 * C iq iq * P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 u (colS M 1) / 128 + 3 * C ip ip * C ip iq * C iq ip * P ip ip *
    path1 R 1 u (colS M 0) / 64 + C ip ip * C ip iq * C iq ip * P iq ip *
    path1 R 1 u (colS M 1) / 64 - 3 * C ip ip * C ip iq * C iq ip * P iq iq *
    path1 R 1 u (colS M 0) / 64 - C ip ip * C ip iq * C iq iq * P iq ip *
    path1 R 1 u (colS M 0) / 64 - C ip ip * C iq ip * C iq iq * P ip ip *
    path1 R 1 u (colS M 1) / 64 - C ip ip * C iq ip * C iq iq * P ip iq *
    path1 R 1 u (colS M 0) / 8 - 7 * C ip ip * C iq ip * C iq iq * P iq iq *
    path1 R 1 u (colS M 1) / 64 + 5 * C ip ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 u (colS M 0) / 576 - 5 * C ip ip * P ip ip * P iq ip * M iq iq *
    path1 R 1 u (colS M 1) / 576 - 3 * C ip ip * P ip ip * P iq iq * M iq ip *
    path1 R 1 u (colS M 1) / 64 + 7 * C ip ip * P ip iq * P iq ip * M ip ip *
    path1 R 1 u (colS M 0) / 128 - C ip ip * P ip iq * P iq ip * M iq ip *
    path1 R 1 u (colS M 1) / 64 - 3 * C ip ip * P ip iq * P iq ip * M iq iq *
    path1 R 1 u (colS M 0) / 64 + 3 * C ip ip * P iq ip * P iq iq * M ip ip *
    path1 R 1 u (colS M 1) / 64 - 5 * C ip ip * P iq ip * P iq iq * M ip iq *
    path1 R 1 u (colS M 0) / 576 - 11 * C ip ip * P iq ip * P iq iq * M iq iq *
    path1 R 1 u (colS M 1) / 288 - 3 * C ip iq * C iq ip * C iq iq * P ip ip *
    path1 R 1 u (colS M 0) / 64 - C ip iq * C iq ip * C iq iq * P iq ip *
    path1 R 1 u (colS M 1) / 64 + 3 * C ip iq * C iq ip * C iq iq * P iq iq *
    path1 R 1 u (colS M 0) / 64 + 11 * C ip iq * P ip ip * P iq ip * M ip ip *
    path1 R 1 u (colS M 0) / 192 + C ip iq * P ip ip * P iq ip * M iq ip *
    path1 R 1 u (colS M 1) / 192 - C ip iq * P ip ip * P iq ip * M iq iq *
    path1 R 1 u (colS M 0) / 48 + 5 * C ip iq * P ip ip * P iq iq * M iq ip *
    path1 R 1 u (colS M 0) / 32 + 5 * C ip iq * P ip iq * P iq ip * M iq ip *
    path1 R 1 u (colS M 0) / 32 - 5 * C ip iq * P iq ip * P iq iq * M ip ip *
    path1 R 1 u (colS M 0) / 192 + 11 * C ip iq * P iq ip * P iq iq * M iq ip *
    path1 R 1 u (colS M 1) / 192 + C ip iq * P iq ip * P iq iq * M iq iq *
    path1 R 1 u (colS M 0) / 48 - 5 * C iq ip * P ip ip * P ip iq * M ip ip *
    path1 R 1 u (colS M 0) / 64 + 7 * C iq ip * P ip ip * P ip iq * M iq ip *
    path1 R 1 u (colS M 1) / 64 + 3 * C iq ip * P ip ip * P ip iq * M iq iq *
    path1 R 1 u (colS M 0) / 32 - C iq ip * P ip ip * P iq ip * M ip iq *
    path1 R 1 u (colS M 1) / 192 - C iq ip * P ip ip * P iq iq * M ip iq *
    path1 R 1 u (colS M 0) / 48 + C iq ip * P ip ip * P iq iq * M iq iq *
    path1 R 1 u (colS M 1) / 48 - 3 * C iq ip * P ip iq * P iq ip * M ip ip *
    path1 R 1 u (colS M 1) / 64 - 19 * C iq ip * P ip iq * P iq ip * M ip iq *
    path1 R 1 u (colS M 0) / 192 + 7 * C iq ip * P ip iq * P iq ip * M iq iq *
    path1 R 1 u (colS M 1) / 192 + 9 * C iq ip * P ip iq * P iq iq * M ip ip *
    path1 R 1 u (colS M 0) / 64 + C iq ip * P ip iq * P iq iq * M iq ip *
    path1 R 1 u (colS M 1) / 64 - 3 * C iq ip * P ip iq * P iq iq * M iq iq *
    path1 R 1 u (colS M 0) / 32 - 11 * C iq ip * P iq ip * P iq iq * M ip iq *
    path1 R 1 u (colS M 1) / 192 - 5 * C iq iq * P ip ip * P iq ip * M ip iq *
    path1 R 1 u (colS M 0) / 576 + 5 * C iq iq * P ip ip * P iq ip * M iq iq *
    path1 R 1 u (colS M 1) / 576 + 3 * C iq iq * P ip ip * P iq iq * M iq ip *
    path1 R 1 u (colS M 1) / 64 - 7 * C iq iq * P ip iq * P iq ip * M ip ip *
    path1 R 1 u (colS M 0) / 128 + C iq iq * P ip iq * P iq ip * M iq ip *
    path1 R 1 u (colS M 1) / 64 + 3 * C iq iq * P ip iq * P iq ip * M iq iq *
    path1 R 1 u (colS M 0) / 64 - 3 * C iq iq * P iq ip * P iq iq * M ip ip *
    path1 R 1 u (colS M 1) / 64 + 5 * C iq iq * P iq ip * P iq iq * M ip iq *
    path1 R 1 u (colS M 0) / 576 + 11 * C iq iq * P iq ip * P iq iq * M iq iq *
    path1 R 1 u (colS M 1) / 288) + ci ν ^ (3 : ℕ) * (C ip ip ^ (2 : ℕ) * C iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + C ip ip ^ (2 : ℕ) * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 64 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + C ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 64 - C ip iq * C iq ip ^ (2 : ℕ) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + C ip iq * P iq ip ^ (2 : ℕ) *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 48 + C iq ip * C iq iq ^ (2 : ℕ) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + C iq ip * P ip ip ^ (2 : ℕ) *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 48 + C iq ip ^ (2 : ℕ) * P ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + C iq ip * P iq iq ^ (2 : ℕ) *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 48 + C iq ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + C iq ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 1) / 16 + C iq iq ^ (2 : ℕ) * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 64 + C iq iq ^ (2 : ℕ) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + C iq iq ^ (2 : ℕ) * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 64 + P ip ip ^ (2 : ℕ) * M ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 - P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS M 0) * path1 R 1 u (colS M 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS M 0) / 16 + P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS M 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS M 0) / 32 + P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS M 0) / 8 - P ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS C 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS C 0) / 16 + P ip ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS C 0) / 32 - P iq ip ^ (2 : ℕ) * M ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 64 - P iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS M 1) * path1 R 1 u (colS M 1) / 64 - P iq ip ^ (2 : ℕ) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS C 1) / 64 - 3 * P iq iq ^ (2 : ℕ) *
    M iq ip * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 - 3 * P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS M 1) / 32 - 3 * P iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS M 1) / 32 - C ip ip * C ip iq * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 32 - C ip ip * C ip iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip ip * C ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 0) / 32 - C ip ip * C iq ip * C iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - C ip ip * C iq ip * P ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 - C ip ip * C iq ip * P ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 - 3 * C ip ip * C iq ip * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 - C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 32 - C ip ip * C iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 8 - 3 * C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - C ip ip * C iq ip * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 0) / 8 - C ip ip * C iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 - 3 * C ip ip * C iq ip * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 32 - C ip ip * C iq iq * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 - C ip ip * C iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip ip * C iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 - C ip ip * P ip ip * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 72 - C ip ip * P ip ip * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 - C ip ip * P ip ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 0) / 32 - C ip ip * P ip ip * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS M 1) (colS P 0) / 32 - C ip ip * P ip ip * path1 R 1 (rowS P 1) (colS M 0) *
    path1 R 1 u (colS M 1) / 32 - C ip ip * P ip iq * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 64 - C ip ip * P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 - C ip ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 0) / 8 - 5 * C ip ip * P iq ip *
    P iq iq * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 288 + C ip ip * P iq ip * M ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 - 3 * C ip ip * P iq ip * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 32 + C ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 - C ip ip * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) / 32 - C ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 1) / 32 + C ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 - C ip ip * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 32 - C ip ip * P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) / 32 - C ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 + C ip ip * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 - C ip ip * P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 32 + C ip ip * P iq iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 - 3 * C ip ip * P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 1) / 32 - 3 * C ip ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 32 - 3 * C ip ip * P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 32 + C ip ip * M ip ip *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 32 - C ip ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 72 - C ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 8 - C ip ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 64 + C ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS M 1) / 64 - 5 * C ip ip * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 288 - C ip iq * C iq ip * P ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 16 + C ip iq * C iq ip * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 16 - C ip iq * C iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C ip iq * C iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 1) (colS P 1) / 16 - C ip iq * C iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 0) / 16 + C ip iq * C iq ip * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 0) / 16 + C ip iq * C iq iq * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 32 + C ip iq * C iq iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip iq * C iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 0) / 32 + 5 * C ip iq * P ip ip * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 96 - C ip iq * P ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 + C ip iq * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS C 0) / 16 - C ip iq * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 1) (colS P 0) / 16 + C ip iq * P ip ip *
    path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS M 0) / 16 - C ip iq * P ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 0) / 8 + C ip iq * P iq ip * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 96 + C ip iq * P iq ip * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 16 - 3 * C ip iq * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 0) / 32 + C ip iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 0) / 16 - C ip iq * P iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 1) / 32 + C ip iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 0) / 32 + C ip iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS C 1) / 32 - 3 * C ip iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 32 + C ip iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 0) / 16 + C ip iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 1) (colS P 1) / 32 + C ip iq * P iq ip *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) / 16 - 3 * C ip iq * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) / 32 + C ip iq * P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 0) / 32 - C ip iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 0) / 32 + C ip iq * P iq ip *
    path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 32 - C ip iq * P iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 32 + C ip iq * P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 0) / 16 + C ip iq * P iq iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 0) / 16 - C ip iq * M ip ip *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 0) / 16 + C ip iq * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 48 + C ip iq * M iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 32 - 3 * C ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS M 0) / 32 - C ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 32 + C ip iq * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 96 + C ip iq * M iq iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 48 + C iq ip * C iq iq * P ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 + C iq ip * C iq iq * P ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + 3 * C iq ip * C iq iq * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 + C iq ip * C iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + C iq ip * C iq iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 8 + 3 * C iq ip * C iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 32 + C iq ip * C iq iq * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 0) / 8 + C iq ip * C iq iq * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 + 3 * C iq ip * C iq iq * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 32 + 3 * C iq ip * P ip ip * P ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 32 + C iq ip * P ip ip * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 48 + C iq ip * P ip ip * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 16 - 3 * C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 - C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS C 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * P ip ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 0) (colS C 0) / 16 + C iq ip * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) / 16 + C iq ip * P ip ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 1) / 32 - 3 * C iq ip * P ip ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 - C iq ip * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS P 1) / 8 + C iq ip * P ip ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 0) (colS P 0) / 16 + C iq ip * P ip ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 16 + C iq ip * P ip ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) / 16 - C iq ip * P ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * P ip ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 + C iq ip * P ip ip *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) / 16 - 3 * C iq ip * P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 + C iq ip * P ip ip *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 32 + 5 * C iq ip * P ip iq *
    P iq ip * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 96 + C iq ip * P ip iq * P iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 32 + C iq ip * P ip iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - C iq ip * P ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 0) / 4 + C iq ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 0) / 8 + C iq ip * P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 1) / 16 + C iq ip * P ip iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * P ip iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 0) / 16 - C iq ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 + C iq ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 0) / 8 + C iq ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS P 1) / 8 + C iq ip * P ip iq *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) / 8 - C iq ip * P ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) / 4 + C iq ip * P ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * P ip iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 16 + C iq ip * P ip iq *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 0) / 16 + C iq ip * P ip iq *
    path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 16 + C iq ip * P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 16 - 3 * C iq ip * P iq ip *
    M ip iq * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 16 - C iq ip * P iq ip *
    path1 R 1 (rowS C 0) (colS C 1) * path1 R 1 u (colS M 1) / 32 + C iq ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 0) (colS C 1) / 32 - C iq ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 1) / 32 + C iq ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 0) (colS P 1) / 32 + C iq ip * P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 1) / 32 - C iq ip * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * path1 R 1 u (colS M 1) / 32 + C iq ip * P iq iq * M ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 - C iq ip * P iq iq * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 16 - 3 * C iq ip * P iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 + C iq ip * P iq iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) / 16 + C iq ip * P iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * path1 R 1 u (colS M 1) / 16 + C iq ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 1) / 32 - 3 * C iq ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 + C iq ip * P iq iq *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 16 + C iq ip * P iq iq *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) / 16 + C iq ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 1) / 16 + C iq ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 - 3 * C iq ip * P iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 + C iq ip * P iq iq *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 32 + C iq ip * P iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 16 + C iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 0) (colS P 1) / 16 - C iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS P 0) * path1 R 1 u (colS M 1) / 16 + C iq ip * M ip ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 32 + C iq ip * M ip ip *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS M 1) / 32 - C iq ip * M ip iq *
    path1 R 1 (rowS P 0) (colS P 0) * path1 R 1 u (colS M 0) / 8 + C iq ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 48 + C iq ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS P 1) / 24 - C iq ip * M ip iq *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 16 + C iq ip * M ip iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 48 - 3 * C iq ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 1) / 32 + C iq ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS P 1) / 32 - C iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 8 + C iq ip * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 96 - C iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS M 1) / 32 + C iq ip * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 1) / 48 + C iq iq * P ip ip * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 72 + C iq iq * P ip ip * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + C iq iq * P ip ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 0) / 32 + C iq iq * P ip ip * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS M 1) (colS P 0) / 32 + C iq iq * P ip ip * path1 R 1 (rowS P 1) (colS M 0) *
    path1 R 1 u (colS M 1) / 32 + C iq iq * P ip iq * P iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 64 + C iq iq * P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 + C iq iq * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C iq iq * P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 0) / 8 + 5 * C iq iq * P iq ip *
    P iq iq * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 288 - C iq iq * P iq ip * M ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + 3 * C iq iq * P iq ip * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 32 - C iq iq * P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 + C iq iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) / 32 + C iq iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 1) / 32 - C iq iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 32 + C iq iq * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 32 + C iq iq * P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) / 32 + C iq iq * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 32 - C iq iq * P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 + C iq iq * P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 32 - C iq iq * P iq iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + 3 * C iq iq * P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 1) / 32 + 3 * C iq iq * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 32 + 3 * C iq iq * P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 32 - C iq iq * M ip ip *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 32 + C iq iq * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS P 0) / 72 + C iq iq * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 8 + C iq iq * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS P 0) / 64 - C iq iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path1 R 1 u (colS M 1) / 64 + 5 * C iq iq * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) / 288 + P ip ip * P ip iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip * P ip iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS M 0) / 8 + P ip ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS M 0) / 8 + P ip ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 + P ip ip * P ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 1) (colS C 0) / 8 - P ip ip * P iq ip * M ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 48 + P ip ip * P iq ip * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 48 - P ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 - P ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * path1 R 1 u (colS M 0) / 16 + P ip ip * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS M 1) / 24 + P ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 u (colS M 1) / 32 + P ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS M 1) / 48 + P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 - P ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS C 0) / 32 - P ip ip * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS C 1) / 16 + P ip ip * P iq ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS C 1) / 24 + P ip ip * P iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS C 1) / 48 + P ip ip * P iq iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P ip ip * P iq iq *
    path1 R 1 (rowS C 1) (colS M 0) * path1 R 1 u (colS M 1) / 16 + P ip ip * P iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS C 0) / 16 + P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) * path1 R 1 u (colS M 0) / 8 - P ip ip * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 16 + P ip ip * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS C 0) (colS P 0) / 16 - P ip ip * M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) / 16 + P ip ip * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 0) (colS C 0) / 16 + P ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 16 + P ip ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 5 (rowS C 1) (colS P 0) / 24 - P ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) / 16 + P ip ip * M ip iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS P 1) (colS C 0) / 24 + P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 u (colS M 0) / 8 + P ip ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 0) (colS P 0) / 32 + P ip ip * M iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 1) / 8 + P ip ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS C 0) (colS P 0) / 32 + P ip ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS P 1) / 16 + P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 1 u (colS M 0) / 8 + P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * path1 R 1 u (colS M 0) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 1) / 32 + P ip ip * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 0) (colS C 0) / 32 + P ip ip * M iq ip *
    path1 R 1 (rowS P 1) (colS C 1) * path1 R 1 u (colS M 1) / 16 + P ip ip * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS C 1) (colS P 0) / 48 + P ip ip * M iq iq *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS C 0) / 48 - 3 * P ip iq * P iq ip *
    M ip ip * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 32 + P ip iq * P iq ip * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 32 + P ip iq * P iq ip * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 16 + P ip iq * P iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS M 0) / 32 - P ip iq * P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 u (colS M 0) / 8 + P ip iq * P iq ip * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 u (colS M 0) / 16 + P ip iq * P iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS M 0) / 64 + P ip iq * P iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 u (colS M 1) / 64 - P ip iq * P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS M 0) / 8 + P ip iq * P iq ip * path1 R 1 u (colS M 0) *
    path1 R 5 (rowS M 0) (colS C 0) / 32 + P ip iq * P iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 64 + P ip iq * P iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS M 1) (colS C 1) / 16 + P ip iq * P iq ip * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS M 1) (colS C 0) / 64 - P ip iq * P iq iq * M iq ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 - P ip iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS M 0) / 4 - P ip iq * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS M 0) / 4 - P ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path1 R 1 u (colS M 0) / 8 + P ip iq * M ip ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 32 + P ip iq * M ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) / 32 - P ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 + P ip iq * M iq ip *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 4 - P ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 u (colS M 0) / 4 + P ip iq * M iq ip *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 32 + P ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 u (colS M 0) / 4 + P ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 1) / 32 + P ip iq * M iq iq *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 16 + P ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) / 16 - P iq ip * P iq iq * M ip ip *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip * P iq iq * M ip iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 48 + P iq ip * P iq iq * M iq iq *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 24 + P iq ip * P iq iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS M 1) / 48 - P iq ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 u (colS M 1) / 16 + P iq ip * P iq iq * path1 R 1 (rowS C 1) (colS M 1) *
    path1 R 1 u (colS M 1) / 32 + P iq ip * P iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS M 1) / 96 - P iq ip * P iq iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 16 + P iq ip * P iq iq * path1 R 1 u (colS M 0) *
    path1 R 5 (rowS M 0) (colS C 1) / 48 + P iq ip * P iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + P iq ip * P iq iq * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS M 1) (colS C 1) / 96 + P iq ip * M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    path1 R 1 u (colS M 1) / 32 - P iq ip * M ip ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 32 - P iq ip * M ip ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 8 + P iq ip * M ip ip * path1 R 1 u (colS M 0) *
    path1 R 5 (rowS C 0) (colS P 1) / 32 - P iq ip * M ip ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 16 - P iq ip * M ip ip * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 0) / 8 + P iq ip * M ip ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS P 0) (colS C 1) / 32 - P iq ip * M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 + P iq ip * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 - P iq ip * M ip ip * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 16 - P iq ip * M ip iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 48 - P iq ip * M ip iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + P iq ip * M ip iq * path1 R 1 u (colS M 0) *
    path1 R 5 (rowS C 1) (colS P 1) / 48 - P iq ip * M ip iq * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 0) / 48 + P iq ip * M ip iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS P 1) (colS C 1) / 48 - P iq ip * M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 32 + P iq ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
    path1 R 1 u (colS M 1) / 64 + P iq ip * M iq ip * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS C 0) (colS P 1) / 64 + P iq ip * M iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS P 0) (colS C 1) / 64 + P iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 1) / 64 + P iq ip * M iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 48 + P iq ip * M iq iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 16 + P iq ip * M iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 32 + P iq ip * M iq iq * path1 R 1 u (colS M 1) *
    path1 R 5 (rowS C 1) (colS P 1) / 96 + P iq ip * M iq iq * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 0) / 16 + P iq ip * M iq iq * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 48 + P iq ip * M iq iq * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 32 + P iq ip * M iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS P 1) (colS C 1) / 96 - P iq iq * M ip ip * path1 R 1 (rowS C 1) (colS P 0) *
    path1 R 1 u (colS M 1) / 16 - P iq iq * M ip ip * path1 R (-1) (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 16 + P iq iq * M ip iq * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 1) (colS P 0) / 48 + P iq iq * M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 0) / 48 + P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - P iq iq * M iq ip * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 4 - 3 * P iq iq * M iq ip * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R 1 u (colS M 1) / 32 - 3 * P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 32 - P iq iq * M iq ip * path1 R 1 (rowS P 0) (colS C 1) *
    path1 R 1 u (colS M 0) / 4 + P iq iq * M iq ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) / 16 - 3 * P iq iq * M iq ip * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 32 - 3 * P iq iq * M iq ip * path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 32 + P iq iq * M iq iq * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 24 + P iq iq * M iq iq * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 24) + ci ν ^ (2 : ℕ) * (P ip ip ^ (2 : ℕ) * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 0) / 8 + P ip ip ^ (2 : ℕ) * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 0) / 8 + C ip ip ^ (2 : ℕ) * C iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * P ip ip ^ (2 : ℕ) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 16 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 16 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 16 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 16 - C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - C ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 +
    C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) * pathSq R 3 (rowS C 1) (colS P 0) / 16 +
    C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) * pathSq R 1 (rowS P 1) (colS C 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 - C ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 - C ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - C ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 - C ip ip *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 36 - C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - C ip iq *
    C iq ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 + C ip iq * P iq ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 8 + C ip iq * P iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 8 + C ip iq * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 8 - C ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + C ip iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 24 + C iq ip *
    C iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 + C iq ip *
    C iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip *
    P ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 8 + C iq ip *
    P ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 8 + C iq ip *
    P ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 8 + C iq ip *
    P ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 4 + C iq ip *
    P ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 4 + C iq ip *
    P ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 4 + C iq ip *
    P iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 8 + C iq ip *
    P iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 8 + C iq ip *
    P iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 8 - C iq ip *
    M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 4 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    path1 R 3 (rowS C 0) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 3 (rowS C 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 - C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 4 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 + C iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 + C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    path1 R 1 (rowS P 0) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + C iq ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 24 + C iq ip *
    path1 R 3 (rowS P 0) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 8 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq ip *
    path1 R 1 (rowS P 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + C iq ip *
    path1 R 3 (rowS P 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 12 + C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq iq *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 16 + C iq iq *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 16 + C iq iq *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 16 + C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 16 + C iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 + C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + C iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + C iq iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 36 + C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + P ip ip *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 1) / 12 + P ip ip *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 1) / 12 + P ip ip *
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 + P ip ip *
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 - P ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 3 (rowS C 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R 5 (rowS C 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + P ip ip *
    path1 R 3 (rowS C 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + P ip ip *
    path1 R 5 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 12 - P ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 5 (rowS M 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 5 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 + P ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 - P ip ip *
    path1 R 1 u (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 5 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 5 5 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + P ip ip *
    path1 R 5 (rowS M 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + P ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 8 + P ip ip *
    path1 R 1 (rowS P 0) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 3 (rowS P 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 8 - P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip ip *
    path1 R 1 (rowS P 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + P ip ip *
    path1 R 3 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 12 + P ip iq *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 0) / 16 + P ip iq *
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 0) / 16 + P ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 16 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 4 + P ip iq *
    path1 R 1 u (colS M 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 4 + P ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 16 + P ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
    P iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 1) / 24 + P iq ip *
    P iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 1) / 24 - P iq ip *
    M ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq ip *
    M ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 -
    P iq ip ^ (2 : ℕ) * M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 16 + P iq ip *
    M iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 8 + P iq ip *
    M iq iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 8 - P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 3 (rowS C 0) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 12 + P iq ip *
    path1 R 5 (rowS C 0) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 16 - P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R 3 (rowS C 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 5 (rowS C 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 24 - P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - P iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 5 (rowS M 0) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 5 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 5 5 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + P iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 5 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS M 1) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 5 5 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS C 1) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 16 - P iq ip *
    path1 R 1 u (colS M 1) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS M 1) / 16 + P iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + P iq ip *
    path1 R 5 (rowS M 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 12 + P iq ip *
    path1 R 1 (rowS P 0) (colS M 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 + P iq ip *
    path1 R 3 (rowS P 0) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 16 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 1 (rowS P 1) (colS M 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 + P iq ip *
    path1 R 3 (rowS P 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 24 -
    P iq iq ^ (2 : ℕ) * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 8 - P iq iq *
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 4 - P iq iq *
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 4 + P iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + P iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 24 - P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + P iq iq *
    path1 R 1 u (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 8 + P iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 + P iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 24 + P iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 - M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - M ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 0) / 4 + M ip ip *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) / 8 - M ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 0) / 4 - M ip ip *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) / 8 + M ip ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) / 8 - M ip ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 0) / 8 - M ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 8 - M ip ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 0) / 8 - M ip ip *
    path1 R 1 (rowS P 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + M ip ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 8 - M ip ip *
    path1 R 1 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 8 - M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + M ip iq *
    path1 R 1 u (colS M 0) * path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) / 12 + M ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 12 + M ip iq *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) / 12 + M ip iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 12 + M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS M 0) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS M 0) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS C 1) / 4 + M iq ip *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) / 16 - M iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS P 1) / 16 + M iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) / 16 + M iq ip *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) / 16 - M iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS P 1) / 16 - M iq ip *
    path1 R 1 u (colS M 1) * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS C 1) / 16 + M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 - M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 4 + M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 - M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 16 - M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 4 + M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + M iq iq *
    path1 R 1 u (colS M 1) * path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) / 24 + M iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 24 + M iq iq *
    path1 R 1 u (colS M 1) * path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) / 24 + M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 8 + M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 24 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 4 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) / 4 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 1) / 16 + path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS C 0) * path1 R 3 (rowS C 0) (colS P 0) / 4 +
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 0) / 4 +
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 8 +
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS C 1) / 8 +
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 8 +
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 12 + path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS C 1) (colS C 0) / 8 - path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 + path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 5 (rowS M 0) (colS P 0) / 4 +
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 4 + path1 R 1 u (colS M 1) * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 5 (rowS M 1) (colS P 0) / 8 + path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 1) / 4 + path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 0) (colS P 1) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 0) *
    path1 R 1 u (colS M 0) / 4 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 8 + path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS P 1) / 8 + path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 1 u (colS M 0) / 4 + path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS P 1) (colS C 1) * path1 R 1 u (colS M 1) / 8 + path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS C 0) / 8 + path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 +
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS C 1) / 16 + path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) / 16 +
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 24 - path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 0) (colS P 0) / 16 +
    path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) * path1 R 5 (rowS M 0) (colS P 1) / 8 +
    path1 R 1 (rowS P 0) (colS M 1) * path1 R 1 u (colS M 0) * path1 R 3 (rowS C 1) (colS P 0) / 8 +
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 5 (rowS M 1) (colS P 1) / 16 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 +
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 + path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 1) / 8 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 4 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS P 1) (colS P 1) *
    path1 R 1 u (colS M 1) / 16 - path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS P 0) (colS P 0) * path1 R 1 u (colS M 0) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS P 1) (colS P 0) * path1 R 1 u (colS M 1) / 8 - path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 4 - path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 16 + path1 R 1 u (colS M 0) *
    path1 R 3 (rowS P 0) (colS P 0) * path1 R 5 (rowS M 0) (colS C 0) / 8 + path1 R 1 u (colS M 0) *
    path1 R 3 (rowS P 1) (colS P 0) * path1 R 5 (rowS M 0) (colS C 1) / 12 +
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 0) / 4 +
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) * path1 R 5 (rowS M 0) (colS P 1) / 8 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 0) (colS P 1) * path1 R 1 u (colS M 0) / 4 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS P 1) (colS P 1) *
    path1 R 1 u (colS M 1) / 16 + path1 R 1 (rowS P 0) (colS C 1) * path1 R 1 u (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 4 + path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 0) / 4 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 1) * path1 R 1 u (colS M 0) / 4 + path1 R 1 (rowS P 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) * path1 R 1 u (colS M 0) / 8 + path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + path1 R 1 u (colS M 1) *
    path1 R 3 (rowS P 0) (colS P 0) * path1 R 5 (rowS M 1) (colS C 0) / 16 +
    path1 R 1 u (colS M 1) * path1 R 3 (rowS P 1) (colS P 0) *
    path1 R 5 (rowS M 1) (colS C 1) / 24 + path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 0) / 8 + path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) * path1 R 5 (rowS M 1) (colS P 1) / 16 +
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 1 (rowS P 1) (colS M 0) * path1 R 1 u (colS M 1) / 8 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 u (colS M 1) / 16 + path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 1 (rowS P 1) (colS M 1) * path1 R 1 u (colS M 1) / 16 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS P 1) (colS C 1) *
    path1 R 1 u (colS M 1) / 8 + C ip ip * C ip iq * C iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 4 - C ip ip * C ip iq * P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS C 0) / 8 - C ip ip * C ip iq * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - C ip ip * C ip iq * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 - C ip ip * C iq ip * C iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C ip ip * C iq ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 8 - C ip ip * C iq ip * P ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 - C ip ip * C iq ip * P iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 8 - C ip ip * C iq ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 1) / 4 - C ip ip * C iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 1) / 4 - C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 - C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 1) / 8 - C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 - C ip ip * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 1) / 8 - C ip ip * C iq iq * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 16 - C ip ip * C iq iq * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - C ip ip * C iq iq * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 - C ip ip * P ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS M 1) / 12 - C ip ip * P ip ip * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 + C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS C 0) / 4 + C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 4 - C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R 5 (rowS M 0) (colS P 0) / 4 - C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS M 0) / 4 + C ip ip * P ip ip * path1 R 1 u (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip * P ip ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS C 0) / 8 - C ip ip * P ip ip * path1 R 1 u (colS M 1) *
    pathSq R 5 (rowS M 1) (colS P 0) / 8 - C ip ip * P ip ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS M 0) / 8 - C ip ip * P ip iq * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS M 0) / 16 - C ip ip * P ip iq * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * P ip iq * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * P ip iq * path1 R 1 u (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * P iq ip * P iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS M 1) / 24 + C ip ip * P iq ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 + C ip ip * P iq ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 16 - C ip ip * P iq ip * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 8 - C ip ip * P iq ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS C 1) / 8 - C ip ip * P iq ip * path1 R 1 u (colS M 0) *
    pathSq R 5 (rowS M 0) (colS P 1) / 8 - C ip ip * P iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS M 1) / 8 + C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS C 0) (colS C 0) / 16 - C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS C 1) / 16 + C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R 5 (rowS M 1) (colS P 1) / 16 + C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 16 - C ip ip * P iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS M 1) / 16 + C ip ip * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C ip ip * P iq iq * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * P iq iq * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * P iq iq * path1 R 1 u (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * M ip ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 0) / 4 - C ip ip * M ip ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS P 0) (colS P 0) / 8 + C ip ip * M ip ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 0) / 8 - C ip ip * M ip iq * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS P 1) (colS P 0) / 12 - C ip ip * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS P 0) (colS P 0) / 16 + C ip ip * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 - C ip ip * M iq iq * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS P 1) (colS P 0) / 24 - C ip iq * C iq ip * C iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip iq * C iq ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 - C ip iq * C iq ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 8 - C ip iq * C iq ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - C ip iq * C iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - C ip iq * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 8 - C ip iq * C iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 8 + C ip iq * P iq ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 + C ip iq * P iq ip * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C ip iq * P iq ip * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 + C ip iq * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 + C ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 0) / 4 - C ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 + C ip iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 0) / 8 + C iq ip * P ip ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 - C iq ip * P ip iq * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 + C iq ip * P ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C iq ip * P iq ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 8 + C iq ip * P iq iq * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 - C iq ip * P iq iq * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 8 - C iq ip * P iq iq * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 4 + C iq ip * M ip ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 + C iq ip * M ip ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 - C iq ip * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 0) (colS P 1) / 8 - C iq ip * M iq iq * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 - C iq ip * M iq iq * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 8 - C iq iq * P iq ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 16 + C iq iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS P 1) / 4 + P ip ip * P ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 - P ip ip * P iq ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 0) / 8 + P ip ip * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 4 + P ip ip * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 + P ip iq * P iq ip * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 16 - P ip iq * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 4 - P ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS C 1) (colS P 1) / 4 + P ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 4 - P ip iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 4 + P ip iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 + P ip iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 - P iq ip * M ip iq * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 - P iq ip * M ip iq * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 - P iq ip * M ip iq * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - P iq ip * M ip iq * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 + P iq ip * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS C 0) (colS P 1) / 16 + P iq ip * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 16 - P iq iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 3 (rowS C 0) (colS P 1) / 4 - P iq iq * M iq ip * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 1) / 4 - P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 - P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 3 (rowS C 1) (colS P 1) / 8 - P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 1) / 8 - P iq iq * M iq ip * path1 R 1 u (colS M 1) *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8) + ci ν * (C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 1) / 2 + C iq ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 +
    C iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 1) / 2 + C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 1) / 2 + P ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 2 + P ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 + P ip ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 +
    P ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5]
    (colS P 0) / 2 + P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS C 0) / 2 + P ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 + P iq ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 +
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5]
    (colS P 1) / 4 + P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 + P iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5] (colS P 1) / 4 + P iq ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS C 1) / 4 + P iq ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 +
    P iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS C 1) / 4 - M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 +
    path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS C 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS P 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 +
    path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5]
    (colS P 1) / 4 + path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS M 0) *
    pathW (rowS C 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 +
    path1 R 1 u (colS M 0) * pathW (rowS C 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS C 0) [R 3,
    P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS C 0)
    [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R 1 u (colS M 0) * pathW (rowS M 0) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS M 0) [R 5,
    P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS M 0)
    [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS M 0) *
    pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 +
    path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 + path1 R 1 u (colS M 0) * pathW (rowS P 0)
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 + path1 R 1 u (colS M 1) * pathW (rowS C 1) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS C 1)
    [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + path1 R 1 u (colS M 1) * pathW
    (rowS C 1) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 + path1 R 1 u (colS M 1) *
    pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 +
    path1 R 1 u (colS M 1) * pathW (rowS C 1) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS C 1) [R 3,
    P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + path1 R 1 u (colS M 1) * pathW
    (rowS M 1) [R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 + path1 R 1 u (colS M 1) *
    pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 +
    path1 R 1 u (colS M 1) * pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS P 1)
    [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 +
    path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + path1 R 1 u (colS M 1) * pathW (rowS P 1)
    [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + path1 R 1 u (colS M 1) *
    pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 +
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 1) / 2 + path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 + path1 R 1 (rowS P 0) (colS C 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 2 + path1 R 1 (rowS P 0) (colS C 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 +
    path1 R 1 (rowS P 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS M 0) / 2 + path1 R 3 (rowS P 0) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 0) / 4 + path1 R 3 (rowS P 0) (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 0) / 4 + path1 R 1 (rowS P 1) (colS C 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 +
    path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5]
    (colS P 1) / 4 + path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 + path1 R 3 (rowS P 1) (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS M 1) / 6 + path1 R 3 (rowS P 1) (colS P 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5] (colS C 1) / 6 +
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3]
    (colS P 1) / 2 + path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS C 0) *
    path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS C 0) *
    path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS M 0) *
    path2 R 5 3 (rowS C 0) P.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 + path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 + path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂
    (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS C 1) *
    path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 3 u M.toBlocks₂₂ (colS C 1) *
    path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 + path2 R 1 3 u M.toBlocks₂₂ (colS M 1) *
    path2 R 5 3 (rowS C 1) P.toBlocks₂₂ (colS P 0) / 6 + path2 R 1 3 u M.toBlocks₂₂ (colS C 0) *
    path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 1 (rowS P 0) C.toBlocks₂₂
    (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 + path2 R 1 3 (rowS P 0) M.toBlocks₂₂
    (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 + path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂
    (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS C 1) *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 1 (rowS P 1) C.toBlocks₂₂
    (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 + path2 R 1 3 (rowS P 1) M.toBlocks₂₂
    (colS P 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 + path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂
    (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 + path2 R 1 3 u M.toBlocks₂₂ (colS M 0) *
    path2 R 3 3 (rowS P 0) C.toBlocks₂₂ (colS P 0) / 4 + path2 R 1 3 u M.toBlocks₂₂ (colS M 0) *
    path2 R 3 1 (rowS P 0) P.toBlocks₂₂ (colS C 0) / 4 + path2 R 1 3 u M.toBlocks₂₂ (colS M 1) *
    path2 R 3 3 (rowS P 1) C.toBlocks₂₂ (colS P 0) / 6 + path2 R 1 3 u M.toBlocks₂₂ (colS M 1) *
    path2 R 3 1 (rowS P 1) P.toBlocks₂₂ (colS C 0) / 6 + path2 R 1 3 u M.toBlocks₂₂ (colS P 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + path2 R 1 3 u M.toBlocks₂₂ (colS P 1) *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂
    (colS M 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 + path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂
    (colS C 0) * path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 + C ip ip ^ (2 : ℕ) * C iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 - C ip ip * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip ^ (2 : ℕ) * P ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS C 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, R 5] (colS P 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS C 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, M.toBlocks₂₂, R 5] (colS P 0) / 2 - C ip ip * P ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * P iq ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS C 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, R 5] (colS P 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS C 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, M.toBlocks₂₂, R 5] (colS P 1) / 4 - C ip ip * P iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 -
    C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 2 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, R 3, R 3] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, R 1, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW (rowS C 0)
    [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS M 0) *
    pathW (rowS C 0) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip *
    path1 R 1 u (colS M 0) * pathW (rowS C 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * path1 R 1 u (colS M 0) * pathW (rowS M 0) [R 5, P.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW (rowS M 0) [R 5,
    R 5, P.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW (rowS P 0)
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip ip * path1 R 1 u (colS M 0) *
    pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 -
    C ip ip * path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 2 - C ip ip * path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) * pathW
    (rowS C 1) [R 3, R 3, R 3] (colS P 0) / 4 + C ip ip ^ (2 : ℕ) * path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, R 1, R 1] (colS C 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW (rowS C 1)
    [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW
    (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * path1 R 1 u (colS M 1) *
    pathW (rowS C 1) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip *
    path1 R 1 u (colS M 1) * pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 -
    C ip ip * path1 R 1 u (colS M 1) * pathW (rowS M 1) [R 5, P.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW (rowS M 1) [R 5,
    R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW (rowS P 1)
    [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * path1 R 1 u (colS M 1) *
    pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip *
    path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 -
    C ip ip * path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) / 4 - C ip ip * path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 - C ip ip * path1 R 3 (rowS P 0) (colS P 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS M 0) / 4 - C ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 -
    C ip ip * path1 R 3 (rowS P 1) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS M 1) / 6 - C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C ip ip * pathSq R 3 (rowS C 0) (colS P 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 - C ip ip * pathSq R 1 (rowS C 1) (colS C 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 - C ip ip * pathSq R 3 (rowS C 1) (colS P 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 - C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 - C ip ip * pathSq R 1 (rowS P 0) (colS C 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 - C ip ip * pathSq R 3 (rowS P 0) (colS P 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 0) / 4 - C ip ip * pathSq R 1 (rowS P 1) (colS C 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 - C ip ip * pathSq R 3 (rowS P 1) (colS P 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS M 1) / 6 - C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 - C ip iq * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C ip iq * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip iq * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 2 - C ip iq * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 2 - C ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + C iq ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 -
    C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - C iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS C 0) / 2 - P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - P ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 -
    P ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS C 0) / 2 - P iq ip * M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 4 - P iq ip * M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 4 - P iq ip * M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3]
    (colS P 0) / 4 - P iq ip * M ip iq * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 - P iq ip * path1 R 1 (rowS C 0) (colS M 1) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 - P iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 -
    P iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 -
    P iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 -
    P iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 1) / 2 -
    P iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 1) / 2 -
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 2 - P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 + M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 - M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 + M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) / 2 -
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 0) / 4 - M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS M 0) *
    pathW (rowS C 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip *
    path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 -
    M iq ip * path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 2 - M iq ip * path1 R 1 u (colS M 0) * pathW (rowS P 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 - M iq ip * path1 R 1 u (colS M 0) * pathW (rowS P 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M iq ip * path1 R 1 u (colS M 1) * pathW
    (rowS C 1) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - M iq ip * path1 R 1 u (colS M 1) *
    pathW (rowS C 1) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 4 - M iq ip *
    path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 -
    M iq ip * path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 4 - M iq ip * path1 R 1 u (colS M 1) * pathW (rowS P 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - M iq ip * path1 R 1 u (colS M 1) * pathW (rowS P 1)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - M iq ip * path1 R 1 (rowS P 0) (colS P 1) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 0) / 2 - M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS C 1) / 4 -
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3]
    (colS P 1) / 2 - M iq ip * pathSq R 1 (rowS C 1) (colS P 1) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 - M iq ip * pathSq R 1 (rowS P 0) (colS P 1) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 0) / 2 - M iq ip * pathSq R 1 (rowS P 1) (colS P 1) *
    path2 R 1 3 u M.toBlocks₂₂ (colS C 1) / 4 - M iq ip * pathSq R (-1) (rowS P 1) (colS C 1) *
    path2 R 1 3 u M.toBlocks₂₂ (colS P 1) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS M 0) * pathSq R 3 (rowS C 0) (colS P 0) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 2 - path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 u (colS M 1) * pathSq R 3 (rowS C 1) (colS P 0) / 4 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 u (colS M 0) * pathSq R 1 (rowS P 0) (colS P 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 4 - path1 R 1 u (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS C 0) (colS P 0) / 2 -
    path1 R 1 u (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 2 - path1 R 1 u (colS M 1) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS C 1) (colS P 0) / 4 -
    path1 R 1 u (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS P 1) (colS C 0) / 4 - path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 u (colS M 0) * pathSq R 1 (rowS P 0) (colS P 1) / 2 -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS P 1) / 4 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS M 0) * pathSq R 3 (rowS C 0) (colS P 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 0) *
    pathSq R 1 (rowS P 0) (colS C 0) / 2 - path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 u (colS M 1) * pathSq R 3 (rowS C 1) (colS P 0) / 4 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 u (colS M 1) *
    pathSq R 1 (rowS P 1) (colS C 0) / 4 + C ip ip * C ip iq * C iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + C ip ip * P iq ip * M ip iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + C ip ip * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 1) / 2 + C ip ip * M iq ip * path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, R 1, R 1] (colS P 1) / 2 + C ip ip * M iq ip * path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, R 1, R 1] (colS P 1) / 4 - C ip iq * P ip ip * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + C ip iq * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 - C iq ip * P ip iq * M ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + C iq ip * P ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 1) / 2 + C iq ip * P ip iq * M iq iq * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) / 2 + C iq iq * P iq iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 1) / 2 + C iq iq * M iq ip * path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, R 1, R 1] (colS P 1) / 2 + C iq iq * M iq ip * path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, R 1, R 1] (colS P 1) / 4 + P ip ip * P ip iq * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS C 0) / 2 + P ip iq * P iq ip * M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS C 1) / 4 + P ip iq * M iq ip * path1 R 1 u (colS M 0) * pathW
    (rowS C 0) [R 3, R 3, R 3] (colS P 0) / 2 + P ip iq * M iq ip * path1 R 1 u (colS M 0) * pathW
    (rowS P 0) [R 1, R 1, R 1] (colS C 0) / 2 + P ip iq * M iq ip * path1 R 1 u (colS M 1) * pathW
    (rowS C 1) [R 3, R 3, R 3] (colS P 0) / 4 + P ip iq * M iq ip * path1 R 1 u (colS M 1) * pathW
    (rowS P 1) [R 1, R 1, R 1] (colS C 0) / 4) + (pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) + pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, C.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) + pathW u
    [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) + pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip ^ (3 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) - C ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) - C ip ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3, R 3] (colS P 0) -
    C ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, M.toBlocks₂₂, R 5, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) - C ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    C ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) -
    C ip ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1]
    (colS P 1) - M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) - M iq ip * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) - path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3]
    (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1]
    (colS C 0) - path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R 3 1 (rowS M 0)
    P.toBlocks₂₂ (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R (-1) (-1)
    (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - path2 R
    (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) +
    C ip ip * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C ip ip * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) +
    2 * C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3]
    (colS P 0) + 2 * C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + 2 * C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + C ip ip *
    pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) + C ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) + C ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) +
    C iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) +
    C iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C iq iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) +
    P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3]
    (colS P 0) + P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R 1,
    M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u
    [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3] (colS P 0) + M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) + M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - 2 *
    C ip ip * P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, R 3] (colS P 0) -
    C iq iq * P ip iq * M iq ip * pathW u [R 1, M.toBlocks₂₂, R 3, R 3, R 3, R 3] (colS P 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5p1s3 u` is the stable part of c₅(1) for its term, dotted with `u`**: `c5p1s3 u ν R C P M`
is `u ⬝ᵥ (solveR ν R 1 t)_Y` for the term `t = M *ᵥ resC4p3 ν R C P M` of `ModalSixthOrder.resC5p1`.
-/
@[tmio T, powerlib_foundation] theorem c5p1s3_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5p1s3 u ν R C P M = u ⬝ᵥ fun y => solveR ν R 1 (M *ᵥ resC4p3 ν R C P M) (Sum.inr y) := by
  rw [c5p1s3, resC4p3, mulVec_elim, solveR_p1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

end powerlib.ParametricResonance.ModalSixthExpandedShared1
