import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalSixthConjugates

/-! # Block cores at sixth order: the c₅(−1) contributions shared by `a₆` and `b₆`, part 4

`ModalSixthOrder.resA6` and `resB6` read the fifth-order harmonics `c₅(1)` and `c₅(−1)` both:
`a₆ = (C c₅(1) + A₊ c₅(−1) + A₋ c₅(3))_p` and `b₆ = (C c₅(−1) + A₊ c₅(−3) + A₋ c₅(1))_q`. This file
expands, once for both, the contributions to c₅(−1) of the terms t₄ = `C ip ip • resC4m1 ν R C P M`,
t₅ = `M iq ip • cjS 1 (resC4p1 ν R C P M)`, t₆ = `resA2 ν R C P M • resC3m1 ν R C P M`, t₇ =
`resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)`, t₈ = `resA3 ν R C P M • resC2m1 ν R C P M`, t₉ =
`resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)`, t₁₀ = `resA4 ν R C P M • resC1m1 ν R C P M`, t₁₁ =
`resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)` of `ModalSixthOrder.resC5m1` (5369 monomials), each an
explicit polynomial in the critical entries `X_ab` (`X = C, A₊, A₋`), the critical unit `(jν)⁻¹` and
the path words `u L₁ ⋯ L_k w` (`ModalThirdOrder.path1`, `pathSq`, `path2`, `ModalFourthOrder.pathW`)
through at most five resolvents `R(m) = (jmν − A_s)⁻¹`:

* the critical row `p` (the row `q` vanishes: `BlockThirdOrderClosedForm.solveR_m1_iq`), without
  the factor `(A₊)_pp` (in `a₆`) or `C_qp` (in `b₆`): `c5m1p4`, `c5m1p5`, `c5m1p6`, `c5m1p7`,
  `c5m1p8`, `c5m1p9`, `c5m1p10`, `c5m1p11`;
* the stable rows dotted with a row vector `u` (path words are linear in their first vector;
  `u = rowS P 0` in `a₆`, `u = rowS C 1` in `b₆`): `c5m1s4`, `c5m1s5`, `c5m1s6`, `c5m1s7`, `c5m1s8`,
  `c5m1s9`, `c5m1s10`, `c5m1s11`;
* `c5m1p4_eq`, `c5m1p5_eq`, `c5m1p6_eq`, `c5m1p7_eq`, `c5m1p8_eq`, `c5m1p9_eq`, `c5m1p10_eq`,
  `c5m1p11_eq`, `c5m1s4_eq`, `c5m1s5_eq`, `c5m1s6_eq`, `c5m1s7_eq`, `c5m1s8_eq`, `c5m1s9_eq`,
  `c5m1s10_eq`, `c5m1s11_eq`: each shared polynomial is its contribution (proof: the harmonics in
  resolvent form, the conjugated harmonics, the solve by parts, distribution of `mulVec` and
  `dotProduct`, and `ring`).

Scope.
* Generic mathematics: any finite `Y`, any `ν`, any family of matrices `R(m)`, any row vector `u`
  and modal matrices `C`, `A₊`, `A₋` (the terms with conjugated harmonics: `conj R(m) = R(−m)` and
  real modal matrices); an identity of polynomials in non-commuting path words.
* Used by the groups `resA6x4e`, `resA6x5a`, `resA6x5b`, `resA6x5c`, `resA6x5d`, `resA6x5e`,
  `resA6x5f` of `a₆` and `resB6x2b`, `resB6x2c`, `resB6x2d`, `resB6x2e`, `resB6x3a`, `resB6x3b`,
  `resB6x3c` of `b₆` (`ModalSixthExpandedA4`, `ModalSixthExpandedA5`, `ModalSixthExpandedB2`,
  `ModalSixthExpandedB3`); the whole coefficients: `ModalSixthExpanded.resA6_expanded`,
  `resB6_expanded`.
* Generic mathematics; no model family.

Source: split off the groups `ModalSixthExpandedA4`, `ModalSixthExpandedA5`, `ModalSixthExpandedB2`,
`ModalSixthExpandedB3` (the wave-15 expansion of `a₆`, `b₆` as sums of path words,
`theorem/ParametricResonance/ModalSixthExpanded.lean`), where each of these contributions was
expanded twice, once for `a₆` and once for `b₆`. The shared polynomials were produced by a generator
outside the library from those expanded groups: it factors out the critical factor, or puts `u` in
place of the row vector, and checks in exact rational arithmetic that the factor times the shared
polynomial, or the shared polynomial at the row vector, reproduces the monomials of both groups;
proved here by `ring`. `ModalSixthOrder.resC5p1`, `ModalSixthOrder.resC5m1`,
`BlockThirdOrderClosedForm.solveR_p1`, `BlockThirdOrderClosedForm.solveR_m1`,
`ModalThirdOrder.mulVec_elim`, `ModalThirdOrder.elim_smul`, `ModalSixthConjugates.cjS_resC4m1`,
`cjS_resC4p1` (`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/ModalSixthConjugates.lean`).

Results.
* `c5m1p4`, `c5m1p5`, `c5m1p6`, `c5m1p7`, `c5m1p8`, `c5m1p9`, `c5m1p10`, `c5m1p11` — the critical
  row `p` of c₅(−1) for the terms (definitions).
* `c5m1s4`, `c5m1s5`, `c5m1s6`, `c5m1s7`, `c5m1s8`, `c5m1s9`, `c5m1s10`, `c5m1s11` — the stable rows
  of c₅(−1) for the terms, dotted with `u` (definitions).
* `c5m1p4_eq`, `c5m1p5_eq`, `c5m1p6_eq`, `c5m1p7_eq`, `c5m1p8_eq`, `c5m1p9_eq`, `c5m1p10_eq`,
  `c5m1p11_eq`, `c5m1s4_eq`, `c5m1s5_eq`, `c5m1s6_eq`, `c5m1s7_eq`, `c5m1s8_eq`, `c5m1s9_eq`,
  `c5m1s10_eq`, `c5m1s11_eq` — each shared polynomial is its contribution.

Corrections.
None: an expansion of `ModalSixthOrder.resC5m1` (definitions and their identities).

Family and connection conclusions.
None: identities of polynomials in path words.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthExpandedShared4

open Matrix Complex
open BlockThirdOrderClosedForm
open ModalThirdOrder
open ModalFourthOrder (pathW resA4 resB4 resC3m1 resC3p1 cj_resC2p1)
open ModalFifthThirdHarmonics (cj_resC3p1)
open ModalFifthHarmonicsNeg (resC4m1)
open ModalFifthHarmonicsPos (resC4p1)
open ModalSixthOrder
open ModalSixthConjugates

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `C ip ip • resC4m1 ν R C P M`, expanded** (360
monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`, distributed into
monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`; read
as `(A₊)_pp · c5m1p4` in `resA6x4e` and `C_qp · c5m1p4` in `resB6x2b`. -/
def c5m1p4 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C ip ip ^ (3 : ℕ) * C iq ip * M ip iq / 32 - C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * M ip iq / 32 + C ip ip ^ (3 : ℕ) * C ip iq * M iq ip / 32 - C ip ip *
    C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 - C ip ip ^ (2 : ℕ) * C ip iq * C iq ip *
    M iq iq / 16 + C ip ip * C iq ip * C iq iq ^ (2 : ℕ) * M ip iq / 32 - C ip ip ^ (2 : ℕ) *
    C iq ip * C iq iq * M ip iq / 16 - C ip ip * C iq ip * P ip iq * M ip ip ^ (2 : ℕ) / 64 -
    C ip ip * C iq ip * P ip iq * M iq iq ^ (2 : ℕ) / 16 - C ip ip * C iq ip * P iq ip *
    M ip iq ^ (2 : ℕ) / 32 + C ip ip * C ip iq * C iq iq ^ (2 : ℕ) * M iq ip / 32 -
    C ip ip ^ (2 : ℕ) * C ip iq * C iq iq * M iq ip / 16 + C ip ip * C ip iq * C iq ip * C iq iq *
    M iq iq / 16 + C ip ip * C ip iq * P ip iq * M iq ip ^ (2 : ℕ) / 8 + C ip ip * C ip iq *
    P iq ip * M iq iq ^ (2 : ℕ) / 64 + 3 * C ip ip * C iq ip * P ip ip * M ip ip * M ip iq / 128 -
    C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * M iq ip / 256 - C ip ip * C iq ip * P ip ip * M ip iq *
    M iq iq / 128 + 3 * C ip ip * C iq ip * P ip iq * M ip ip * M iq iq / 32 + 17 * C ip ip *
    C iq ip * P ip iq * M ip iq * M iq ip / 128 + 3 * C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    M ip iq / 128 - 3 * C ip ip ^ (2 : ℕ) * P iq ip * M ip iq * M iq iq / 128 + C ip ip * C iq ip *
    P iq iq * M ip ip * M ip iq / 64 + C ip ip * C iq ip * P iq iq * M ip iq * M iq iq / 64 -
    C ip ip * C ip iq * P ip ip * M ip ip * M iq ip / 128 + 9 * C ip ip * C ip iq * P ip ip *
    M iq ip * M iq iq / 128 - C ip ip * C ip iq * P iq ip * M ip ip * M iq iq / 64 - 3 * C ip ip *
    C ip iq * P iq ip * M ip iq * M iq ip / 128 + C ip ip * C ip iq * P iq iq * M ip ip *
    M iq ip / 32 - C ip ip * C ip iq * P iq iq * M iq ip * M iq iq / 16 + C ip ip * C iq iq *
    P ip ip * M ip iq * M iq ip / 256 - 3 * C ip ip * C iq iq * P iq ip * M ip ip * M ip iq / 128 +
    3 * C ip ip * C iq iq * P iq ip * M ip iq * M iq iq / 128) + ci ν ^ (4 : ℕ) *
    (-C ip ip ^ (2 : ℕ) * C iq ip * path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip ^ (2 : ℕ) *
    C iq ip * path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip ^ (2 : ℕ) * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C ip ip * C iq ip * C iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C ip ip * C iq ip * C iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip * C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - C ip ip * C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C ip ip * C iq ip * P ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + C ip ip * C iq ip * P ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip ^ (2 : ℕ) * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C iq ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + C ip ip * C iq ip * P iq iq *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip ip * C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 - C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C ip ip * C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 - C ip ip * C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip * C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + C ip ip * C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 - C ip ip * C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * C iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip * C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * C ip iq * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * C ip iq * C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + C ip ip * C ip iq * P ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 32 - C ip ip * C ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip ip * C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 + C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip ip * C ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 + C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - C ip ip * C ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip ip * C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 + C ip ip * C ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * C ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * C ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * C iq iq * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * C iq iq * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + C ip ip * C iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip ip * C iq iq * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip ip * C iq iq * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip ip * C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * C iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip * C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 - C ip ip * P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C ip ip * P ip ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 - C ip ip * P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C ip ip * P ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + C ip ip * P ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - 3 * C ip ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * C ip ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + C ip ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip ip * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - 3 * C ip ip * P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 + C ip ip * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - 3 * C ip ip * P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + C ip ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 + C ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 - C ip ip * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 - C ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - C ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C ip ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C ip ip * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 + C ip ip * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 - C ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + C ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + C ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 + C ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + C ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + C ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - 3 * C ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 + C ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - 3 * C ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 + C ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 8 - C ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 8) + ci ν ^ (3 : ℕ) * (-C ip ip ^ (2 : ℕ) * C iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * C iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 + C ip ip * C iq ip * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 1) / 8 + C ip ip * C iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS C 1) / 8 + C ip ip * C iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 8 +
    C ip ip * C iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 + C ip ip * C iq ip *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 + C ip ip * C iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 - C ip ip * C ip iq * C iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * C ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * C ip iq * C iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip ^ (2 : ℕ) * C ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C ip iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * C ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 + C ip ip * C ip iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 +
    C ip ip * C ip iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip ip * C ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip ip * C ip iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - C ip ip ^ (2 : ℕ) * P ip ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * P ip ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 + C ip ip * P ip ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂
    (colS M 0) / 16 + C ip ip * P ip ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS M 0) / 8 +
    C ip ip * P ip ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * P ip ip *
    path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 - C ip ip * P ip ip * path2 R (-1) 1
    (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + C ip ip ^ (2 : ℕ) * P ip iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - C ip ip * P ip iq * path2 R (-3) (-1) (rowS C 1)
    M.toBlocks₂₂ (colS M 0) / 8 - C ip ip * P ip iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂
    (colS M 0) / 8 - C ip ip * P ip iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 -
    C ip ip ^ (2 : ℕ) * P iq ip * pathSq R 1 (rowS M 0) (colS M 1) / 16 + C ip ip * P iq ip * path2
    R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS M 1) / 16 + C ip ip * P iq ip * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS M 1) / 16 + C ip ip * P iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂
    (colS C 1) / 16 - C ip ip ^ (2 : ℕ) * M ip ip * pathSq R 1 (rowS C 0) (colS C 0) / 8 +
    C ip ip ^ (2 : ℕ) * M ip ip * pathSq R (-1) (rowS C 0) (colS C 0) / 8 + C ip ip * C iq ip *
    M ip ip * pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 + C ip ip * C iq ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 + C ip ip * C iq ip * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * M ip ip * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * M ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 + C ip ip * M ip ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip ip * M ip ip * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 0) / 8 - C ip ip *
    M ip ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * M ip ip * path2 R
    (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * M ip ip * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS P 0) / 8 - C ip ip * M ip ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 8 + C ip ip * M ip ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 +
    C ip ip * M ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * M ip ip *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * M ip ip * path2 R (-1) 1
    (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 - C ip ip * M ip ip * path2 R (-3) (-3) (rowS P 0)
    C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * M ip ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂
    (colS C 0) / 8 - C ip ip ^ (2 : ℕ) * M ip iq * pathSq R 1 (rowS C 1) (colS C 0) / 8 -
    C ip ip ^ (2 : ℕ) * M ip iq * pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip ^ (2 : ℕ) *
    M ip iq * pathSq R (-1) (rowS P 1) (colS M 0) / 8 + C ip ip * M ip iq * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 + C ip ip * M ip iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 + C ip ip * M ip iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip ip * M ip iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + C ip ip * M ip iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip ip * M ip iq * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip ip * M ip iq * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 + C ip ip * M iq ip * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂
    (colS C 1) / 8 + C ip ip * M iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 8 +
    C ip ip * M iq ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 + C ip ip *
    M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 + C ip ip * M iq ip * path2 R 1
    (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 + C ip ip * M iq ip * path2 R (-3) (-3) (rowS P 0)
    C.toBlocks₂₂ (colS M 1) / 8 + C ip ip * M iq ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂
    (colS C 1) / 8 - C ip ip * C iq ip * M iq iq * pathSq R (-1) (rowS C 0) (colS C 1) / 8 -
    C ip ip * C iq ip * M iq iq * pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * C iq ip *
    M iq iq * pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) / 8 + C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) / 8 - C ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) / 8 - C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) / 16 + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 + C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS C 0) / 8 + C ip ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) / 16 + C ip ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 0) / 16 + C ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS C 1) / 8 + C ip ip *
    C ip iq * M iq ip * pathSq R (-1) (rowS C 0) (colS C 0) / 8 - C ip ip * C ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C ip ip * C ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip ip * C ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + C ip ip * C ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * C ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C ip ip * C iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip ip * P ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C ip ip * P ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + C ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - C ip ip * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 - C ip ip * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 - C ip ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS P 0) / 16 - C ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 - C ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C ip ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS P 1) / 8 + C ip ip * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8) + ci ν ^ (2 : ℕ) * (C ip ip ^ (3 : ℕ) * pathW
    (rowS C 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (3 : ℕ) * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * pathW
    (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * pathW
    (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 + C ip ip ^ (2 : ℕ) * M iq ip * pathW (rowS P 0)
    [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip ip * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip ip * M iq ip * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip ip * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 + C ip ip * C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C iq iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1]
    (colS P 1) / 4 + C ip ip * C iq iq * M iq ip * pathW (rowS P 0) [R (-3), R (-3), R (-3)]
    (colS M 1) / 4 + C ip ip * P ip iq * M iq ip * pathW (rowS C 0) [R (-1), R (-1), R (-1)]
    (colS M 0) / 4 + C ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1] (colS C 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1p4` is the critical row `p` of c₅(−1) for its term**: `c5m1p4 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = C ip ip • resC4m1 ν R C P M` of `ModalSixthOrder.resC5m1`.
-/
@[tmio T, powerlib_foundation] theorem c5m1p4_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1p4 ν R C P M = solveR ν R (-1) (C ip ip • resC4m1 ν R C P M) ip := by
  rw [c5m1p4, resC4m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `C ip ip • resC4m1 ν R C P M`, dotted with a row vector
`u`, expanded** (565 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x4e` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x2b`. -/
def c5m1s4 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (C ip ip ^ (3 : ℕ) * C iq ip * pathSq R (-1) u (colS M 1) / 8 - C ip ip *
    C ip iq * C iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * C ip iq *
    M iq ip * pathSq R (-1) u (colS C 0) / 8 + C ip ip * C ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 4 + C ip ip * C iq ip * C iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) / 8 - C ip ip ^ (2 : ℕ) * C iq ip * C iq iq *
    pathSq R (-1) u (colS M 1) / 4 - C ip ip * C iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 16 + C ip ip ^ (2 : ℕ) * C iq ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * C iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 8 - C ip ip * P ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 16 - C ip ip ^ (2 : ℕ) * P ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 - 3 * C ip ip ^ (2 : ℕ) * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 32 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) / 8 + C ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 - C ip ip ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 - C ip ip * C ip iq * C iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * C ip iq * C iq iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 16 + C ip ip * C ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 + 3 * C ip ip * C ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 - C ip ip * C iq ip * C iq iq * M ip iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip ip * C iq ip * P ip ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 16 + C ip ip * C iq ip * P ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 4 - 3 * C ip ip * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 + C ip ip * C iq ip * P iq iq * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) u (colS M 1) / 16 + 3 * C ip ip * C iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip ip * C iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 + 7 * C ip ip * C iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 1) / 32 - C ip ip * C iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip ip * C iq iq * P ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip ip * C iq iq * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 + 3 * C ip ip * C iq iq * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 32 - C ip ip * C iq iq * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip ip * C iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) / 8 - C ip ip * C iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 + C ip ip * C iq iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 - C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 32 - C ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 4 + C ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 4 + C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 16 - C ip ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS C 0) / 16) + ci ν ^ (2 : ℕ) * (C ip ip ^ (3 : ℕ) * C iq ip * pathW u
    [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip ^ (2 : ℕ) * P iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 - C ip ip ^ (2 : ℕ) * M ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip ip * M ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 + C ip ip * M ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 - C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    C ip iq * C iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C ip iq *
    P iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 - C ip ip * C ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip ip * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * C ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 - C ip ip ^ (2 : ℕ) *
    C iq ip * C iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C ip ip * C iq ip *
    P ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + C ip ip * C iq ip *
    P ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + C ip ip * C iq ip *
    P iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + C ip ip ^ (2 : ℕ) *
    C iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip *
    C iq ip ^ (2 : ℕ) * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip *
    C iq ip * M ip iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip ip *
    C iq ip * M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip ip *
    C iq ip * M ip iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    C ip ip ^ (2 : ℕ) * C iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    C ip ip * C iq ip * M iq iq ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 -
    C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip *
    C iq ip * path1 R (-1) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 + C ip ip *
    C iq ip * path1 R 1 (rowS C 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 8 - C ip ip * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + C ip ip * C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * C iq iq *
    P iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 + C ip ip * C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * C iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip ^ (2 : ℕ) *
    P ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip ip * P ip ip *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip ip * P ip ip *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C ip ip * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 8 + C ip ip * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C ip ip ^ (2 : ℕ) *
    P iq ip * M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C ip ip ^ (2 : ℕ) *
    P iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 - C ip ip * P iq ip *
    M iq iq ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C ip ip ^ (2 : ℕ) *
    P iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 + C ip ip * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 8 + C ip ip * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 - C ip ip * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 8 - C ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 8 + C ip ip * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 8 + C ip ip ^ (2 : ℕ) * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * P iq iq * M iq ip * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C ip ip * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - C ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip ip * M ip ip * M iq ip * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + C ip ip * M ip ip * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 - C ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + C ip ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 - C ip ip * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + C ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + C ip ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 - C ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 - C ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - C ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 16 - C ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip ^ (2 : ℕ) *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - C ip ip * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 - C ip ip * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + C ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 - C ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 16 - C ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - C ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 + C ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 8 - C ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 8 - C ip ip * C ip iq * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C ip iq * C iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip * C ip iq * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip * C ip iq * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 + C ip ip * C ip iq * P iq ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C ip iq * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 + C ip ip * C ip iq * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip ip * C ip iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip ip * C iq ip * C iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C iq ip * P ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C iq ip * P ip iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C iq ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 + C ip ip * C iq ip * P iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * P iq iq *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C iq ip * P iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip ip * C iq ip * M ip ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - C ip ip * C iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 8 + C ip ip * C iq ip * M ip iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip ip * C iq iq * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 + C ip ip * C iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 - C ip ip * P ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 - C ip ip * P ip ip * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip * P ip iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip * P iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 + C ip ip * P iq ip * M ip ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16 - C ip ip * P iq iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * P iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip ip * P iq iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2) + ci ν * (C ip ip ^ (3 : ℕ) *
    C iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
    C iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 -
    C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 - C ip ip ^ (2 : ℕ) * C iq ip * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip * C iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip * C iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip * C iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip *
    C iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 +
    C ip ip * C iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + C ip ip * C iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip ^ (2 : ℕ) *
    P ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    P ip ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + C ip ip *
    P ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 +
    C ip ip * P ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS M 0) / 2 + C ip ip * P ip ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) * P iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - C ip ip ^ (2 : ℕ) * P iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip * P iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip * P iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip *
    P iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS C 1) / 4 -
    C ip ip ^ (3 : ℕ) * M ip ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip ^ (2 : ℕ) * M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 0) / 2 + C ip ip ^ (2 : ℕ) * M ip ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) * M ip ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * M ip ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip ^ (2 : ℕ) *
    M ip ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip *
    M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    C ip ip * M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - C ip ip * M ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip * M ip ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip ip * M ip ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip ip *
    M ip ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    C ip ip * M ip ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 + C ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + C ip ip * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip * path1 R 3 (rowS C 1) (colS P 0) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - C ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 0) / 4 - C ip ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + C ip ip * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 1) / 2 - C ip ip * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + C ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + C ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 -
    C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 2 - C ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 + C ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip *
    pathSq R (-1) u (colS C 0) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 -
    C ip ip * pathSq R (-1) u (colS C 0) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 -
    C ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 -
    C ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 -
    C ip ip * pathSq R (-1) u (colS C 0) * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂
    (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 1) *
    pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-1) u (colS M 1) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R 1 3 (rowS C 1)
    M.toBlocks₂₂ (colS P 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R 1 (-1) (rowS C 1)
    P.toBlocks₂₂ (colS M 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R 3 3 (rowS M 1)
    C.toBlocks₂₂ (colS P 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R 3 1 (rowS M 1)
    P.toBlocks₂₂ (colS C 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 + C ip ip * pathSq R (-1) u (colS M 1) * path2 R (-1) 1
    (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 4 - C ip ip *
    pathSq R (-1) u (colS P 0) * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 -
    C ip ip * pathSq R (-1) u (colS P 0) * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂
    (colS M 0) / 4 - C ip ip * pathSq R (-1) u (colS P 0) * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂
    (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS M 1) (colS M 0) *
    pathSq R (-1) u (colS P 1) / 2 - C ip ip * pathSq R (-1) u (colS P 1) * path2 R (-3) (-1)
    (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 - C ip ip * pathSq R (-1) u (colS P 1) * path2 R (-1)
    (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 - C ip ip * pathSq R (-1) u (colS P 1) * path2 R
    (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 + C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * C ip iq * C iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * C iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * C ip iq * C iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * C iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip ^ (2 : ℕ) *
    C ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip *
    C ip iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * C ip iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 +
    C ip ip * C ip iq * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 0) / 2 + C ip ip * C ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip ip * C ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip ip * C ip iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip ip * C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip *
    C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 - C ip ip * C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip ^ (2 : ℕ) * C iq ip * M ip ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * M ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip * M ip ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C ip ip * C iq ip * M ip ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C ip ip * C iq ip * M ip ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C ip ip * C iq ip *
    M ip ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C ip ip *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    C ip ip ^ (2 : ℕ) * C iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C ip ip * C iq ip * M iq iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip * M iq iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C ip ip * C iq ip * M iq iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip ip * C iq ip * M iq iq *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C ip ip * C iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C ip ip *
    C iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 - C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip ip * C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 - C ip ip * C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
    C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P ip ip * path1 R 3 (rowS M 0) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip ip ^ (2 : ℕ) * P iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * P iq ip * M ip iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M ip iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * P iq ip * M ip iq * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M ip iq *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip *
    P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 +
    C ip ip * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 - C ip ip * P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C ip ip ^ (2 : ℕ) * P iq iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * P iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C ip ip * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C ip ip * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C ip ip * P iq iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C ip ip * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
    P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 +
    C ip ip * P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C ip ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 + C ip ip * M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C ip ip * M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip *
    M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip ip ^ (2 : ℕ) * M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS P 0) / 4 + C ip ip * M ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 + C ip ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 0) / 4 + C ip ip * M ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 + C ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - C ip ip *
    M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 +
    C ip ip * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 0) / 4 + C ip ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 0) / 4 - C ip ip * M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip ^ (2 : ℕ) * M iq ip * M iq iq * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS P 1) / 2 + C ip ip * M iq ip * M iq iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + C ip ip * M iq ip * M iq iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 + C ip ip * M iq ip * M iq iq *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 + C ip ip * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + C ip ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 0) / 4 - C ip ip * M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 1) / 2 + C ip ip * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS P 1) / 2 + C ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip *
    M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 +
    C ip ip * M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 1) / 2 + C ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 - C ip ip * M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 2 + C ip ip * M iq ip *
    pathSq R (-1) u (colS P 0) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 - C ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS C 1) (colS P 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 4 + C ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + C ip ip * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 2 - C ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip *
    M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    C ip ip * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 1) / 2 - C ip ip * M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - C ip ip * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip * C ip iq * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip ip * C ip iq * P ip ip * M iq ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C ip iq * P iq iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip * C iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip ip *
    C iq ip * P ip iq * M ip ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * C iq ip * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + C ip ip * C iq ip * P ip iq * M iq iq * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C iq iq * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * C iq iq * M ip iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS P 0) / 4 - C ip ip * C iq iq * M iq ip * M iq iq *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip * P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2) + (-C ip ip ^ (4 : ℕ) * pathW
    u [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (3 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
    C ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) -
    C ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) + C ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    C ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) + C ip ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + C ip ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + C ip ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + C ip ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + C ip ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + C ip ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + C ip ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) + C ip ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - C ip ip ^ (3 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) + C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip ^ (2 : ℕ) *
    M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) +
    C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) + C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip ^ (2 : ℕ) *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    C ip ip ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C ip ip *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) -
    C ip ip * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip * M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    C ip ip * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    C ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C ip ip * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) - C ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
    C ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) - C ip ip * M iq ip * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + 2 * C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + 2 * C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - C ip ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) + 2 * C ip ip ^ (2 : ℕ) * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 1) (colS M 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip ^ (2 : ℕ) * pathSq R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - C ip ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * path2 R (-1) (-1)
    (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) - C ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - C ip ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - C ip ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - C ip ip * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1), R (-1)] (colS C 1) - C ip ip ^ (2 : ℕ) * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + C ip ip * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C ip ip *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) +
    C ip ip * C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) + C ip ip * C iq iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + C ip ip * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C ip ip * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C ip ip *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) +
    C ip ip * C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) - C ip ip * P ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS C 1) - 2 * C ip ip ^ (2 : ℕ) * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) +
    C ip ip * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) + C ip ip * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    C ip ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) + C ip ip * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathSq R 1 (rowS C 0) (colS P 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip *
    M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - C ip ip * C iq iq * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1s4 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s4 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = C ip ip • resC4m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s4_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1s4 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (C ip ip • resC4m1 ν R C P M) (Sum.inr y) := by
  rw [c5m1s4, resC4m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `M iq ip • cjS 1 (resC4p1 ν R C P M)`, expanded**
(473 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`, distributed
into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`;
read as `(A₊)_pp · c5m1p5` in `resA6x5a` and `C_qp · c5m1p5` in `resB6x2c`. -/
def c5m1p5 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (3 * C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 - C ip ip ^ (3 : ℕ) *
    C ip iq * M iq ip / 32 + C ip iq * C iq iq ^ (3 : ℕ) * M iq ip / 32 - 3 * C ip iq ^ (2 : ℕ) *
    C iq ip * C iq iq * M iq ip / 32 - 3 * C ip iq ^ (2 : ℕ) * P ip ip * M iq ip ^ (2 : ℕ) / 64 +
    C ip iq ^ (2 : ℕ) * P iq iq * M iq ip ^ (2 : ℕ) / 16 + P ip iq ^ (2 : ℕ) * M ip ip *
    M iq ip ^ (2 : ℕ) / 8 - P ip iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) * M iq iq / 8 + 3 *
    C ip ip ^ (2 : ℕ) * C ip iq * C iq iq * M iq ip / 32 - 3 * C ip ip * C ip iq *
    C iq iq ^ (2 : ℕ) * M iq ip / 32 - C ip ip * C ip iq * P ip iq * M iq ip ^ (2 : ℕ) / 8 - 7 *
    C ip ip ^ (2 : ℕ) * P ip ip * M ip iq * M iq ip / 256 + C ip ip ^ (2 : ℕ) * P ip iq * M ip ip *
    M iq ip / 32 - 3 * C ip ip * C iq ip * P ip iq * M ip iq * M iq ip / 128 - C ip ip ^ (2 : ℕ) *
    P ip iq * M iq ip * M iq iq / 32 + C ip ip ^ (2 : ℕ) * P iq iq * M ip iq * M iq ip / 32 +
    C ip iq * C iq iq * P ip iq * M iq ip ^ (2 : ℕ) / 8 + C ip iq * C iq ip * P ip ip * M ip iq *
    M iq ip / 32 - 7 * C ip iq * C iq ip * P ip iq * M ip ip * M iq ip / 64 + 5 * C ip iq *
    C iq ip * P ip iq * M iq ip * M iq iq / 64 - C ip iq ^ (2 : ℕ) * P iq ip * M ip ip *
    M iq ip / 64 - C ip iq ^ (2 : ℕ) * P iq ip * M iq ip * M iq iq / 64 - C ip iq * C iq ip *
    P iq iq * M ip iq * M iq ip / 64 - 7 * C iq iq ^ (2 : ℕ) * P ip ip * M ip iq * M iq ip / 256 +
    C iq iq ^ (2 : ℕ) * P ip iq * M ip ip * M iq ip / 32 + 3 * C iq ip * C iq iq * P ip iq *
    M ip iq * M iq ip / 128 - C iq iq ^ (2 : ℕ) * P ip iq * M iq ip * M iq iq / 32 +
    C iq iq ^ (2 : ℕ) * P iq iq * M ip iq * M iq ip / 32 - 3 * P ip ip * P ip iq *
    M ip ip ^ (2 : ℕ) * M iq ip / 128 - 5 * P ip ip * P ip iq * M ip iq * M iq ip ^ (2 : ℕ) / 64 -
    P ip ip * P ip iq * M iq ip * M iq iq ^ (2 : ℕ) / 128 + 7 * P ip ip * P iq ip *
    M ip iq ^ (2 : ℕ) * M iq ip / 256 + P ip ip ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 192 -
    P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * M iq iq / 192 + P ip iq * P iq iq * M ip ip ^ (2 : ℕ) *
    M iq ip / 32 + 11 * P ip iq * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) / 128 - P ip iq * P iq iq *
    M iq ip * M iq iq ^ (2 : ℕ) / 64 - P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * M iq ip / 32 +
    P iq iq ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 64 + P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    M iq iq / 64 + 3 * C ip ip * C ip iq * P ip ip * M ip ip * M iq ip / 128 - 3 * C ip ip *
    C ip iq * P ip ip * M iq ip * M iq iq / 128 + 13 * C ip ip * C ip iq * P iq ip * M ip iq *
    M iq ip / 128 - C ip ip * C ip iq * P iq iq * M ip ip * M iq ip / 32 + 7 * C ip ip * C iq iq *
    P ip ip * M ip iq * M iq ip / 128 - C ip ip * C iq iq * P ip iq * M ip ip * M iq ip / 16 +
    C ip ip * C iq iq * P ip iq * M iq ip * M iq iq / 16 - C ip ip * C iq iq * P iq iq * M ip iq *
    M iq ip / 16 - 3 * C ip iq * C iq iq * P ip ip * M ip ip * M iq ip / 128 + 3 * C ip iq *
    C iq iq * P ip ip * M iq ip * M iq iq / 128 - 13 * C ip iq * C iq iq * P iq ip * M ip iq *
    M iq ip / 128 + C ip iq * C iq iq * P iq iq * M ip ip * M iq ip / 32 + P ip ip * P ip iq *
    M ip ip * M iq ip * M iq iq / 64 - P ip ip * P iq iq * M ip ip * M ip iq * M iq ip / 64 - 17 *
    P ip iq * P iq ip * M ip ip * M ip iq * M iq ip / 384 + 17 * P ip iq * P iq ip * M ip iq *
    M iq ip * M iq iq / 384) + ci ν ^ (4 : ℕ) * (C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + C ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + P ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 96 + P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 + C iq ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 32 + P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 32 - P ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 + P ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + P iq iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) / 16 + C iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) / 32 + M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) / 16 + C iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 1) / 32 + M ip iq * M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS P 1) / 64 - M ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) / 32 + M iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS P 1) / 32 + C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 - C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 8 + C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 - C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 8 + C ip ip * C ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 - C ip ip * C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 8 - C ip ip * C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 - C ip ip * C iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + 3 * C ip ip * P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 + 3 * C ip ip * P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 - C ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C ip ip * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip ip * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - C ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + 3 * C ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 - C ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + 3 * C ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 - C ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + C ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 + C ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - C ip iq * C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 + C ip iq * C iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 8 - C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 8 - C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 + C ip iq * P ip ip * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 32 - C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 + C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 32 + C ip iq * P ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip iq * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + C ip iq * P ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip iq * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 32 - C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 32 + C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 + C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C ip iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS P 0) / 32 - C ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS C 0) / 32 + C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 + C ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS P 1) / 16 + C ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS C 1) / 16 - 3 * C iq iq * P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - 3 * C iq iq * P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 + C iq iq * P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq iq * P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C iq iq * P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq iq * P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C iq iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + C iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 - 3 * C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) / 64 + C iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - 3 * C iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) / 64 + C iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - C iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - 3 * P ip ip * P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + P ip ip * P ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 64 - P ip ip * P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 - P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 - P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 32 - P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 0) / 64 - 3 * P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 64 + P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) / 64 - 3 * P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 64 + P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 32 + P ip ip * M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) / 64 - 3 * P ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 64 + P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS C 1) / 32 + P ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) / 32 + P ip ip * M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) / 32 + P ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + P ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) / 48 + P ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - P ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 + P ip iq * P iq iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) / 32 + P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 8 + P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + P ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 + P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - P ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + P ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 + P ip iq * M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 0) / 32 + P ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) / 32 + P ip iq * M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) / 32 + P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 1) / 8 + P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS C 1) / 16 + P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) / 8 + P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) / 16 + P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - P ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) / 8 + P ip iq * M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) / 16 - 3 * P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 - 3 * P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 32 - 3 * P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - P iq iq * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + P iq iq * M ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - P iq iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + P iq iq * M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 + M ip ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS P 0) / 96 + M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) / 32 - M ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 + M ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS P 0) / 48 + M ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) / 32 - M ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 1) / 16) + ci ν ^ (3 : ℕ) * (-C ip ip * M iq ip * path2 R (-1)
    (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 - C ip ip * M iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS P 1) / 8 - C ip ip * M iq ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂
    (colS M 1) / 8 - C ip ip * M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 -
    C ip ip * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 - C ip ip * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 - C ip ip * M iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C ip iq * M iq ip * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 - C ip iq * M iq ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip iq * M iq ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) / 8 + C ip iq *
    M iq ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) / 8 + C ip iq * M iq ip * path2 R
    (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 1) / 8 - C ip iq * M iq ip * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS P 0) / 8 - C ip iq * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 8 + C ip iq * M iq ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 1) / 8 +
    C ip iq * M iq ip * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 1) / 8 - C ip iq * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 - C ip iq * M iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M iq ip * path2 R (-3) (-3) (rowS P 1)
    C.toBlocks₂₂ (colS M 1) / 8 + C ip iq * M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂
    (colS C 1) / 8 - C iq iq ^ (2 : ℕ) * M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) / 8 -
    C iq iq ^ (2 : ℕ) * M iq ip * pathSq R 1 (rowS M 0) (colS P 1) / 8 - C iq iq ^ (2 : ℕ) *
    M iq ip * pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq iq * M iq ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 + C iq iq * M iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS P 1) / 8 + C iq iq * M iq ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂
    (colS M 1) / 8 + C iq iq * M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 +
    C iq iq * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 + C iq iq * M iq ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + C iq iq * M iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 - P ip ip * M iq ip * path2 R (-3) (-3) (rowS C 0)
    C.toBlocks₂₂ (colS M 1) / 16 - P ip ip * M iq ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂
    (colS C 1) / 16 - P ip ip * M iq ip * path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂
    (colS C 1) / 16 - P ip ip * M iq ip * path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 -
    P ip ip * M iq ip * path2 R (-1) (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 16 - P ip ip *
    M iq ip * path2 R (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 16 - P ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 - C iq ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 - P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + P ip iq * M iq ip * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) / 8 + P ip iq * M iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS C 0) / 8 - P ip iq * M iq ip * path2 R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 -
    P ip iq * M iq ip * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 + P ip iq *
    M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 + P ip iq * M iq ip * path2 R 1 3
    (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P ip iq * M iq ip * path2 R 1 (-1) (rowS M 0)
    P.toBlocks₂₂ (colS M 0) / 8 - P ip iq * M iq ip * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂
    (colS C 1) / 8 - P ip iq * M iq ip * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 -
    P ip iq * M iq ip * path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 + P ip iq *
    M iq ip * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - P ip iq * M iq ip * path2 R
    (-5) (-3) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS C 1) / 8 + P iq iq * M iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂
    (colS C 1) / 8 + P iq iq * M iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 8 +
    P iq iq * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 8 + P iq iq * M iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 8 + M ip ip * M iq ip * path2 R 1 1
    (rowS C 0) C.toBlocks₂₂ (colS P 1) / 8 + M ip ip * M iq ip * path2 R 1 (-1) (rowS C 0)
    P.toBlocks₂₂ (colS C 1) / 8 + M ip ip * M iq ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂
    (colS P 1) / 8 + M ip ip * M iq ip * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 1) / 8 +
    M ip ip * M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 1) / 8 + M ip ip * M iq ip *
    path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 8 - M ip iq * M iq ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS P 0) / 16 - M ip iq * M iq ip * path2 R (-1) (-3) (rowS C 0)
    P.toBlocks₂₂ (colS C 0) / 16 + M ip iq * M iq ip * path2 R 1 1 (rowS C 1) C.toBlocks₂₂
    (colS P 1) / 8 + M ip iq * M iq ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 8 -
    M ip iq * M iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS P 0) / 16 + M ip iq * M iq ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 8 - M ip iq * M iq ip * path2 R (-3) (-3)
    (rowS P 0) C.toBlocks₂₂ (colS C 0) / 16 - M ip iq * M iq ip * path2 R (-3) (-1) (rowS P 0)
    M.toBlocks₂₂ (colS P 0) / 16 - M ip iq * M iq ip * path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂
    (colS M 0) / 16 + M ip iq * M iq ip * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 8 +
    M ip iq * M iq ip * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 8 + M ip iq * M iq ip *
    path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 8 - M iq ip * M iq iq * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS P 1) / 8 - M iq ip * M iq iq * path2 R (-1) (-3) (rowS C 0)
    P.toBlocks₂₂ (colS C 1) / 8 - M iq ip * M iq iq * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS P 1) / 8 - M iq ip * M iq iq * path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS C 1) / 8 -
    M iq ip * M iq iq * path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS P 1) / 8 - M iq ip *
    M iq iq * path2 R (-3) (-5) (rowS P 0) P.toBlocks₂₂ (colS M 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 0) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS M 0) (colS C 0) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-1) (rowS C 0) (colS C 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS C 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 0) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-3) (rowS P 1) (colS M 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS C 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 1) (colS P 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 1) (colS C 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-3) (rowS C 0) (colS M 1) / 16 - M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) * path1 R (-1) (rowS M 0) (colS C 1) / 16 - M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-3) (rowS C 1) (colS M 1) / 8 - M iq ip *
    path1 R (-1) (rowS C 0) (colS P 1) * path1 R (-1) (rowS M 1) (colS C 1) / 8 - M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 0) / 16 + M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * path1 R 1 (rowS M 0) (colS C 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R (-3) (rowS P 0) (colS M 1) / 8 - M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS C 1) / 8 + M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * path1 R 1 (rowS M 0) (colS C 0) / 8 + M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * path1 R 1 (rowS M 0) (colS C 1) / 8 + M iq ip *
    path1 R 1 (rowS M 0) (colS M 0) * path1 R 1 (rowS P 0) (colS P 1) / 8 + M iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * path1 R 1 (rowS P 1) (colS P 1) / 16 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 0) (colS P 0) / 8 + M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS P 1) / 8 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * path1 R 1 (rowS M 0) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 0) / 16 - M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * path1 R (-3) (rowS P 0) (colS P 0) / 24 + M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 1) (colS P 1) / 8 - M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * path1 R (-3) (rowS P 0) (colS C 1) / 8 - M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS P 1) / 16 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 + M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R (-3) (rowS P 1) (colS M 1) / 8 + C ip ip *
    C iq iq * M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip ip * C iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip ip * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C ip iq * C iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + C ip iq * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C ip iq * P ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip iq * P ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip iq * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq * P ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip iq * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + C iq iq * P ip ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C iq iq * P ip ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C iq iq * P ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C iq iq * P ip iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C iq iq * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + C iq iq * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 - C iq iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS M 1) / 8 - C iq iq * P iq iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS C 1) / 8 - C iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 - C iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS P 0) / 16 - C iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS C 0) / 16 - C iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C iq iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 0) (colS P 1) / 8 + C iq iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 0) (colS C 1) / 8 - P ip ip * P ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 0) / 8 + P ip ip * P ip iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - P ip iq * P iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS M 1) / 16 - P ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 + P ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 0) / 8 + P ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 0) / 8 - P ip iq * M ip ip * M iq ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - P ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 + P ip iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 0) / 8 - P ip iq * M ip iq * M iq ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - P ip iq * M ip iq * M iq ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - P ip iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 + P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 16 + P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 + P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16) + ci ν ^ (2 : ℕ) * (M iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * pathW (rowS C 0)
    [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS M 0)
    [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + M iq ip * pathW (rowS P 0) [R (-3),
    P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C iq iq ^ (2 : ℕ) * M iq ip * pathW
    (rowS C 0) [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq iq ^ (2 : ℕ) * M iq ip * pathW
    (rowS M 0) [R 1, R 1, R 1] (colS P 1) / 4 + C iq iq ^ (2 : ℕ) * M iq ip * pathW (rowS P 0)
    [R (-3), R (-3), R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS P 0) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C iq iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C iq iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS C 0)
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 + P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS P 1) / 4 + P ip iq * M iq ip ^ (2 : ℕ) * pathW (rowS P 0) [R (-3),
    R (-3), R (-3)] (colS M 1) / 4 - P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - P ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - P ip iq * M iq ip * pathW (rowS P 0) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 + C ip ip * P ip iq * M iq ip * pathW (rowS C 0)
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * P ip iq * M iq ip * pathW (rowS M 0) [R 1,
    R 1, R 1] (colS C 0) / 4 + C iq iq * P ip iq * M iq ip * pathW (rowS C 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 + C iq iq * P ip iq * M iq ip * pathW (rowS M 0) [R 1, R 1, R 1]
    (colS C 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1p5` is the critical row `p` of c₅(−1) for its term**: `c5m1p5 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = M iq ip • cjS 1 (resC4p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p5_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1p5 ν R C P M = solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) ip := by
  rw [c5m1p5, cjS_resC4p1 ν R C P M hR hC hP, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `M iq ip • cjS 1 (resC4p1 ν R C P M)`, dotted with a
row vector `u`, expanded** (637 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5b` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x2d`. -/
def c5m1s5 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (-C ip iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS P 0) / 16 -
    C ip ip ^ (2 : ℕ) * C ip iq * M iq ip * pathSq R (-1) u (colS C 0) / 8 - C ip ip * C ip iq *
    M iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS P 1) / 8 - C ip ip ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 + C ip iq ^ (2 : ℕ) * C iq ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq * C iq iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * C iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 8 - C ip iq * P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 4 - C iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 - P ip ip * P ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) / 4 - P ip ip * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 16 + P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) / 4 + 3 * P ip iq * M ip ip ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 + P ip iq * M ip ip * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 4 - P ip iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 0) / 32 - P ip iq * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 0) / 32 - P ip iq * M iq ip ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) u (colS P 1) / 4 + P iq ip * M ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 + 3 * P iq iq * M ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 32 + P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 16 - P iq iq * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 16 + C ip ip * C ip iq * C iq iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 4 + C ip ip * C ip iq * P iq ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - 3 * C ip ip * C ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 - C ip ip * C ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip ip * C iq ip * P ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip ip * C iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 1) / 32 + C ip ip * C iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 - 3 * C ip ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 32 + C ip ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * C iq ip * P ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip iq * C iq ip * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) / 16 + C ip iq * C iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 16 - C ip iq * C iq iq * P iq ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + 3 * C ip iq * C iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 + C ip iq * C iq iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip iq * P ip ip * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 16 - C ip iq * P ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 16 + 3 * C ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 16 - C ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 - C iq ip * C iq iq * P ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + C iq ip * C iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 1) / 32 - C iq ip * P ip iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 16 + 3 * C iq iq * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 32 - C iq iq * P ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C iq iq * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 - C iq iq * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 16 - P ip ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 24 - P ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 48 + P ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 32 - P ip iq * M ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 16 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 16 - P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 1) / 48 + P iq ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 48 + P iq iq * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 16) + ci ν ^ (2 : ℕ) * (C ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + C ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + P iq iq ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + M ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS P 1) / 16 + M iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS P 1) / 8 + M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + M iq ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip ip * C ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 + C ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 + C ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 + C ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 16 + C ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - C ip iq ^ (2 : ℕ) *
    C iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip iq *
    C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip iq *
    C iq iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - C ip iq *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip iq *
    P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 +
    C ip iq ^ (2 : ℕ) * P iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    C ip iq * P iq ip * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 -
    C ip iq * P iq ip * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 -
    C ip iq * P iq iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    C ip iq * M ip ip * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 +
    C ip iq * M ip ip * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 +
    C ip iq * M iq ip * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 +
    C ip iq * M iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 +
    C ip iq * M iq ip * path1 R (-1) (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 +
    C ip iq * M iq ip * path1 R (-3) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 -
    C ip iq * M iq ip * path1 R 1 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + C ip iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + C ip iq *
    M iq ip * path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 - C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 + C ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 + C ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 8 + C iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 8 - C iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 1) / 8 + C iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 1) / 8 - C iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 + C iq iq ^ (2 : ℕ) *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 - C iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 16 - C iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 16 - C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - C iq iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 - C iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 - C iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 16 - C iq iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - P ip ip * P ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - P ip ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - P ip ip ^ (2 : ℕ) *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 + P ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 8 + P ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 8 + P ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 8 + P ip ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 8 + P ip ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 8 + P ip ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 24 - P ip iq * P iq ip *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 + P ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + P ip iq * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 - P ip iq *
    M ip ip ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - P ip iq *
    M ip ip * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + P ip iq *
    M ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 + P ip iq *
    M iq ip ^ (2 : ℕ) * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 + P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - P ip iq *
    M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - P ip iq *
    M iq ip * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + P ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - P ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - P ip iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + P ip iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 - P ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - P iq ip *
    M ip iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 - P iq ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - P iq ip *
    M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + P iq ip * M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathSq R (-1) u (colS P 1) / 12 - P iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 - P iq iq ^ (2 : ℕ) *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - P iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - P iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - P iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 + P iq iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 - P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + P iq iq * M iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + P iq iq * M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 8 + P iq iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 + M ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS P 0) / 24 - M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 + M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS P 0) / 8 - M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + M ip iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS P 0) / 12 + M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 8 + M ip iq * M iq ip *
    path1 R (-3) (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 16 - M ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 - M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS P 0) / 16 + M ip iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 8 + M ip iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 0) / 16 - M ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS P 0) / 16 + M ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS P 0) * pathSq R (-1) u (colS P 1) / 8 + M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 8 + M ip iq * M iq ip *
    path1 R (-5) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 8 - M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 + M ip iq * M iq ip *
    path1 R (-5) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 8 + M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + M iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 - M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS P 1) * pathSq R (-1) u (colS P 0) / 8 - M iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS P 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + M iq ip * M iq iq *
    path1 R (-5) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + M iq ip * M iq iq *
    path1 R 1 (rowS P 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 8 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 - M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + M iq ip * M iq iq *
    path1 R (-5) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * C ip iq *
    C iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip ip * C ip iq *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip * C ip iq *
    P ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C iq ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 - C ip ip * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16 + C ip iq * C iq ip *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq * C iq ip *
    P ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip iq * C iq ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip iq * C iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip iq * C iq ip *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip iq * C iq iq *
    P ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq iq *
    P iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip iq * C iq iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip iq * C iq iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C ip iq * P ip ip *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip iq * P iq ip *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C ip iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 + C ip iq * P iq ip *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C ip iq * P iq iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C iq ip * C iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 8 - C iq ip * P ip ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C iq ip * P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq ip * P ip iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C iq ip * P iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq iq * P ip ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 + C iq iq * P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C iq iq * P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C iq iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16 + C iq iq * P iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + P ip ip * P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip ip * P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip ip * P iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip iq * P iq ip *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + P ip iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 - P ip iq * P iq ip *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 - P ip iq * P iq iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P iq ip * P iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 - P iq ip * M ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 8) + ci ν * (-C ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 -
    C ip iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - C ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip iq * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 0) / 2 - C ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    C ip iq * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 + P iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + P iq iq * M iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P iq iq * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 1) / 2 + P iq iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 1) / 2 +
    P iq iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + P iq iq * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 1) / 2 - M ip iq * M iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 -
    M ip iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS P 0) / 4 - M ip iq * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS C 0) / 4 - M ip iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5)] (colS M 0) / 4 -
    M iq ip * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 1) / 2 - M iq ip * M iq iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 - M iq ip * M iq iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS P 1) / 2 - M iq ip * M iq iq *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS C 1) / 2 - M iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS P 1) / 2 -
    M iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5)]
    (colS M 1) / 2 - M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M iq ip * path1 R (-3) (rowS C 0) (colS M 1) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 + M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 - M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS C 1) / 2 - M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M iq ip * path1 R (-1) (rowS M 0) (colS C 1) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - M iq ip *
    path1 R (-3) (rowS M 0) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS P 0) / 6 - M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 - M iq ip * path1 R (-1) (rowS M 1) (colS C 1) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 - M iq ip *
    path1 R (-3) (rowS M 1) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS P 1) / 4 + M iq ip * path1 R 1 (rowS P 0) (colS P 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 - M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 0) / 2 - M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 + M iq ip * path1 R 1 (rowS P 1) (colS P 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2 R (-1)
    (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2 R
    (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2 R
    (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2
    R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2 R 1
    (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2 R
    (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 2 - M iq ip * pathSq R (-1) u (colS C 0) * path2
    R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 + M iq ip * pathSq R (-1) u (colS M 1) *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS P 1) / 2 + M iq ip * pathSq R (-1) u (colS M 1) *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS C 1) / 2 + M iq ip * pathSq R (-1) u (colS M 1) *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS P 1) / 2 + M iq ip * pathSq R (-1) u (colS M 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS C 1) / 2 + M iq ip *
    pathSq R (-1) u (colS M 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS P 1) / 2 + M iq ip *
    pathSq R (-1) u (colS M 1) * path2 R (-1) (-3) (rowS P 1) P.toBlocks₂₂ (colS M 1) / 2 -
    M iq ip * pathSq R (-1) u (colS P 0) * path2 R (-3) (-3) (rowS C 0) C.toBlocks₂₂
    (colS M 1) / 4 - M iq ip * pathSq R (-1) u (colS P 0) * path2 R (-3) (-1) (rowS C 0)
    M.toBlocks₂₂ (colS C 1) / 4 - M iq ip * pathSq R (-1) u (colS P 0) * path2 R (-1) (-1)
    (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 - M iq ip * pathSq R (-1) u (colS P 0) * path2 R (-1) 1
    (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 - M iq ip * pathSq R (-1) u (colS P 0) * path2 R (-1)
    (-3) (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 - M iq ip * pathSq R (-1) u (colS P 0) * path2 R
    (-5) (-3) (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 - M iq ip * pathSq R (-1) u (colS P 1) * path2
    R (-3) (-3) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 2 - M iq ip * pathSq R (-1) u (colS P 1) *
    path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS C 1) / 2 - M iq ip *
    pathSq R (-1) u (colS P 1) * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS C 1) / 2 -
    M iq ip * pathSq R (-1) u (colS P 1) * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 2 -
    M iq ip * pathSq R (-1) u (colS P 1) * path2 R (-1) (-3) (rowS M 1) P.toBlocks₂₂
    (colS M 1) / 2 - M iq ip * pathSq R (-1) u (colS P 1) * path2 R (-5) (-3) (rowS P 1)
    M.toBlocks₂₂ (colS M 1) / 2 + C ip iq * C iq ip * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C ip iq * C iq ip * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C ip iq * C iq ip * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C ip iq * C iq ip * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C ip iq *
    C iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    C ip iq * C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 0) / 2 + C ip iq * C iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + C ip iq * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + C ip iq * C iq iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + C ip iq * C iq iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + C ip iq * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 + C ip iq *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 -
    C ip iq * P ip ip * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C ip iq * P ip ip * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 + C ip iq * P ip ip * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 + C ip iq * P ip ip * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip iq * P ip ip * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip iq * P ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip iq *
    P iq iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip iq * P iq iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 - C ip iq * P iq iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 - C ip iq * P iq iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip iq * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 + C ip iq * M iq ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 - C iq ip * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq ip * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C iq ip * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C iq ip * P ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C iq ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C iq ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 1) / 2 + C iq ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq iq ^ (2 : ℕ) * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 1) / 2 - C iq iq * P iq iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 - C iq iq * P iq iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - C iq iq ^ (2 : ℕ) *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS P 0) / 4 + C iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 0) / 4 +
    C iq iq * M ip iq * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS C 0) / 4 + C iq iq * M ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 + C iq iq * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - C iq iq ^ (2 : ℕ) * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS P 1) / 2 + C iq iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS P 1) / 2 + C iq iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS C 1) / 2 +
    C iq iq * M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 1) / 2 + C iq iq * M iq ip * M iq iq * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 + C iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C iq iq *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 -
    C iq iq * M iq ip * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + C iq iq * M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 1) / 2 + C iq iq * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C iq iq * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 + C iq iq *
    M iq ip * path1 R (-1) (rowS M 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    C iq iq * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 - C iq iq * M iq ip * path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 1) / 2 + C iq iq * M iq ip * pathSq R (-1) (rowS C 0) (colS C 1) *
    pathSq R (-1) u (colS C 0) / 2 + C iq iq * M iq ip * pathSq R (-1) u (colS P 0) *
    pathSq R (-3) (rowS C 0) (colS M 1) / 4 - C iq iq * M iq ip * pathSq R (-1) u (colS M 1) *
    pathSq R 1 (rowS C 1) (colS P 1) / 2 + C iq iq * M iq ip * pathSq R (-1) u (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 2 + C iq iq * M iq ip * pathSq R (-1) u (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C iq iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 2 + C iq iq * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 4 + C iq iq * M iq ip *
    pathSq R (-1) u (colS P 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 + C iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 2 - P ip ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 0) / 2 - P ip ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip *
    M iq ip * path1 R (-1) (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + P ip ip * M iq ip * path1 R (-3) (rowS P 0) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - P ip iq * P iq ip * M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS M 1) / 4 - P ip iq * P iq ip * M iq ip * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 + P ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 + P ip iq * M ip ip * M iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 0) / 2 + P ip iq * M ip ip * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 0) / 2 + P ip iq * M ip ip * M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 0) / 2 + P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 + P ip iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 +
    P ip iq * M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - P ip iq * M ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS P 0) / 4 - P ip iq * M iq ip ^ (2 : ℕ) * M iq iq * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS P 1) / 2 + P ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 - P ip iq *
    M iq ip * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 +
    P ip iq * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 + P ip iq * M iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 0) / 4 - P ip iq * M iq ip * path1 R 3 (rowS M 1) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 1) / 2 + P ip iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 - P ip iq *
    M iq ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 +
    P ip iq * M iq ip * pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 2 -
    P ip iq * M iq ip * pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 +
    P ip iq * M iq ip * pathSq R (-1) u (colS C 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 -
    P ip iq * M iq ip * pathSq R (-1) u (colS M 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 -
    P ip iq * M iq ip * pathSq R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 2 +
    P ip iq * M iq ip * pathSq R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 4 +
    P ip iq * M iq ip * pathSq R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 2 +
    P iq ip * M ip iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) / 4 + P iq ip * M ip iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) / 4 + P iq ip * M ip iq * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 + P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * M ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip *
    M iq ip * path1 R (-3) (rowS C 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    P iq ip * M iq ip * path1 R (-1) (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 - P iq iq * M iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - P iq iq * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 1) / 2 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + P iq iq *
    M iq ip * path1 R (-3) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    P iq iq * M iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - P iq iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 1) / 2 + P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq iq *
    M iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    P iq iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + M ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 - M ip ip * M iq ip * path1 R 1 (rowS P 0) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 + M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + M ip iq *
    M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 +
    M ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 + M ip iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS P 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + M ip iq *
    M iq ip * path1 R (-3) (rowS P 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    M ip iq * M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 0) / 4 - M iq ip * M iq iq * path1 R 1 (rowS C 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + M iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS P 1) / 2 + M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M iq ip *
    M iq iq * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - M iq ip * M iq iq * path1 R (-1) (rowS P 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + M iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 - C ip ip *
    C ip iq * P ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * C ip iq * P iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip * C iq ip * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip * P ip iq * M ip ip * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 - C ip iq * C iq ip * C iq iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) - C ip iq * C iq iq * P ip ip * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip iq * C iq iq * P iq iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip * C iq iq * P ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 1) / 2 - C iq ip * P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq *
    P ip iq * M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 0) / 2 -
    C iq iq * P iq ip * M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) / 2) + (M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) + M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) + M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) + M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) +
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) + M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS P 1) + M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) + M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)]
    (colS M 1) + M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) + M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) + M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) + M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), P.toBlocks₂₂, R (-5), M.toBlocks₂₂, R (-3)] (colS M 1) -
    C iq iq ^ (3 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)]
    (colS C 1) + C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1]
    (colS P 1) + C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + C iq iq ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) + C iq iq ^ (2 : ℕ) *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) +
    C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) + C iq iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq ^ (2 : ℕ) * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + C iq iq ^ (2 : ℕ) * M iq ip *
    pathW u [R (-1), R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    C iq iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C iq iq * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) -
    C iq iq * M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - C iq iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) -
    C iq iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - C iq iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C iq iq *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq * M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) -
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C iq iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) -
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) - C iq iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) -
    P ip iq ^ (2 : ℕ) * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) + P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS P 1) + P ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), R (-3)] (colS M 1) + P ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) +
    P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) + P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) + P ip iq * M iq ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + P ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - P ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - P ip iq * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - P ip iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - P ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - P ip iq * M iq ip * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) - P ip iq * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - P ip iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    P ip iq * M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) - P ip iq * M iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - P ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - P ip iq * M iq ip *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) -
    P ip iq * M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3), M.toBlocks₂₂, R (-1)]
    (colS M 0) - P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - P ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) - P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) -
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) - P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - P ip iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) +
    M iq ip ^ (2 : ℕ) * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) - M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - M iq ip * path1 R 1 (rowS C 0) (colS P 1) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - M iq ip *
    path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * path1 R (-1) (rowS C 1) (colS C 1) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * path1 R 1 (rowS M 1) (colS P 1) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + M iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip *
    path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * path1 R (-3) (rowS P 1) (colS M 1) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * path2 R 1 1
    (rowS C 0) C.toBlocks₂₂ (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - M iq ip *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - M iq ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - M iq ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂
    (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * path2 R 1 (-1)
    (rowS M 1) P.toBlocks₂₂ (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip *
    path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) - M iq ip * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - M iq ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) - M iq ip * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - M iq ip * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - M iq ip * path2 R (-1)
    (-3) (rowS P 0) P.toBlocks₂₂ (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * P ip iq * M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) - C ip ip ^ (2 : ℕ) * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C ip ip * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C ip ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) - 2 * C iq iq * P ip iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C iq iq ^ (2 : ℕ) * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) + C iq iq * P ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1), R (-1)] (colS M 0) + C iq iq * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1, R 1] (colS C 0) + C iq iq * P ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) + C iq iq * P ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) + C iq iq *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    C iq iq * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C iq iq * M iq ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + 2 * C iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + 2 *
    C iq iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) + C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + 2 * C iq iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq * M iq ip * pathSq R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) + C iq iq * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C iq iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) + P ip iq *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS M 0) + P ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    P ip iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) + P ip iq * M iq ip * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    P ip iq * M iq ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) + P ip iq * M iq ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip * pathSq R 3 (rowS M 0) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathSq R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip *
    C iq iq * P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1s5 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s5 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = M iq ip • cjS 1 (resC4p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s5_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1s5 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (M iq ip • cjS 1 (resC4p1 ν R C P M)) (Sum.inr y) := by
  rw [c5m1s5, cjS_resC4p1 ν R C P M hR hC hP, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resA2 ν R C P M • resC3m1 ν R C P M`, expanded**
(200 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`, distributed
into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`;
read as `(A₊)_pp · c5m1p6` in `resA6x5b` and `C_qp · c5m1p6` in `resB6x2d`. -/
def c5m1p6 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M iq iq / 32 - C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * M ip iq / 32 - C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 -
    C ip ip * C iq ip * P iq ip * M ip iq ^ (2 : ℕ) / 64 + C ip iq * C iq ip ^ (2 : ℕ) * C iq iq *
    M ip iq / 32 + C ip iq ^ (2 : ℕ) * C iq ip * C iq iq * M iq ip / 32 + C ip iq * C iq ip *
    P ip ip * M ip ip ^ (2 : ℕ) / 64 + C iq ip * C iq iq * P iq ip * M ip iq ^ (2 : ℕ) / 64 -
    P iq ip ^ (2 : ℕ) * M ip ip * M ip iq ^ (2 : ℕ) / 128 + P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) *
    M iq iq / 128 + C ip iq * C iq ip * P ip ip * M ip iq * M iq ip / 128 + C ip iq * C iq ip *
    P ip iq * M ip ip * M iq ip / 16 - C ip iq * C iq ip * P ip iq * M iq ip * M iq iq / 16 -
    C ip iq * C iq ip * P iq ip * M ip ip * M ip iq / 64 + C ip iq * C iq ip * P iq ip * M ip iq *
    M iq iq / 32 + P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * M ip iq / 128 + P ip ip * P iq ip *
    M ip iq ^ (2 : ℕ) * M iq ip / 256 - C ip ip * C ip iq * P iq ip * M ip iq * M iq ip / 64 +
    C ip iq * C iq iq * P iq ip * M ip iq * M iq ip / 64 + P ip iq * P iq ip * M ip ip * M ip iq *
    M iq ip / 32 - P ip iq * P iq ip * M ip iq * M iq ip * M iq iq / 32) + ci ν ^ (4 : ℕ) *
    (C ip iq * C iq ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 1) / 16 + C ip iq ^ (2 : ℕ) *
    C iq ip * path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip iq * C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C ip iq ^ (2 : ℕ) * C iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * C iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 - C ip iq * C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip iq * C iq ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip iq * C iq ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C iq ip * C iq iq * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C iq ip * C iq iq * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C iq ip * C iq iq * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 32 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 32 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 32 + C iq ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 32 + P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 1) / 32 + P iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS M 1) / 64 + P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + P iq ip * M ip iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - C ip ip * C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 - C ip ip * C ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip ip * C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * C iq iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 + C ip iq * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS M 0) / 32 - P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 + P ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + P ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + P ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 - P ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + P ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + P ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - P ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - P ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 32 - P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS P 0) / 32 - P iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 32 + P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 + P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 32 + P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + P iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 32 + P iq ip * M ip iq * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 32 + P iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 32) + ci ν ^ (3 : ℕ) * (C ip iq * C iq ip * path2 R (-1)
    (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * C iq ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂
    (colS C 0) / 8 + C ip iq * C iq ip * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 +
    C ip iq * C iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq ip *
    path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) ^ (2 : ℕ) / 8 + M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) ^ (2 : ℕ) / 8 + M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) ^ (2 : ℕ) / 8 + C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 1 (rowS C 0) (colS C 0) / 8 + C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 + C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq ip *
    path1 R (-1) (rowS C 0) (colS M 1) * path1 R (-1) (rowS P 0) (colS M 0) / 8 + C iq ip *
    path1 R 1 (rowS M 0) (colS C 1) * path1 R 3 (rowS M 0) (colS P 0) / 8 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 1) / 8 - C ip ip * C ip iq *
    C iq ip * pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * C ip iq * C iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip iq * C iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C ip iq * C iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C ip iq * C iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C ip iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + P ip ip * path1 R 1 (rowS M 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS M 0) / 8 - P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - P ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 - P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - P ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + P iq ip * M ip iq * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) / 16 + P iq ip * M ip iq * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS C 0) / 16 + P iq ip * M ip iq * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 16 +
    P iq ip * M ip iq * path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 16 + P iq ip * M ip iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 16 + P iq ip * M ip iq * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 16 + P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS M 1) / 16 + P iq ip * path1 R 1 (rowS M 0) (colS M 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS M 1) / 16 - M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 4 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 4 - M ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 - M ip ip * path1 R 1 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 4 - M ip ip * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + M ip iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M ip iq * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + M ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M ip iq * path1 R 3 (rowS M 0) (colS P 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + M iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip * P iq ip * M ip iq *
    pathSq R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * P iq ip * M ip iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 16 - P iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 16 - P iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 16 - P iq ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 16) + ci ν ^ (2 : ℕ) * (path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) * path2
    R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 3
    (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) * path2 R 1 (-1)
    (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS C 0) * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R (-1) 1
    (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 1
    (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 3
    (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R 1 (-1)
    (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + path1 R 3 (rowS M 0) (colS P 0) * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-1) 1
    (rowS C 0) M.toBlocks₂₂ (colS C 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 1
    (rowS M 0) C.toBlocks₂₂ (colS C 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 3
    (rowS M 0) M.toBlocks₂₂ (colS P 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R 1 (-1)
    (rowS M 0) P.toBlocks₂₂ (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 0) * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 4 - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1p6` is the critical row `p` of c₅(−1) for its term**: `c5m1p6 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resA2 ν R C P M • resC3m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p6_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1p6 ν R C P M = solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) ip := by
  rw [c5m1p6, resC3m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA2, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resA2 ν R C P M • resC3m1 ν R C P M`, dotted with a
row vector `u`, expanded** (295 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5c` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x2e`. -/
def c5m1s6 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (-C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 1) / 8 +
    C ip iq * C iq ip ^ (2 : ℕ) * C iq iq * pathSq R (-1) u (colS M 1) / 8 + C ip iq * C iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS P 0) / 16 - C ip iq * C iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq ^ (2 : ℕ) * C iq ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 - C iq ip * P iq ip * M ip iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 16 - P iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 + P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) u (colS P 0) / 32 - P iq ip * M ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 + P iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    pathSq R (-1) u (colS M 1) / 32 - C ip ip * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 + C ip iq * C iq ip * P ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip iq * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 + C ip iq * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 16 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + C ip iq * C iq ip * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) / 8 - C ip iq * C iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 32 - C ip iq * C iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 - C ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 16 + C iq ip * C iq iq * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 + P ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 16 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 16 + P iq ip * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 1) / 16 - P iq ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 16) + ci ν ^ (2 : ℕ) * (-C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C ip iq * C iq ip ^ (2 : ℕ) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 - P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 16 + P iq ip ^ (2 : ℕ) * M ip iq * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 16 + M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 0) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 - C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + C ip iq * C iq ip *
    P ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 4 + C ip iq * C iq ip *
    P iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 8 + C ip iq *
    C iq ip ^ (2 : ℕ) * M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 +
    C ip iq ^ (2 : ℕ) * C iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 -
    C ip iq * C iq ip ^ (2 : ℕ) * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 -
    C ip iq * C iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 +
    C ip iq * C iq ip * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq *
    C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + C ip iq * C iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip iq * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * C iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * C iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 8 + C iq ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 8 - C iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + P ip ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 8 + P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - P iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 8 - P iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 8 - P iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 8 - P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + P iq ip *
    M ip iq ^ (2 : ℕ) * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 16 - P iq ip *
    M ip iq * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 8 + P iq ip *
    M ip iq * path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 8 - P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 8 - P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 + P iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 8 - P iq ip * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 8 + P iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 8 + P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 8 + P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 8 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 8 - P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 + M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 1) / 4 + M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - M ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 16 - M ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 0) / 16 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - M iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 - M iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 1) / 4 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip ip * C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip ip * C iq ip *
    P iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 + C ip ip * P iq ip *
    M ip ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 - C ip iq * C iq ip *
    P iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip iq * C iq ip *
    P iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 + C ip iq * C iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C ip iq * C iq ip *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C ip iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 8 + C iq ip * P iq ip *
    M ip ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq ip * P iq ip *
    M ip iq * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - P iq ip * P iq iq *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 8 + P iq ip * M ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 8) + ci ν * (C ip iq *
    C iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C ip iq * C iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 + C ip iq * C iq ip * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq * C iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 2 + C ip iq * C iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip iq *
    C iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 2 +
    C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 +
    C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 0) / 2 + P ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS M 0) / 2 + P iq ip * M ip iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip * M ip iq * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq ip * M ip iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + P iq ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 +
    P iq ip * M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + P iq ip * M ip iq * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 +
    P iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS M 1) / 4 + P iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS M 1) / 4 - M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 -
    M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 2 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) u (colS C 0) / 2 + path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 2 -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) u (colS C 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 4 +
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS P 1) / 2 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 2 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 2 -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 0) (colS C 0) *
    pathSq R (-1) u (colS C 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 0) / 4 +
    path1 R 3 (rowS M 0) (colS P 0) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS P 1) / 2 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 4 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 2 +
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R (-1) (rowS P 1) (colS M 0) *
    pathSq R (-1) u (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * C iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * C iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C ip ip * C ip iq * C iq ip * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C ip ip * C ip iq * C iq ip *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C ip ip * C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 - C ip ip *
    C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C ip ip * C iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + C ip ip ^ (2 : ℕ) * P iq ip * M ip iq * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M ip iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M ip iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * P iq ip * M ip iq * pathW u
    [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * P iq ip * M ip iq *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + C ip ip *
    M ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 - C ip iq * C iq ip * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C ip iq * C iq ip * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C ip iq * C iq ip * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C ip iq * C iq ip * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C ip iq *
    C iq ip * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 -
    C ip iq * C iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - C ip iq * C iq ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - C ip iq * C iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) - C ip iq * C iq ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip iq * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C ip iq *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 +
    C ip iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 + C ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 + C iq ip * M ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    M iq iq * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C iq ip * M iq iq * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - P iq ip * M ip iq * M iq ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - P iq ip * M ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 -
    P iq ip * M ip iq * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - P iq ip * M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M ip iq * path1 R 3 (rowS M 0) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P iq ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P iq iq *
    M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    P iq iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 - P iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 1) / 2 + M ip iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 + M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 + M iq ip *
    M iq iq * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 2 +
    M iq ip * M iq iq * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 1) / 2 + M iq ip * M iq iq * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 1) / 2 + C ip ip * C ip iq * C iq ip * M iq ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip ip * P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq * C iq ip * C iq iq * M iq ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip iq * C iq ip * P ip iq * M iq ip *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq iq * P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 4 + P ip iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 4) +
    (-path1 R 1 (rowS C 0) (colS C 0) ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) +
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) + path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) +
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) + path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) +
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - C ip ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - C ip ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - 2 * path1 R 1 (rowS C 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS C 0) * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - 2 * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - 2 * path1 R (-1) (rowS P 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip * path1 R 1 (rowS C 0) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    P ip iq * M iq ip * path1 R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1s6 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s6 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = resA2 ν R C P M • resC3m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s6_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1s6 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resA2 ν R C P M • resC3m1 ν R C P M) (Sum.inr y) := by
  rw [c5m1s6, resC3m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA2, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)`,
expanded** (229 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`,
distributed into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers
of `(jν)⁻¹`; read as `(A₊)_pp · c5m1p7` in `resA6x5c` and `C_qp · c5m1p7` in `resB6x2e`. -/
def c5m1p7 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M ip ip / 32 - C ip iq ^ (2 : ℕ) *
    C iq ip ^ (2 : ℕ) * M iq iq / 32 - C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * M ip ip / 32 +
    C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * M iq iq / 32 + C ip ip * C iq ip * P ip iq *
    M ip ip ^ (2 : ℕ) / 32 + C ip ip * C iq ip * P ip iq * M iq iq ^ (2 : ℕ) / 32 - C ip iq *
    C iq ip * C iq iq ^ (2 : ℕ) * M ip ip / 32 + C ip iq * C iq ip * C iq iq ^ (2 : ℕ) *
    M iq iq / 32 + C ip iq * C iq ip * P ip ip * M ip ip ^ (2 : ℕ) / 64 + C ip iq * C iq ip *
    P ip ip * M iq iq ^ (2 : ℕ) / 64 - C ip iq * C iq ip * P iq iq * M ip ip ^ (2 : ℕ) / 32 -
    C iq ip * C iq iq * P ip iq * M ip ip ^ (2 : ℕ) / 32 - C iq ip * C iq iq * P ip iq *
    M iq iq ^ (2 : ℕ) / 32 - C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M ip iq / 64 +
    C iq ip ^ (2 : ℕ) * P ip iq * M ip iq * M iq iq / 64 + C ip ip * C ip iq * C iq ip * C iq iq *
    M ip ip / 16 - C ip ip * C ip iq * C iq ip * C iq iq * M iq iq / 16 - 3 * C ip ip * C iq ip *
    P ip ip * M ip ip * M ip iq / 128 + 3 * C ip ip * C iq ip * P ip ip * M ip iq * M iq iq / 128 -
    C ip ip * C iq ip * P ip iq * M ip ip * M iq iq / 16 + C ip ip * C iq ip * P iq iq * M ip ip *
    M ip iq / 32 - C ip ip * C iq ip * P iq iq * M ip iq * M iq iq / 32 - C ip iq * C iq ip *
    P ip ip * M ip ip * M iq iq / 32 - C ip iq * C iq ip * P ip iq * M ip ip * M iq ip / 16 +
    C ip iq * C iq ip * P ip iq * M iq ip * M iq iq / 16 + 3 * C ip iq * C iq ip * P iq ip *
    M ip ip * M ip iq / 64 - 3 * C ip iq * C iq ip * P iq ip * M ip iq * M iq iq / 64 + C ip iq *
    C iq ip * P iq iq * M ip ip * M iq iq / 32 + 3 * C iq ip * C iq iq * P ip ip * M ip ip *
    M ip iq / 128 - 3 * C iq ip * C iq iq * P ip ip * M ip iq * M iq iq / 128 + C iq ip * C iq iq *
    P ip iq * M ip ip * M iq iq / 16 - C iq ip * C iq iq * P iq iq * M ip ip * M ip iq / 32 +
    C iq ip * C iq iq * P iq iq * M ip iq * M iq iq / 32) + ci ν ^ (4 : ℕ) * (-C ip iq ^ (2 : ℕ) *
    C iq ip * path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq ^ (2 : ℕ) * C iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 1) / 16 - C iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 - C iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 + C ip ip ^ (2 : ℕ) * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip ^ (2 : ℕ) * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C ip ip * C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C ip ip * C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip iq * C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip iq * C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS P 1) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 1) / 16 - C iq ip * C iq iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C iq ip * C iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C iq ip * C iq iq * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * P ip ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 32 + C iq ip * P ip ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 32 - C iq ip * P ip ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS M 1) / 32 - C iq ip * P ip ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 1) / 32 - C iq ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 - C iq ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 + C iq ip * P ip iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 + C iq ip * P ip iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + C iq ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C iq ip * P ip iq * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C iq ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * P ip iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C iq ip * P iq iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq ip * P iq iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 + C iq ip * P iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 1) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 - C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 - C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + C iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS C 0) (colS P 1) / 16 + C iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 1) / 16 + C iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS C 1) / 16 + C iq ip * M ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 1) / 16 - C iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS P 0) / 32 + C iq ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C iq ip * M ip iq * M iq iq *
    path1 R (-3) (rowS P 0) (colS C 0) / 32 + C iq ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C ip ip * C ip iq * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * C ip iq * C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + 3 * C ip ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 + 3 * C ip ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - C ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip iq * P ip ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 - C ip iq * P ip ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + C ip iq * P ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 + C ip iq * P ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + C ip iq * P ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip iq * P ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - 3 * C ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 32 - 3 * C ip iq * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 32 + C ip iq * P iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C ip iq * P iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - 3 * C iq iq * P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - 3 * C iq iq * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 + C iq iq * P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C iq iq * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C iq iq * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C iq iq * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C iq iq * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 + C iq iq * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 16) + ci ν ^ (3 : ℕ) * (-C iq ip * M ip ip * path2 R (-1) (-1)
    (rowS C 0) C.toBlocks₂₂ (colS C 1) / 8 - C iq ip * M ip ip * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS P 1) / 8 - C iq ip * M ip ip * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂
    (colS M 1) / 8 - C iq ip * M ip ip * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 -
    C iq ip * M ip ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 - C iq ip * M ip ip *
    path2 R (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 - C iq ip * M ip ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 1) / 8 + C iq ip * M iq iq * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS C 1) / 8 + C iq ip * M iq iq * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS P 1) / 8 + C iq ip * M iq iq * path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 +
    C iq ip * M iq iq * path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 + C iq ip * M iq iq *
    path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 + C iq ip * M iq iq * path2 R (-3) (-3)
    (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * M iq iq * path2 R (-3) (-1) (rowS P 0)
    M.toBlocks₂₂ (colS C 1) / 8 - C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - C ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq * path1 R (-1) (rowS C 0) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 1) / 8 - C ip iq * path1 R 1 (rowS M 0) (colS P 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    path1 R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * path1 R (-3) (rowS P 0) (colS M 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * path1 R (-3) (rowS P 1) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq ip * C iq iq * M ip ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C iq ip * C iq iq * M ip ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C iq ip * C iq iq * M ip ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - C iq ip * C iq iq * M iq iq *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 - C iq ip * C iq iq * M iq iq *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 - C iq ip * C iq iq * M iq iq *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + C iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 + C iq iq * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS C 0) (colS M 1) / 16 - P ip ip * path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - P ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 0) (colS C 1) / 16 - P ip ip * path1 R (-1) (rowS M 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C iq ip * P ip iq * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C iq ip * P ip iq * M iq iq *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C iq ip * P ip iq * M iq iq *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 + P ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + P ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS C 1) (colS M 1) / 8 + P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS C 1) / 8 - P ip iq * path1 R (-3) (rowS C 1) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - P ip iq * path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq iq * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 + P iq iq * path1 R (-1) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 1) / 8 + P iq iq * path1 R 1 (rowS M 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS P 1) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS C 1) / 8 + M ip ip * path1 R (-1) (rowS P 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - M ip iq * path1 R (-1) (rowS C 0) (colS P 0) *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - M ip iq * path1 R (-1) (rowS C 0) (colS P 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS C 1) (colS P 1) / 8 + M ip iq * path1 R 1 (rowS C 1) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 0) / 16 + M ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 1) / 8 - M ip iq * path1 R (-3) (rowS P 0) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + M ip iq * path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - M iq iq * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - M iq iq * path1 R (-1) (rowS C 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS C 1) / 8 - M iq iq * path1 R (-3) (rowS P 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) / 8) + ci ν ^ (2 : ℕ) * (path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R (-1) (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) * path2
    R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS C 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) * path2 R
    (-3) (-3) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 4 + path1 R (-1) (rowS C 1) (colS M 0) * path2 R
    (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R
    (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS C 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R
    (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R (-1)
    (-3) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 1
    (rowS M 0) C.toBlocks₂₂ (colS P 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R 1 (-1)
    (rowS M 0) P.toBlocks₂₂ (colS C 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R (-3) (-3)
    (rowS P 0) C.toBlocks₂₂ (colS M 1) / 4 + path1 R 1 (rowS M 1) (colS C 0) * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS C 1) / 4 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS C 1) / 4 - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS P 1) / 4 - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 0) (colS M 1) / 4 - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4 - P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 0) (colS M 0) / 4 - P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 0) (colS C 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1p7` is the critical row `p` of c₅(−1) for its term**: `c5m1p7 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p7_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1p7 ν R C P M = solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) ip := by
  rw [c5m1p7, (cjS_one _).trans (cj_resC3p1 ν R C P M hR hC hP), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB2, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)`, dotted
with a row vector `u`, expanded** (269 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5c` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x2e`. -/
def c5m1s7 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (-C ip iq * C iq ip * M ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS P 0) / 16 +
    C ip iq * C iq ip * M iq iq ^ (2 : ℕ) * pathSq R (-1) u (colS P 0) / 16 + C iq ip * P ip iq *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS C 0) / 8 + C iq ip ^ (2 : ℕ) * P ip iq * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 + C iq ip * P ip iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 8 - C iq ip ^ (2 : ℕ) * P ip iq * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 - C iq ip ^ (2 : ℕ) * M ip ip * M ip iq *
    pathSq R (-1) u (colS P 1) / 16 + C iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 1) / 16 - C ip ip * C ip iq * C iq ip * M ip ip *
    pathSq R (-1) u (colS C 0) / 8 + C ip ip * C ip iq * C iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * C iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip ip * C iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 + C ip iq * C iq ip * C iq iq * M ip ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq * C iq ip * C iq iq * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip iq * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 - C ip iq * C iq ip * M ip ip * M iq ip *
    pathSq R (-1) u (colS P 1) / 8 + C ip iq * C iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 + C iq ip * C iq iq * M ip ip * M ip iq *
    pathSq R (-1) u (colS P 0) / 32 - C iq ip * C iq iq * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 32 - C iq ip * P ip ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 16 + C iq ip * P ip ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS C 0) / 16 - C iq ip * P ip iq * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 4 + C iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 8 - C iq ip * P iq iq * M ip iq * M iq iq *
    pathSq R (-1) u (colS C 0) / 8) + ci ν ^ (2 : ℕ) * (-C iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 - C iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + C ip ip * C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 + C ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 16 - C ip iq *
    C iq ip ^ (2 : ℕ) * M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 + C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 + C ip iq *
    C iq ip * M ip ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 + C ip iq *
    C iq ip ^ (2 : ℕ) * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip iq *
    C iq ip * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 0) / 4 - C ip iq *
    C iq ip * M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 4 - C ip iq *
    C iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 4 - C ip iq *
    C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq *
    C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * P iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + C ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 + C ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + C ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + C iq ip * C iq iq *
    M iq iq ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 - C iq ip * P ip iq *
    M ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C iq ip ^ (2 : ℕ) *
    P ip iq * M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C iq ip ^ (2 : ℕ) *
    P ip iq * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C iq ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * P iq iq * M ip ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 - C iq ip * P iq iq * M ip ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * P iq iq * M iq iq * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 4 + C iq ip * P iq iq * M iq iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 4 + C iq ip * M ip ip * M ip iq * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 + C iq ip * M ip ip * M ip iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 + C iq ip * M ip ip * M iq iq * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 4 + C iq ip * M ip ip * M iq iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 4 + C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 - C iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 + C iq ip * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 + C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * M ip iq *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 8 - C iq ip * M ip iq *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 8 + C iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 8 + C iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 8 - C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M iq iq *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + C iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * M iq iq *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 - C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 - C iq ip * M iq iq *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 - C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 - C iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - C iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 16 + P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 8 + P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 8 - P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * C iq ip * C iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 + C ip iq * C iq ip * C iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C ip iq * C iq ip * P ip ip *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip * P ip ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip * P iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip iq * C iq ip * P iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C iq ip * C iq iq * P iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C iq ip * C iq iq * P iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 4 - C iq ip * C iq iq * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 - C iq ip * C iq iq * M ip ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 1) / 4 + C iq ip * C iq iq * M ip iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 8 + C iq ip * P ip iq * M ip ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 4 - C iq ip * P iq ip * M ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C iq ip * P iq ip * M ip iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8) + ci ν * (-C ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 0) / 2 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 0) / 2 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 0) / 2 - C iq ip * M ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * M ip ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip * M ip ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq ip *
    M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 -
    C iq ip * M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 - C iq ip * M ip ip * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 - C iq ip * M ip ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 +
    C iq ip * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) / 2 + C iq ip * M iq iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + C iq ip * M iq iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip * M iq iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    C iq ip * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 1) / 2 + P iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 + P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 1) / 2 + P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 1) / 2 - M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS C 0) / 4 - M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS P 0) / 4 - M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS C 0) / 4 - M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS P 1) / 2 - M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS C 1) / 2 - M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS P 1) / 2 - M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS C 1) / 2 - path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) u (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS C 0) (colS M 1) *
    pathSq R (-1) u (colS P 0) / 4 - path1 R (-3) (rowS C 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 4 +
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R 1 (rowS C 1) (colS P 1) *
    pathSq R (-1) u (colS M 1) / 2 + path1 R 1 (rowS C 1) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS C 1) (colS M 1) *
    pathSq R (-1) u (colS P 1) / 2 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS M 0) (colS C 1) *
    pathSq R (-1) u (colS P 0) / 4 - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 2 -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) *
    pathSq R (-1) u (colS C 0) / 2 + path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 2 -
    path1 R (-3) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) u (colS P 1) / 2 - path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 2 -
    path1 R (-1) (rowS M 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) u (colS P 0) / 4 - path1 R (-1) (rowS M 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 2 -
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) u (colS C 0) / 2 + path1 R (-1) (rowS P 1) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 2 + C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C ip iq *
    C iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C ip iq * C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 0) / 2 + C ip iq * C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 0) / 2 + C ip iq * P ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip iq *
    P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - C iq ip * C iq iq ^ (2 : ℕ) * M ip ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * C iq iq * M ip ip * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 + C iq ip * C iq iq * M ip ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 + C iq ip * C iq iq * M ip ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 + C iq ip * C iq iq * M ip ip *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip * C iq iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip *
    C iq iq * M ip ip * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    C iq ip * C iq iq ^ (2 : ℕ) * M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * C iq iq * M iq iq * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 2 - C iq ip * C iq iq * M iq iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) / 2 - C iq ip * C iq iq * M iq iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 2 - C iq ip * C iq iq * M iq iq *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * C iq iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 +
    C iq ip * P ip iq * M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) / 2 + C iq ip * P ip iq * M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) / 2 + C iq ip * P ip iq * M ip ip * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C iq ip * P ip iq * M ip ip * pathW u
    [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip * P ip iq * M iq iq * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 2 - C iq ip * P ip iq * M iq iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) / 2 - C iq ip * P ip iq * M iq iq *
    pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - C iq ip * P ip iq *
    M iq iq * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - C iq ip *
    P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 1) / 2 -
    C iq ip * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 1) / 2 + C iq ip * M ip ip * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + C iq ip * M ip ip * path1 R (-1) (rowS C 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip *
    M ip ip * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C iq ip * M ip ip * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * M iq iq * path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C iq ip * M iq iq * path1 R (-1) (rowS C 1) (colS C 1) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    M iq iq * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C iq ip * M iq iq * path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq iq * P iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 1) / 2 - C iq iq * P iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 1) / 2 + C iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 + C iq iq *
    M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS P 0) / 4 +
    C iq iq * M iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS P 1) / 2 + C iq iq * M iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS P 1) / 2 + P ip iq * M ip ip * path1 R (-1) (rowS C 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 0) / 2 + P iq ip *
    M ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 +
    P iq ip * M ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 - C ip ip * C iq ip * P ip iq * M ip ip * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * C iq ip * P ip iq * M iq iq * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * C iq iq * P ip iq * M ip ip * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip * C iq iq * P ip iq * M iq iq *
    pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2 + C iq ip * P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) / 2) +
    (path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) +
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS P 1) + path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) +
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) +
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) +
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS P 1) + path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) +
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS P 1) + path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) + path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) +
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) + C iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS P 1) - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - C iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C iq iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + C iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) -
    C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - C iq iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C iq iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1]
    (colS C 0) - P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - P ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) - P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - P ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) - P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    path1 R 1 (rowS C 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS C 1) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS C 1) * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - path1 R (-1) (rowS C 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) -
    path1 R 1 (rowS M 1) (colS C 0) * path1 R 1 (rowS M 1) (colS P 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - path1 R (-1) (rowS P 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    path1 R (-3) (rowS P 1) (colS M 1) * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + C ip ip * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u
    [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) +
    C iq iq * P ip iq * path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1), R (-1)] (colS M 0) + C iq iq * P ip iq * path1 R 1 (rowS M 1) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1), R (-1)] (colS C 1) +
    P ip iq * M iq ip * path1 R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1), R (-1)]
    (colS C 1)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1s7 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s7 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s7_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1s7 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resB2 ν R C P M • cjS 1 (resC3p1 ν R C P M)) (Sum.inr y) := by
  rw [c5m1s7, (cjS_one _).trans (cj_resC3p1 ν R C P M hR hC hP), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB2, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resA3 ν R C P M • resC2m1 ν R C P M`, expanded**
(156 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`, distributed
into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`;
read as `(A₊)_pp · c5m1p8` in `resA6x5c` and `C_qp · c5m1p8` in `resB6x2e`. -/
def c5m1p8 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C iq ip ^ (2 : ℕ) * P ip ip * M ip iq ^ (2 : ℕ) / 64 + C iq ip ^ (2 : ℕ) *
    P iq iq * M ip iq ^ (2 : ℕ) / 64 - C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * M ip iq / 32 -
    C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 - C ip ip * C iq ip * P iq ip *
    M ip iq ^ (2 : ℕ) / 128 + C ip iq * C iq ip ^ (2 : ℕ) * C iq iq * M ip iq / 32 +
    C ip iq ^ (2 : ℕ) * C iq ip * C iq iq * M iq ip / 32 - C ip iq ^ (2 : ℕ) * P iq iq *
    M iq ip ^ (2 : ℕ) / 32 + C iq ip * C iq iq * P iq ip * M ip iq ^ (2 : ℕ) / 128 +
    C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M ip iq / 32 - C ip iq * C iq ip * P ip ip * M ip iq *
    M iq ip / 64 + C ip iq * C iq ip * P ip iq * M ip ip * M iq ip / 32 - C ip iq * C iq ip *
    P iq ip * M ip ip * M ip iq / 64 - C ip iq ^ (2 : ℕ) * P iq ip * M ip ip * M iq ip / 64 +
    C ip iq * C iq ip * P iq ip * M ip iq * M iq iq / 64 + C ip iq ^ (2 : ℕ) * P iq ip * M iq ip *
    M iq iq / 64 - C ip iq * C iq ip * P iq iq * M ip iq * M iq ip / 64 - C ip ip * C ip iq *
    P iq ip * M ip iq * M iq ip / 128 + C ip iq * C iq iq * P iq ip * M ip iq * M iq ip / 128) +
    ci ν ^ (4 : ℕ) * (C iq ip ^ (2 : ℕ) * M ip iq * path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip *
    M ip iq ^ (2 : ℕ) * path1 R 3 (rowS C 1) (colS P 0) / 32 + C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * M ip iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C ip ip * C ip iq * C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * C ip iq * C iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS M 0) / 16 - 3 * C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - 3 * C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C iq ip * P ip ip * M ip iq *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + C iq ip * P iq ip * M ip iq *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - C ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 - C ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64 + C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 - C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 - C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + C ip iq * P iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + C ip iq * M ip iq * M iq ip *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip iq * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C iq iq * P iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 64 + C iq iq * P iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 64) + ci ν ^ (3 : ℕ) * (-P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) ^ (2 : ℕ) / 8 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) ^ (2 : ℕ) / 8 + C iq ip * M ip iq * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 + C iq ip * M ip iq * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 + C iq ip * M ip iq * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    C iq ip * M ip iq * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C iq ip * M ip iq *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + C iq ip * M ip iq * path2 R (-1) (-1)
    (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C iq ip * M ip iq * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) / 8 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 1) / 8 + C iq ip * path1 R 1 (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 1) / 8 + C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS M 1) / 8 + C iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 1) / 8 + C iq ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * C iq ip * M ip iq *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * C iq ip * M ip iq *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * C iq ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 - C ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 - C ip iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C ip iq * M iq ip * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M iq ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 8 + C ip iq * M iq ip * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip iq * M iq ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 8 + C ip iq * M iq ip *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M iq ip * path2 R (-1) (-1)
    (rowS P 0) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * M iq ip * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS M 0) / 8 + P ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 4 + P ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS C 0) / 8 + P ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS C 0) / 8 + P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS M 1) / 16 + P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + P iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS M 0) (colS C 1) / 16 + P iq ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS C 1) / 16 - M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS P 0) / 8 - M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 - M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C iq ip * M ip iq * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 - C iq ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + M ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 + M ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 + M ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 + M ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip ip * C ip iq * M iq ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip ip * C ip iq * M iq ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip ip * C ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8) + ci ν ^ (2 : ℕ) *
    (path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS C 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 4 -
    C ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) / 4 - C ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 - C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R 1 (rowS C 0) (colS C 0) / 4 - C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R 3 (rowS M 0) (colS P 0) / 4 - C ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 0) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R 1 (rowS C 0) (colS P 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R 1 (rowS C 0) (colS P 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 1) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1p8` is the critical row `p` of c₅(−1) for its term**: `c5m1p8 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resA3 ν R C P M • resC2m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p8_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1p8 ν R C P M = solveR ν R (-1) (resA3 ν R C P M • resC2m1 ν R C P M) ip := by
  rw [c5m1p8, resC2m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA3, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resA3 ν R C P M • resC2m1 ν R C P M`, dotted with a
row vector `u`, expanded** (240 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5d` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x3a`. -/
def c5m1s8 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (-C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 1) / 8 +
    C ip iq * C iq ip ^ (2 : ℕ) * C iq iq * pathSq R (-1) u (colS M 1) / 8 + C ip iq * P iq ip *
    M ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS C 0) / 16 - C iq ip ^ (2 : ℕ) * P ip ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 - C iq ip * P ip iq * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 8 + C iq ip ^ (2 : ℕ) * P ip iq * M ip ip *
    pathSq R (-1) u (colS M 1) / 8 + C iq ip ^ (2 : ℕ) * P iq iq * M ip iq *
    pathSq R (-1) u (colS M 1) / 16 + C ip ip * C ip iq * C iq ip * M ip ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 32 + C ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 32 - C ip iq * C iq ip * C iq iq * M ip ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq * C iq ip * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 1) / 16 + C ip iq * C iq ip * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 16 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - C ip iq * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 16 + C ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C iq ip * C iq iq * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 1) / 32 + C iq ip * P ip ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 16 - C iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 16 - C iq iq * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 0) / 32) + ci ν ^ (2 : ℕ) * (C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 + C iq ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 1) / 4 + C iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 + M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip ip ^ (2 : ℕ) *
    C ip iq * C iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq *
    C iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * C ip iq *
    C iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) *
    P iq ip * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 - C ip ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 16 - C ip ip * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 + C ip iq * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * C iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C ip iq * C iq ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C ip iq * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C ip iq * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C ip iq * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + C ip iq * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + C ip iq * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + C ip iq * P iq iq *
    M iq ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C ip iq * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip iq * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * P ip ip *
    M ip iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 - C iq ip * P ip ip *
    M ip iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * P ip ip *
    path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * P ip iq * M ip ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C iq ip * P ip iq * M ip ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C iq ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 1) / 8 + C iq ip * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 1) / 8 + C iq ip * P iq iq * M ip iq *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 8 + C iq ip * P iq iq * M ip iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 8 - C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * M ip ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 + C iq ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 8 + C iq ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 8 + C iq iq * P iq ip * M ip iq *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 16 + C iq iq * P iq ip * M ip iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 16 - P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - P ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 0) / 8 - P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 0) / 8 - M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 0) / 8 - M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 8 - C ip ip * C ip iq * C iq ip *
    C iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C ip iq * P iq ip *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C ip iq * P iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 + C ip ip * C ip iq * P iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip * C iq ip * P ip ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C iq ip * P ip iq *
    M ip ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C iq ip * P iq iq *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - C ip ip * C iq iq * P iq ip *
    M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 + C ip ip * P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16 - C ip iq * C iq ip * C iq iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq * P iq ip * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C ip iq * P iq ip * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + C iq ip * P ip ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq ip * P ip iq * M ip ip *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq ip * P iq iq * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq iq * P iq ip * M ip iq *
    M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16) + ci ν * (C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + C ip iq * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    C ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + C ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C iq ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + C iq ip * path1 R (-1) (rowS P 0) (colS M 1) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS P 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂
    (colS M 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂
    (colS C 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R (-1) (-1) (rowS P 0)
    C.toBlocks₂₂ (colS M 0) / 2 + C iq ip * pathSq R (-1) u (colS M 1) * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - P ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + P iq ip * path1 R 1 (rowS C 0) (colS M 1) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 +
    P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + P iq ip * path1 R 3 (rowS M 0) (colS C 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 - M ip ip *
    path1 R 1 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 +
    M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 + M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 + M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 2 + M ip ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 -
    M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 2 - M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 1
    (rowS C 0) C.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 3
    (rowS C 0) M.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R 1 (-1)
    (rowS C 0) P.toBlocks₂₂ (colS M 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R 3 3
    (rowS M 0) C.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R 3 1
    (rowS M 0) P.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R (-1)
    (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) / 2 - M ip ip * pathSq R (-1) u (colS C 0) * path2 R
    (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) / 2 + M ip iq * path1 R 3 (rowS C 1) (colS P 0) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 +
    M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) / 4 + M ip iq * path1 R 1 (rowS P 1) (colS C 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    C ip iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * C ip iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * C iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip *
    C iq ip * pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS C 0) (colS C 0) / 2 - C ip ip *
    C iq ip * pathSq R (-1) u (colS M 1) * pathSq R 3 (rowS M 0) (colS P 0) / 2 - C ip ip *
    C iq ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 2 - C ip ip *
    P ip ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    C ip ip * P ip ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + C ip ip * P ip ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P ip ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C ip ip * P iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip *
    M ip ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C ip ip * M ip ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - C ip ip * M ip ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C ip ip * M ip ip * pathSq R (-1) u (colS C 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 2 + C ip ip * M ip ip * pathSq R (-1) u (colS C 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 2 + C ip ip * M ip ip * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS C 0) / 2 - C ip ip * M ip iq * path1 R 3 (rowS C 1) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M ip iq * path1 R 1 (rowS P 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C ip iq *
    M iq ip * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C ip iq * M iq ip * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * M iq ip * path1 R 1 (rowS C 0) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq ip * path1 R 3 (rowS M 0) (colS P 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    M iq ip * pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS C 0) (colS P 1) / 2 - C iq ip *
    M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 1) / 2 - P ip ip *
    M iq ip * path1 R 1 (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    P ip ip * M iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + P ip ip * M iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 - P ip ip * M iq ip * path1 R 3 (rowS M 0) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P iq ip * M iq ip * path1 R 1 (rowS C 0) (colS M 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - P iq ip * M iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + M ip ip *
    M iq ip * path1 R 1 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    M ip ip * M iq ip * path1 R 3 (rowS C 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - M ip ip * M iq ip * path1 R 1 (rowS P 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + M ip ip * M iq ip * path1 R (-1) (rowS P 0) (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 + M ip ip * M iq ip * pathSq R (-1) u (colS C 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 2 + M ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) *
    pathSq R (-1) u (colS C 0) / 2 - M ip iq * M iq ip * path1 R 3 (rowS C 1) (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) / 4 - M ip iq * M iq ip * path1 R 1 (rowS P 1) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4) + (path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path2 R 1 3
    (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path2 R 3 3 (rowS M 0) C.toBlocks₂₂
    (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + path2 R 3 3 (rowS M 0)
    C.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path2 R 3 1
    (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + path2 R
    (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathSq R 1 (rowS C 0) (colS C 0) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) + C ip ip ^ (2 : ℕ) *
    pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip * pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - C ip ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * path2 R 1 3 (rowS C 0)
    M.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip * path2 R 1 (-1)
    (rowS C 0) P.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - C ip ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) -
    C ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - C ip ip * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - C ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) + M iq ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS P 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * pathSq R 1 (rowS C 0) (colS P 1) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    M iq ip ^ (2 : ℕ) * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) - M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * path2 R 1 3 (rowS C 0)
    M.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip * path2 R 1 (-1)
    (rowS C 0) P.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - M iq ip *
    path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) -
    M iq ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) - M iq ip * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - M iq ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathSq R 1 (rowS C 0) (colS C 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip *
    M iq ip * pathSq R 3 (rowS M 0) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) +
    C ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) + C ip ip * M iq ip * pathSq R (-1) (rowS P 0) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1s8 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s8 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = resA3 ν R C P M • resC2m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s8_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1s8 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resA3 ν R C P M • resC2m1 ν R C P M) (Sum.inr y) := by
  rw [c5m1s8, resC2m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA3, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)`,
expanded** (319 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`,
distributed into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers
of `(jν)⁻¹`; read as `(A₊)_pp · c5m1p9` in `resA6x5d` and `C_qp · c5m1p9` in `resB6x3a`. -/
def c5m1p9 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (C iq ip ^ (2 : ℕ) * P ip ip * M ip iq ^ (2 : ℕ) / 64 - C iq ip ^ (2 : ℕ) *
    P iq iq * M ip iq ^ (2 : ℕ) / 32 + C ip ip * C ip iq * C iq ip ^ (2 : ℕ) * M ip iq / 32 +
    C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 + C ip ip ^ (2 : ℕ) * C ip iq * C iq ip *
    M iq iq / 32 + C ip ip * C iq ip * P ip iq * M iq iq ^ (2 : ℕ) / 32 - C ip iq *
    C iq ip ^ (2 : ℕ) * C iq iq * M ip iq / 32 - C ip iq ^ (2 : ℕ) * C iq ip * C iq iq *
    M iq ip / 32 + C ip iq * C iq ip * C iq iq ^ (2 : ℕ) * M iq iq / 32 - C iq ip * C iq iq *
    P ip iq * M iq iq ^ (2 : ℕ) / 32 + P ip iq * P iq ip * M ip ip ^ (3 : ℕ) / 64 - P ip iq *
    P iq ip * M iq iq ^ (3 : ℕ) / 64 - C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M ip iq / 32 +
    C iq ip ^ (2 : ℕ) * P ip iq * M ip iq * M iq iq / 32 - C ip ip * C ip iq * C iq ip * C iq iq *
    M iq iq / 16 - C ip ip * C ip iq * P iq ip * M ip ip ^ (2 : ℕ) / 64 - C ip ip * C ip iq *
    P iq ip * M iq iq ^ (2 : ℕ) / 64 + C ip ip * C iq ip * P ip ip * M ip iq * M iq iq / 64 -
    C ip ip * C iq ip * P ip iq * M ip ip * M iq iq / 32 - C ip ip * C iq ip * P iq iq * M ip iq *
    M iq iq / 32 + C ip iq * C iq iq * P iq ip * M ip ip ^ (2 : ℕ) / 64 + C ip iq * C iq iq *
    P iq ip * M iq iq ^ (2 : ℕ) / 64 + C ip iq * C iq ip * P ip ip * M ip iq * M iq ip / 64 -
    C ip iq * C iq ip * P ip iq * M ip ip * M iq ip / 32 + C ip iq * C iq ip * P ip iq * M iq ip *
    M iq iq / 32 - C ip iq * C iq ip * P iq iq * M ip iq * M iq ip / 32 - C iq ip * C iq iq *
    P ip ip * M ip iq * M iq iq / 64 + C iq ip * C iq iq * P ip iq * M ip ip * M iq iq / 32 +
    C iq ip * C iq iq * P iq iq * M ip iq * M iq iq / 32 - P ip ip * P ip iq * M iq ip *
    M iq iq ^ (2 : ℕ) / 32 - P ip ip * P iq ip * M ip ip ^ (2 : ℕ) * M ip iq / 128 + P ip ip *
    P iq ip * M ip iq ^ (2 : ℕ) * M iq ip / 256 - P ip ip * P iq ip * M ip iq *
    M iq iq ^ (2 : ℕ) / 128 - P ip ip ^ (2 : ℕ) * M ip iq * M iq ip * M iq iq / 64 + 3 * P ip iq *
    P iq ip * M ip ip * M iq iq ^ (2 : ℕ) / 64 - 3 * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    M iq iq / 64 + P ip iq * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 32 + P ip iq * P iq iq *
    M iq ip * M iq iq ^ (2 : ℕ) / 16 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) * M ip iq / 64 -
    P iq ip * P iq iq * M ip iq ^ (2 : ℕ) * M iq ip / 128 + P iq ip * P iq iq * M ip iq *
    M iq iq ^ (2 : ℕ) / 64 + P iq iq ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 32 -
    P iq iq ^ (2 : ℕ) * M ip iq * M iq ip * M iq iq / 16 - C ip ip * C ip iq * P ip ip * M iq ip *
    M iq iq / 32 + C ip ip * C ip iq * P iq ip * M ip ip * M iq iq / 32 + C ip ip * C ip iq *
    P iq ip * M ip iq * M iq ip / 128 - C ip ip * C ip iq * P iq iq * M ip ip * M iq ip / 32 +
    C ip ip * C ip iq * P iq iq * M iq ip * M iq iq / 16 + C ip iq * C iq iq * P ip ip * M iq ip *
    M iq iq / 32 - C ip iq * C iq iq * P iq ip * M ip ip * M iq iq / 32 - C ip iq * C iq iq *
    P iq ip * M ip iq * M iq ip / 128 + C ip iq * C iq iq * P iq iq * M ip ip * M iq ip / 32 -
    C ip iq * C iq iq * P iq iq * M iq ip * M iq iq / 16 + P ip ip * P ip iq * M ip ip * M iq ip *
    M iq iq / 32 + P ip ip * P iq ip * M ip ip * M ip iq * M iq iq / 64 - P ip ip * P iq iq *
    M ip ip * M ip iq * M iq ip / 64 + P ip ip * P iq iq * M ip iq * M iq ip * M iq iq / 16 -
    P ip iq * P iq ip * M ip ip * M ip iq * M iq ip / 128 + P ip iq * P iq ip * M ip iq * M iq ip *
    M iq iq / 128 - 3 * P ip iq * P iq iq * M ip ip * M iq ip * M iq iq / 32 - P iq ip * P iq iq *
    M ip ip * M ip iq * M iq iq / 32) + ci ν ^ (4 : ℕ) * (-C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C iq ip ^ (2 : ℕ) * M ip iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C ip ip * C ip iq * C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip ip * C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip ip * C ip iq * C iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C ip ip * C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip iq * C iq ip * C iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip iq * C iq ip * C iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + C iq ip * C iq iq * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 - C iq ip * P ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 32 + C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 32 - C iq ip * P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) / 32 - P ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 32 - C iq ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C iq ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C iq ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C iq ip * P ip iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C iq ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C iq ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - P ip iq * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 1) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 1) / 32 + P iq ip * M iq iq ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 1) / 32 - C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - P iq iq ^ (2 : ℕ) * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + C ip ip * C ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + C ip ip * C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + C ip ip * C ip iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq iq * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - C ip iq * C iq iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * C iq iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip iq * C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * C iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip iq * C iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - C ip iq * C iq iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P ip ip * P ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS M 0) / 16 - P ip ip * P ip iq * M iq iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + P ip ip * P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 64 - P ip ip * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) / 64 + P ip ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + P ip ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 32 + P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 32 + P ip ip * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 32 - P ip ip * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 - P ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 - P ip ip * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 + P ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + P ip ip * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - P ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + P ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 - P ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - P ip iq * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + P ip iq * P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P ip iq * M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - P iq ip * P iq iq * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P iq ip * P iq iq * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - P iq ip * M ip ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - P iq ip * M ip iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 64 - P iq ip * M ip iq * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 64 - P iq ip * M ip iq * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 64 - P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - P iq iq * M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - P iq iq * M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 + P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 + P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + P iq iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + P iq iq * M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + P iq iq * M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P iq iq * M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - P iq iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS C 1) / 8 - P iq iq * M iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - P iq iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 0) (colS M 1) / 8) + ci ν ^ (3 : ℕ) * (-C iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 0) (colS M 0) / 8 + C iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R (-1) (rowS C 1) (colS M 1) / 8 - C iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 0) (colS C 0) / 8 + C iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * path1 R 1 (rowS M 1) (colS C 1) / 8 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R (-3) (rowS P 0) (colS M 1) / 8 + C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS M 0) (colS P 1) / 8 + C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R (-3) (rowS P 0) (colS M 1) / 8 - C iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 0) (colS P 1) / 8 - C iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 0) (colS C 0) / 8 + C iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * path1 R 1 (rowS M 1) (colS C 1) / 8 + C iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip ip ^ (2 : ℕ) *
    C ip iq * pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * C ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * C ip iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 - C ip ip * C ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 - C ip ip * C ip iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 -
    C ip ip * C ip iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - C ip ip * C ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - C ip ip * C ip iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 + C ip iq * C iq iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 +
    C ip iq * C iq iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + C ip iq * C iq iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip * M ip iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 16 - P ip ip * M ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 16 - P ip ip * M ip iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 16 -
    P ip ip * M ip iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 16 - P ip ip * M ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 16 - P ip ip * M ip iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 16 + P ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS M 0) / 8 + P ip ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS M 0) / 8 + P ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS M 0) / 8 + P ip iq * M ip ip * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 + P ip iq * M ip ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 + P ip iq * M ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 +
    P ip iq * M ip ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + P ip iq * M ip ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + P ip iq * M ip ip * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - P ip iq * M iq iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 - P ip iq * M iq iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 - P ip iq * M iq iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 -
    P ip iq * M iq iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 - P ip iq * M iq iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 - P ip iq * M iq iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - P iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS M 0) (colS M 0) / 16 + P iq ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS M 1) / 16 - P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + P iq ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS M 1) / 16 - P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + P iq ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS M 1) / 16 + P iq iq * M ip iq * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 8 + P iq iq * M ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 0) / 8 + P iq iq * M ip iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 8 +
    P iq iq * M ip iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 8 + P iq iq * M ip iq *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 8 + P iq iq * M ip iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 8 - P iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS C 1) (colS C 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS M 1) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 - M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - M ip ip * path1 R (-1) (rowS C 1) (colS C 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - M ip ip * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 1 (rowS M 1) (colS P 0) / 8 - M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 - M ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS M 1) (colS P 0) / 8 - M ip ip * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + M iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M iq iq * path1 R (-1) (rowS C 0) (colS C 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 + M iq iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M iq iq * path1 R 1 (rowS M 0) (colS P 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS P 1) / 8 + M iq iq * path1 R (-3) (rowS P 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R (-3) (rowS P 0) (colS M 1) / 8 - C ip ip * C ip iq * C iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * C ip iq * C iq iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * C ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C ip ip * C ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + C ip ip * C ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C ip ip * P ip ip * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 16 + C ip ip * P ip ip * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * P ip iq * M ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P ip iq * M ip ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 + C ip ip * P ip iq * M iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 + C ip ip * P ip iq * M iq iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip ip * P iq iq * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip ip * P iq iq * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + P ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 16 + P ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 16 + P ip ip * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 16 - P ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - P ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - P ip iq * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + P ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + P ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + P ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - P iq iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - P iq iq * M ip iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - P iq iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8) + ci ν ^ (2 : ℕ) *
    (path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-1) (rowS C 0) (colS C 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R 1 (rowS M 0) (colS P 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 4 +
    path1 R (-3) (rowS P 0) (colS M 1) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 -
    C ip ip * path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 -
    C ip ip * path1 R (-1) (rowS C 0) (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) (rowS C 1) (colS C 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R 1 (rowS M 1) (colS P 1) / 4 - M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1p9` is the critical row `p` of c₅(−1) for its term**: `c5m1p9 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p9_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1p9 ν R C P M = solveR ν R (-1) (resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)) ip := by
  rw [c5m1p9, (cjS_one _).trans (cj_resC2p1 ν R C P M hR hC hP), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB3, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)`, dotted
with a row vector `u`, expanded** (324 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5d` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x3a`. -/
def c5m1s9 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (C iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) * pathSq R (-1) u (colS P 0) / 16 -
    P iq ip * M iq iq ^ (3 : ℕ) * pathSq R (-1) u (colS P 1) / 16 + C ip ip * C iq ip *
    M iq iq ^ (2 : ℕ) * pathSq R (-1) u (colS P 1) / 8 + C ip iq * C iq ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq ^ (2 : ℕ) * C iq ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 16 - C ip iq * P iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 0) / 16 - C iq ip * C iq iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 8 - C iq ip ^ (2 : ℕ) * P iq iq * M ip iq *
    pathSq R (-1) u (colS M 1) / 8 + C iq ip ^ (2 : ℕ) * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 - P ip ip * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 8 + P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) / 16 + P iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 1) / 16 - P iq ip * M ip ip ^ (2 : ℕ) * M ip iq *
    pathSq R (-1) u (colS P 0) / 32 + P iq ip * M ip ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 8 - P iq ip * M ip ip ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) u (colS P 1) / 16 + P iq ip * M ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) u (colS P 0) / 64 - P iq ip * M ip iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 0) / 32 + P iq iq ^ (2 : ℕ) * M ip ip * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 - P iq iq ^ (2 : ℕ) * M iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 4 + P iq iq * M iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS P 1) / 4 + C ip ip * C ip iq * C iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip ip * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 + C ip ip * C iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 16 - C ip iq * C iq ip * C iq iq * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 - C ip iq * C iq ip * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 8 + C ip iq * C iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 16 + C ip iq * C iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 - C ip iq * P ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) / 32 - C ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 0) / 8 + C ip iq * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 0) / 4 + C iq ip * C iq iq * P iq iq * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 - C iq ip * C iq iq * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 16 + P ip ip * P iq iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 - P ip ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 16 - P iq ip * P iq iq * M ip ip * M iq iq *
    pathSq R (-1) u (colS M 1) / 8 - P iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 1) / 32 + P iq ip * M ip ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS P 0) / 16 + P iq ip * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 32 - P iq iq * M ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) / 16 - P iq iq * M ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) / 8 + P iq iq * M ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS P 0) / 8) + ci ν ^ (2 : ℕ) * (-C iq ip ^ (2 : ℕ) * M ip iq * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C iq ip ^ (2 : ℕ) * M ip iq * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C iq ip ^ (2 : ℕ) * M ip iq * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + P iq ip * M ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 8 + P iq ip * M ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 8 + P iq ip * M ip ip ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 8 + P iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 8 + P iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 8 + P iq ip * M iq iq ^ (2 : ℕ) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 8 - P iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 - M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS P 1) / 4 - M iq iq ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - C ip ip * C iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip ip * C iq ip *
    M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip ip * C iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip iq * C iq ip *
    M iq ip * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 + C ip iq * C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * C iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 0) / 8 - C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 0) / 8 + C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 + C ip iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 0) / 4 - C ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 4 + C iq ip ^ (2 : ℕ) *
    C iq iq * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq ip *
    C iq iq ^ (2 : ℕ) * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 +
    C iq ip ^ (2 : ℕ) * P ip iq * M ip iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 -
    C iq ip * P iq iq * path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 +
    C iq ip * P iq iq * path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 4 -
    C iq ip * P iq iq * path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + C iq ip *
    P iq iq * path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS M 1) / 4 + C iq ip * M ip iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 - C iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 0) / 8 + C iq ip * M ip iq *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 - C iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 0) / 8 + C iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - C iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 4 + C iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 - C iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 4 - C iq iq * P iq ip *
    M ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 - C iq iq * P iq ip *
    M iq iq ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 8 + P ip ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 - P ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + P ip ip * M iq ip * M iq iq *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P ip ip * M iq ip * M iq iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P ip ip * M iq ip * M iq iq * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - P ip iq * P iq ip *
    M ip ip ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - P ip iq * P iq ip *
    M iq iq ^ (2 : ℕ) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 8 - P iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS M 1) / 8 + P iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS M 1) / 8 - P iq ip * M ip ip * M iq iq *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - P iq ip * M ip ip * M iq iq *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - P iq ip * M ip ip * M iq iq * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 16 - P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 16 - P iq ip * M ip iq * M iq ip * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 16 + P iq ip * M ip iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 0) / 16 - P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 0) / 16 + P iq ip * M iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS P 1) / 8 - P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS P 1) / 8 + P iq iq * M ip ip * M iq ip *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq iq * M ip ip * M iq ip *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq iq * M ip ip * M iq ip * pathW
    u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - P iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 - P iq iq * M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + P iq iq * M ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 - P iq iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - P iq iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - P iq iq * M iq ip *
    M iq iq * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 + P iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 1) / 4 + P iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 1) / 4 + P iq iq * M iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 + P iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 4 + M ip ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 + M ip ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS P 0) / 8 + M ip ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + M ip ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS P 1) / 4 + M ip ip * M iq iq *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS P 1) / 4 + M ip ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 4 - M ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS P 0) / 8 - M ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS P 0) / 8 - M ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 8 + C ip ip * C iq ip *
    C iq iq * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C iq ip *
    P ip iq * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip iq * C iq ip *
    C iq iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C ip iq * C iq ip *
    P ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C iq ip * C iq iq *
    P ip iq * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - C iq iq * P ip ip *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq iq * P iq ip *
    M ip ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 16 - C iq iq * P iq iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq iq * P iq iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - P ip ip * P ip iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip iq * P iq ip *
    M ip ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip iq * P iq ip *
    M ip iq * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 16 - P ip iq * P iq iq *
    M ip ip * M iq ip * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip iq * P iq iq *
    M iq ip * M iq iq * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2) + ci ν * (-C ip iq *
    pathSq R (-1) u (colS C 0) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) / 2 -
    C ip iq * pathSq R (-1) u (colS C 0) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) / 2 -
    C ip iq * pathSq R (-1) u (colS C 0) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) / 2 -
    C ip iq * pathSq R (-1) u (colS C 0) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) / 2 -
    C ip iq * pathSq R (-1) u (colS C 0) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) / 2 -
    C ip iq * pathSq R (-1) u (colS C 0) * path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂
    (colS M 0) / 2 - C iq ip * path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * path1 R (-1) (rowS C 0) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + C iq ip * path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip * path1 R (-1) (rowS C 1) (colS M 1) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - C iq ip * path1 R 1 (rowS M 0) (colS C 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - C iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + C iq ip * path1 R 1 (rowS M 1) (colS C 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + P ip ip *
    path1 R 1 (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - P iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - P iq ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 + P iq ip * path1 R 1 (rowS M 1) (colS M 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 + P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 4 - P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - P iq iq * path1 R (-1) (rowS M 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R (-1) 1 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R 1 3 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R 1 (-1) (rowS M 1)
    P.toBlocks₂₂ (colS M 0) / 2 + P iq iq * pathSq R (-1) u (colS M 1) * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 - M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M ip ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) / 2 - M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 2 - M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M ip ip *
    path1 R 1 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 -
    M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 - M ip ip * path1 R (-3) (rowS P 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 - M ip ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 4 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R (-1) 1 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) / 4 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) / 4 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R 1 3 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 4 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R 1 (-1) (rowS M 1)
    P.toBlocks₂₂ (colS M 0) / 4 - M ip iq * pathSq R (-1) u (colS P 0) * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 4 + M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW u
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 +
    M iq iq * path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 + M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 2 + M iq iq * path1 R (-1) (rowS P 1) (colS M 0) *
    pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 2 + M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS M 0) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R (-1) 1 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R 1 3 (rowS M 1)
    M.toBlocks₂₂ (colS P 0) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R 1 (-1) (rowS M 1)
    P.toBlocks₂₂ (colS M 0) / 2 - M iq iq * pathSq R (-1) u (colS P 1) * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) / 2 + C ip ip * C ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 0) / 2 + C ip ip * C ip iq *
    pathSq R (-1) u (colS C 0) * pathSq R 1 (rowS M 1) (colS C 0) / 2 - C ip ip * P iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 1) / 2 - C ip ip * P iq iq *
    pathSq R (-1) u (colS M 1) * pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip ip * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 0) / 4 + C ip ip * M ip iq *
    pathSq R (-1) u (colS P 0) * pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS P 1) / 2 + C ip ip * M iq iq *
    pathSq R (-1) u (colS P 1) * pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 0) / 2 + C ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) * pathSq R 1 (rowS M 1) (colS P 1) / 2 + C ip iq * M iq ip *
    pathSq R (-1) u (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C iq ip * C iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq ip *
    C iq iq * path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C iq ip * C iq iq * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - C iq ip * C iq iq * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + C iq ip * P ip iq * path1 R (-1) (rowS C 0) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - C iq ip * P ip iq *
    path1 R (-1) (rowS C 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 + C iq ip *
    P ip iq * path1 R 1 (rowS M 0) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    C iq ip * P ip iq * path1 R 1 (rowS M 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - C iq iq * P ip ip * path1 R 1 (rowS M 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + C iq iq * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 4 - C iq iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 4 + C iq iq *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 +
    C iq iq * M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 + C iq iq * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) / 2 + C iq iq * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 - C iq iq *
    M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) / 2 -
    C iq iq * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) / 2 - P ip ip * P ip iq * path1 R 1 (rowS M 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + P ip iq * P iq ip * path1 R (-1) (rowS M 0) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 4 - P ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 4 + P ip iq *
    P iq iq * path1 R (-1) (rowS M 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 +
    P ip iq * M ip ip * path1 R (-1) (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 + P ip iq * M ip ip * path1 R 1 (rowS M 1) (colS P 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) / 2 + P ip iq * M ip ip * path1 R (-3) (rowS P 1) (colS M 0) * pathW
    u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 - P ip iq *
    M iq iq * path1 R 3 (rowS M 1) (colS P 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) / 2 -
    P ip iq * M iq iq * path1 R (-1) (rowS P 1) (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) / 2 - P iq iq * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-1) u (colS M 1) / 2 - P iq iq * M iq ip * pathSq R (-1) u (colS M 1) *
    pathSq R 1 (rowS M 1) (colS P 1) / 2 - P iq iq * M iq ip * pathSq R (-1) u (colS M 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 2 + M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS P 0) / 4 + M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) * pathSq R 1 (rowS M 1) (colS P 1) / 4 + M ip iq * M iq ip *
    pathSq R (-1) u (colS P 0) * pathSq R (-3) (rowS P 1) (colS M 1) / 4 + M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS P 1) / 2 + M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) * pathSq R 1 (rowS M 1) (colS P 1) / 2 + M iq ip * M iq iq *
    pathSq R (-1) u (colS P 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2) + (path2 R (-1) (-1)
    (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) +
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) + path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + path2 R (-1) 1 (rowS C 1)
    M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + path2 R
    (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1]
    (colS P 1) + path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + path2 R 1 1 (rowS M 1) C.toBlocks₂₂
    (colS C 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) + path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + path2 R 1
    3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) + path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) + path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + path2 R 1 (-1)
    (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) + path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) + path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) +
    path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW
    u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    C ip ip * pathSq R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - C ip ip * pathSq R 1 (rowS M 1) (colS C 0) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - C ip ip * pathSq R 1 (rowS M 1) (colS C 0) * pathW u
    [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - C ip ip * pathSq R 1 (rowS M 1) (colS C 0) *
    pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - C iq iq * path2 R (-1) (-1)
    (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - C iq iq *
    path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) - C iq iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) - C iq iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) - C iq iq * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - C iq iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) - P ip iq *
    path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)]
    (colS M 0) - P ip iq * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS M 0) - P ip iq * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) - P ip iq * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) - P ip iq * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - P ip iq * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) - M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)]
    (colS C 1) - M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW u
    [R (-1), R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip * pathSq R 1 (rowS M 1) (colS P 1) *
    pathW u [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW
    u [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) + C ip ip * C iq iq * pathSq R (-1) (rowS C 1) (colS M 0) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + C ip ip * C iq iq * pathSq R 1 (rowS M 1) (colS C 0) * pathW u
    [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * P ip iq * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C ip ip * P ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) * pathW u [R (-1), R (-1), R (-1)] (colS M 0) + C iq iq *
    M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW u [R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) * pathW u [R (-1), R (-1), R (-1)]
    (colS C 1) + C iq iq * M iq ip * pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1),
    R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathW u
    [R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathSq R 1 (rowS M 1) (colS P 1) *
    pathW u [R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 1) * pathW u [R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1s9 u` is the stable part of c₅(−1) for its term, dotted with `u`**: `c5m1s9 u ν R C P M`
is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t = resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s9_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    c5m1s9 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resB3 ν R C P M • cjS 1 (resC2p1 ν R C P M)) (Sum.inr y) := by
  rw [c5m1s9, (cjS_one _).trans (cj_resC2p1 ν R C P M hR hC hP), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB3, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resA4 ν R C P M • resC1m1 ν R C P M`, expanded**
(355 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`, distributed
into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers of `(jν)⁻¹`;
read as `(A₊)_pp · c5m1p10` in `resA6x5e` and `C_qp · c5m1p10` in `resB6x3b`. -/
def c5m1p10 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M ip ip / 32 + C ip ip ^ (2 : ℕ) *
    C ip iq * C iq ip * M ip ip / 32 - C ip ip * C iq ip * P ip iq * M ip ip ^ (2 : ℕ) / 32 +
    C ip iq * C iq ip * C iq iq ^ (2 : ℕ) * M ip ip / 32 - C ip iq * C iq ip * P ip ip *
    M ip ip ^ (2 : ℕ) / 64 + 3 * C ip iq * C iq ip * P iq iq * M ip ip ^ (2 : ℕ) / 64 + C iq ip *
    C iq iq * P ip iq * M ip ip ^ (2 : ℕ) / 32 - 3 * P ip iq * P iq ip * M ip ip ^ (3 : ℕ) / 128 +
    C iq ip ^ (2 : ℕ) * P ip iq * M ip ip * M ip iq / 64 - P iq ip ^ (2 : ℕ) * M ip ip *
    M ip iq ^ (2 : ℕ) / 256 - C ip ip * C ip iq * C iq ip * C iq iq * M ip ip / 16 + 3 * C ip ip *
    C ip iq * P iq ip * M ip ip ^ (2 : ℕ) / 128 + 3 * C ip ip * C iq ip * P ip ip * M ip ip *
    M ip iq / 128 + C ip ip ^ (2 : ℕ) * P iq ip * M ip ip * M ip iq / 256 - 3 * C ip ip * C iq ip *
    P iq iq * M ip ip * M ip iq / 128 - 3 * C ip iq * C iq iq * P iq ip * M ip ip ^ (2 : ℕ) / 128 -
    C ip iq * C iq ip * P ip ip * M ip ip * M iq iq / 64 + C ip iq * C iq ip * P ip iq * M ip ip *
    M iq ip / 16 - 3 * C ip iq * C iq ip * P iq ip * M ip ip * M ip iq / 64 + C ip iq ^ (2 : ℕ) *
    P iq ip * M ip ip * M iq ip / 64 - C ip iq * C iq ip * P iq iq * M ip ip * M iq iq / 64 - 3 *
    C iq ip * C iq iq * P ip ip * M ip ip * M ip iq / 128 + C iq iq ^ (2 : ℕ) * P iq ip * M ip ip *
    M ip iq / 256 + 3 * C iq ip * C iq iq * P iq iq * M ip ip * M ip iq / 128 + P ip ip * P iq ip *
    M ip ip ^ (2 : ℕ) * M ip iq / 96 + P ip iq * P iq ip * M ip ip ^ (2 : ℕ) * M iq iq / 64 -
    P ip iq * P iq iq * M ip ip ^ (2 : ℕ) * M iq ip / 16 - P iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    M ip iq / 96 - 3 * P iq iq ^ (2 : ℕ) * M ip ip * M ip iq * M iq ip / 128 - 3 * C ip ip *
    C ip iq * P iq ip * M ip ip * M iq iq / 128 + C ip ip * C ip iq * P iq iq * M ip ip *
    M iq ip / 32 - C ip ip * C iq iq * P iq ip * M ip ip * M ip iq / 128 + 3 * C ip iq * C iq iq *
    P iq ip * M ip ip * M iq iq / 128 - C ip iq * C iq iq * P iq iq * M ip ip * M iq ip / 32 +
    P ip ip * P ip iq * M ip ip * M iq ip * M iq iq / 16 - P ip ip * P iq ip * M ip ip * M ip iq *
    M iq iq / 96 + P ip ip * P iq iq * M ip ip * M ip iq * M iq ip / 64 + P ip iq * P iq ip *
    M ip ip * M ip iq * M iq ip / 128 + P iq ip * P iq iq * M ip ip * M ip iq * M iq iq / 96) +
    ci ν ^ (4 : ℕ) * (C iq ip * M ip ip ^ (2 : ℕ) * path1 R 3 (rowS C 0) (colS P 1) / 16 + C iq ip *
    M ip ip ^ (2 : ℕ) * path1 R 1 (rowS P 0) (colS C 1) / 16 - M ip ip ^ (3 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 0) / 16 + M ip ip ^ (3 : ℕ) *
    path1 R 3 (rowS P 0) (colS P 0) / 32 + M ip ip ^ (3 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) / 32 - C ip ip * C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 - C ip ip * C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 - C ip ip * C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS C 1) / 16 - C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS P 0) / 16 + C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip iq * C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 - C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + C iq ip * C iq iq * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 0) / 8 + C iq ip * P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS C 0) / 16 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 - C iq ip * P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) / 16 - C iq ip * P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 1) / 16 - P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS P 0) / 16 + C iq ip * P ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 + P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R 3 (rowS M 0) (colS M 0) / 32 - P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 0) / 8 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 5 (rowS M 0) (colS P 0) / 16 + P ip ip ^ (2 : ℕ) * M ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS M 0) / 16 - P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 0) / 8 + P ip ip * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 16 + P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C iq ip * P ip iq * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 16 + P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS C 0) (colS C 1) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS C 0) (colS C 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 5 (rowS M 0) (colS P 1) / 32 + P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS M 1) / 32 - P iq ip * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + C iq ip * P iq iq * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 32 + C iq ip * P iq iq * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 32 - C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) / 32 + C iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 1) / 32 + C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 0) (colS C 0) / 32 - C iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 + C iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 1) / 32 - M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 1 (rowS P 1) (colS P 0) / 32 + M ip ip ^ (2 : ℕ) * M ip iq *
    path1 R 3 (rowS P 1) (colS P 0) / 48 - M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) / 16 + M ip ip ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 64 - C ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 64 - C ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 - C ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + C ip iq * C iq iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * P ip ip * M ip ip *
    path1 R 1 (rowS C 1) (colS M 0) / 16 - C ip iq * P ip ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq * P ip ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 + C ip iq * P ip ip * M ip ip *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 1) (colS M 1) / 32 - C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 0) / 32 + C ip iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 1) (colS C 1) / 32 - C ip iq * P iq iq * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq * P iq iq * M ip ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) / 16 - C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 + C ip iq * M ip ip * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) / 32 + C ip iq * M ip ip * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C iq iq * P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS M 1) / 64 + C iq iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS C 1) / 64 + C iq iq * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) / 64 + C iq iq * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) / 64 + P ip ip * P ip iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - P ip ip * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 + P ip ip * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS M 1) / 48 - P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + P ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS C 0) / 32 - P ip ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + P ip ip * M ip ip * M ip iq *
    path1 R 5 (rowS M 1) (colS P 0) / 32 + P ip ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS M 0) / 32 - P ip ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 - P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - P ip ip * M ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 + P ip ip * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 + P ip ip * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 - P ip ip * M ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 + P ip iq * P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS M 0) / 64 + P iq ip * P iq iq * M ip ip *
    path1 R 3 (rowS M 0) (colS M 1) / 96 - P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) / 64 + P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS C 1) / 64 - P iq ip * M ip ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) / 64 + P iq ip * M ip ip * M ip iq *
    path1 R 5 (rowS M 1) (colS P 1) / 64 - P iq ip * M ip ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 64 + P iq ip * M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS M 1) / 64 + P iq ip * M ip ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 1) / 32 + P iq ip * M ip ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 1) / 32 + P iq ip * M ip ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) / 32 + P iq iq * M ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 32 + P iq iq * M ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 32 + P iq iq * M ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 32 - P iq iq * M ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) / 16 - P iq iq * M ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) / 16 - P iq iq * M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) / 16 + M ip ip * M ip iq * M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) / 64 - M ip ip * M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) / 64 - M ip ip * M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) / 64 + M ip ip * M ip iq * M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) / 96 - M ip ip * M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) / 16) + ci ν ^ (3 : ℕ) * (C iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS C 0) (colS P 1) / 8 + C iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + C iq ip * M ip ip * path2 R 1 1 (rowS C 0)
    C.toBlocks₂₂ (colS C 1) / 8 - M ip ip ^ (2 : ℕ) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS P 0) / 8 + C iq ip * M ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 8 -
    M ip ip ^ (2 : ℕ) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 0) / 8 + C iq ip * M ip ip *
    path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 8 + M ip ip ^ (2 : ℕ) * path2 R 3 3
    (rowS C 0) C.toBlocks₂₂ (colS P 0) / 8 + M ip ip ^ (2 : ℕ) * path2 R 3 1 (rowS C 0) P.toBlocks₂₂
    (colS C 0) / 8 + C iq ip * M ip ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 8 +
    C iq ip * M ip ip * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 1) / 8 - M ip ip ^ (2 : ℕ) *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 8 + M ip ip ^ (2 : ℕ) * path2 R 5 3 (rowS M 0)
    P.toBlocks₂₂ (colS P 0) / 8 + M ip ip ^ (2 : ℕ) * path2 R 1 1 (rowS P 0) C.toBlocks₂₂
    (colS C 0) / 8 + M ip ip ^ (2 : ℕ) * path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 8 +
    M ip ip ^ (2 : ℕ) * path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 - M ip ip ^ (2 : ℕ) *
    path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 8 + C iq ip * M ip ip * path2 R (-1) (-1)
    (rowS P 0) C.toBlocks₂₂ (colS M 1) / 8 + C iq ip * M ip ip * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS C 1) / 8 - M ip ip ^ (2 : ℕ) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂
    (colS P 0) / 8 - M ip ip ^ (2 : ℕ) * path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip ip * C iq ip * M ip ip * pathSq R 1 (rowS C 0) (colS C 1) / 8 + C ip ip *
    M ip ip ^ (2 : ℕ) * pathSq R 1 (rowS C 0) (colS P 0) / 8 - C ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R 3 (rowS C 0) (colS P 0) / 8 - C ip ip * C iq ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS P 1) / 8 - C ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R 1 (rowS P 0) (colS C 0) / 8 + C ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip ip * C iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 - C ip iq * C iq ip * M ip ip *
    pathSq R 1 (rowS C 0) (colS C 0) / 8 - C ip iq * C iq ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS P 0) / 8 - C ip iq * C iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS M 0) / 8 + C ip iq * M ip ip * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M ip ip * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 + C ip iq * M ip ip * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip iq * M ip ip * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + C ip iq * M ip ip *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M ip ip * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * M ip ip * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 + P ip ip * M ip ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS M 0) / 8 + P ip ip * M ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 -
    P ip ip * M ip ip * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 8 - P ip ip *
    M ip ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 8 - P ip ip * M ip ip * path2 R 1
    1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 - P ip ip * M ip ip * path2 R 1 3 (rowS M 0)
    M.toBlocks₂₂ (colS P 0) / 8 - P ip ip * M ip ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS M 0) / 8 + P ip ip * M ip ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 +
    P ip ip * M ip ip * path2 R 3 5 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 8 + P ip ip * M ip ip *
    path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS M 0) / 8 + P ip ip * M ip ip * path2 R (-1) 1
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 - P ip ip * M ip ip * path2 R (-3) (-1) (rowS P 0)
    M.toBlocks₂₂ (colS M 0) / 8 + P iq ip * M ip ip * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS M 1) / 16 + P iq ip * M ip ip * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 16 +
    P iq ip * M ip ip * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 16 + P iq ip * M ip ip *
    path2 R 3 5 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 16 + P iq ip * M ip ip * path2 R 3 1 (rowS M 0)
    P.toBlocks₂₂ (colS M 1) / 16 + P iq ip * M ip ip * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂
    (colS M 1) / 16 + M ip ip * M ip iq * path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 16 +
    M ip ip * M ip iq * path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 16 + M ip ip * M ip iq *
    path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 16 + M ip ip * M ip iq * path2 R 1 1 (rowS P 1)
    C.toBlocks₂₂ (colS C 0) / 16 + M ip ip * M ip iq * path2 R 1 3 (rowS P 1) M.toBlocks₂₂
    (colS P 0) / 16 + M ip ip * M ip iq * path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 16 -
    M ip ip ^ (2 : ℕ) * M iq ip * pathSq R 1 (rowS P 0) (colS P 1) / 8 - C iq ip * M ip ip *
    M iq iq * pathSq R 1 (rowS C 0) (colS P 1) / 8 - C iq ip * M ip ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 1) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS C 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 1) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS C 0) (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 + M ip ip * path1 R 1 (rowS C 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 - M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS C 0) (colS P 0) / 8 - M ip ip * path1 R 1 (rowS C 0) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + M ip ip * path1 R 3 (rowS C 0) (colS P 0) *
    path1 R 3 (rowS M 0) (colS C 0) / 8 - M ip ip * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS P 1) / 8 + M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + M ip ip * path1 R 3 (rowS C 1) (colS P 0) *
    path1 R 3 (rowS M 0) (colS C 1) / 16 - M ip ip * path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS P 0) (colS C 0) *
    path1 R 3 (rowS M 0) (colS C 0) / 8 + M ip ip * path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS C 1) / 16 + M ip ip * path1 R 3 (rowS M 0) (colS M 0) *
    path1 R 3 (rowS P 0) (colS P 0) / 16 + M ip ip * path1 R 3 (rowS M 0) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) / 24 + M ip ip * path1 R 3 (rowS M 0) (colS P 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + M ip ip * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 1) / 8 - M ip ip * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 0) / 16 + M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 - M ip ip * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS P 1) / 8 + M ip ip * path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * C ip iq * M ip ip *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * C ip iq * M ip ip *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * C ip iq * M ip ip *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip ip * P ip ip * M ip ip *
    pathSq R 1 (rowS C 0) (colS M 0) / 8 + C ip ip * P ip ip * M ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 + C ip ip * P ip ip * M ip ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * P ip ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS C 0) / 8 - C ip ip * P iq ip * M ip ip *
    pathSq R 1 (rowS C 0) (colS M 1) / 16 - C ip ip * P iq ip * M ip ip *
    pathSq R 3 (rowS M 0) (colS C 1) / 16 - C ip ip * M ip ip * M ip iq *
    pathSq R 3 (rowS C 1) (colS P 0) / 16 - C ip ip * M ip ip * M ip iq *
    pathSq R 1 (rowS P 1) (colS C 0) / 16 + C ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS P 0) / 8 - C ip iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 0) / 8 - C ip iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + P ip ip * M ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + P ip ip * M ip ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + P ip ip * M ip ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 - P iq ip * M ip ip * M ip iq *
    pathSq R 1 (rowS C 0) (colS C 0) / 16 - P iq ip * M ip ip * M ip iq *
    pathSq R 3 (rowS M 0) (colS P 0) / 16 - P iq ip * M ip ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS M 0) / 16 - P iq iq * M ip ip * M iq ip *
    pathSq R 1 (rowS C 0) (colS C 1) / 8 - P iq iq * M ip ip * M iq ip *
    pathSq R 3 (rowS M 0) (colS P 1) / 8 - P iq iq * M ip ip * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) / 8 + M ip ip * M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 0) / 16 - M ip ip * M ip iq * M iq ip *
    pathSq R 1 (rowS P 1) (colS P 1) / 16 + M ip ip * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 1) / 8) + ci ν ^ (2 : ℕ) * (M ip ip * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip ip * pathW (rowS C 0) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + M ip ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * M ip ip * pathW
    (rowS C 0) [R 1, R 1, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS M 0) [R 3,
    R 3, R 3] (colS P 0) / 4 + C ip ip ^ (2 : ℕ) * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * M ip ip * pathW (rowS C 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * M ip ip * pathW (rowS M 0) [R 3,
    C.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * M ip ip * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * M ip ip * pathW (rowS M 0) [R 3,
    R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * M ip ip * pathW (rowS M 0) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * M ip ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - M ip ip * M iq ip * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS C 0) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - M ip ip * M iq ip * pathW (rowS C 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS C 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - M ip ip * M iq ip * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS M 0) [R 3,
    R 3, P.toBlocks₂₂, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 4 - M ip ip * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 4 - M ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 4 - M ip ip * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 - M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 4 - M ip ip * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 4 - M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS C 0) (colS P 1) / 4 - M ip ip * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) / 4 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) / 4 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 3 (rowS M 0) (colS P 0) / 4 - M ip ip * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS M 0) / 4 + C ip ip * M ip ip * M iq ip * pathW (rowS C 0) [R 1,
    R 1, R 1] (colS P 1) / 4 + C ip ip * M ip ip * M iq ip * pathW (rowS P 0) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C iq iq * M ip ip * M iq ip * pathW (rowS C 0) [R 1, R 1, R 1]
    (colS P 1) / 4 + C iq iq * M ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 + P ip iq * M ip ip * M iq ip * pathW (rowS C 0) [R 1, R 1, R 1] (colS C 0) / 4 +
    P ip iq * M ip ip * M iq ip * pathW (rowS M 0) [R 3, R 3, R 3] (colS P 0) / 4 + P ip iq *
    M ip ip * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1p10` is the critical row `p` of c₅(−1) for its term**: `c5m1p10 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resA4 ν R C P M • resC1m1 ν R C P M` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p10_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1p10 ν R C P M = solveR ν R (-1) (resA4 ν R C P M • resC1m1 ν R C P M) ip := by
  rw [c5m1p10, resC1m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA4, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resA4 ν R C P M • resC1m1 ν R C P M`, dotted with a
row vector `u`, expanded** (355 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5e` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x3b`. -/
def c5m1s10 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (-C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 0) / 8 -
    P iq ip ^ (2 : ℕ) * M ip iq ^ (2 : ℕ) * pathSq R (-1) u (colS M 0) / 64 + C ip ip ^ (2 : ℕ) *
    C ip iq * C iq ip * pathSq R (-1) u (colS M 0) / 8 + C ip ip ^ (2 : ℕ) * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 64 + C ip iq * C iq ip * C iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 0) / 8 + C ip iq ^ (2 : ℕ) * P iq ip * M iq ip *
    pathSq R (-1) u (colS M 0) / 16 + C iq ip ^ (2 : ℕ) * P ip iq * M ip iq *
    pathSq R (-1) u (colS M 0) / 16 + C iq iq ^ (2 : ℕ) * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 64 - 3 * P ip iq * P iq ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS M 0) / 32 - 3 * P iq iq ^ (2 : ℕ) * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 32 - C ip ip * C ip iq * C iq ip * C iq iq *
    pathSq R (-1) u (colS M 0) / 4 + 3 * C ip ip * C ip iq * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 0) / 32 - 3 * C ip ip * C ip iq * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 0) / 32 + C ip ip * C ip iq * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 8 + 3 * C ip ip * C iq ip * P ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 32 - C ip ip * C iq ip * P ip iq * M ip ip *
    pathSq R (-1) u (colS M 0) / 8 - 3 * C ip ip * C iq ip * P iq iq * M ip iq *
    pathSq R (-1) u (colS M 0) / 32 - C ip ip * C iq iq * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 32 - C ip iq * C iq ip * P ip ip * M ip ip *
    pathSq R (-1) u (colS M 0) / 16 - C ip iq * C iq ip * P ip ip * M iq iq *
    pathSq R (-1) u (colS M 0) / 16 + C ip iq * C iq ip * P ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 4 - 3 * C ip iq * C iq ip * P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 16 + 3 * C ip iq * C iq ip * P iq iq * M ip ip *
    pathSq R (-1) u (colS M 0) / 16 - C ip iq * C iq ip * P iq iq * M iq iq *
    pathSq R (-1) u (colS M 0) / 16 - 3 * C ip iq * C iq iq * P iq ip * M ip ip *
    pathSq R (-1) u (colS M 0) / 32 + 3 * C ip iq * C iq iq * P iq ip * M iq iq *
    pathSq R (-1) u (colS M 0) / 32 - C ip iq * C iq iq * P iq iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 8 - 3 * C iq ip * C iq iq * P ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 32 + C iq ip * C iq iq * P ip iq * M ip ip *
    pathSq R (-1) u (colS M 0) / 8 + 3 * C iq ip * C iq iq * P iq iq * M ip iq *
    pathSq R (-1) u (colS M 0) / 32 + P ip ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS M 0) / 4 + P ip ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 24 - P ip ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS M 0) / 24 + P ip ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 16 + P ip iq * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS M 0) / 16 + P ip iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) / 32 - P ip iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS M 0) / 4 - P iq ip * P iq iq * M ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) / 24 + P iq ip * P iq iq * M ip iq * M iq iq *
    pathSq R (-1) u (colS M 0) / 24) + ci ν ^ (2 : ℕ) * (-P ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS M 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 8 + P ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 8 - M ip ip ^ (2 : ℕ) *
    path1 R 1 (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + M ip ip ^ (2 : ℕ) *
    path1 R 3 (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 - C ip ip * C ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * C ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * C ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * C iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 - C ip ip * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 16 - C ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 16 - C ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 16 - C ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 16 - C ip iq * C iq ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq ip *
    path1 R 1 (rowS C 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * C iq ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq ip *
    path1 R 3 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq ip *
    path1 R (-1) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * C iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * P ip ip *
    path1 R 1 (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * P ip ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * P ip ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * P ip ip *
    path1 R 3 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * P iq ip *
    path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 8 - C ip iq * P iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * P iq ip *
    path1 R 1 (rowS C 1) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 - C ip iq * P iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * P iq ip *
    path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 + C ip iq * P iq ip *
    path1 R 3 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 - C ip iq * P iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * P iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * M ip ip *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + C ip iq * M ip ip *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 - C ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * M iq ip *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * M iq ip *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 - C ip iq * M iq ip *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 + C ip iq * M iq iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + C ip iq * M iq iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * C iq iq *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * C iq iq *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * C iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * P ip ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 - C iq ip * P ip ip *
    path1 R (-1) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * P ip ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * P ip iq *
    path1 R 1 (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * P ip iq *
    path1 R 3 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * P iq iq *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * P iq iq *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * M ip ip *
    path1 R 3 (rowS C 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - C iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * M ip iq *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * M ip iq *
    path1 R 3 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS M 0) / 8 + C iq ip * M ip iq *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + C iq ip * M ip iq *
    path1 R 1 (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 + C iq iq * P iq ip *
    path1 R 1 (rowS C 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 16 + C iq iq * P iq ip *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 16 + C iq iq * M ip iq *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 16 + C iq iq * M ip iq *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 16 + P ip ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 + P ip ip * P iq ip *
    path1 R 3 (rowS M 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 12 - P ip ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 + P ip ip * M ip ip *
    path1 R 3 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 2 + P ip ip * M ip ip *
    path1 R 5 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M ip ip *
    path1 R 1 (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 2 + P ip ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M ip iq *
    path1 R 3 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M ip iq *
    path1 R 5 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + P ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 8 - P ip ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + P ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 - P ip ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 + P ip iq * P iq ip *
    path1 R 3 (rowS M 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 16 + P ip iq * M ip ip *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 + P ip iq * M ip ip *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 + P ip iq * M ip ip *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 + P iq ip * P iq iq *
    path1 R 3 (rowS M 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 24 - P iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 + P iq ip * M ip ip *
    path1 R 3 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 - P iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + P iq ip * M ip ip *
    path1 R 5 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 8 + P iq ip * M ip ip *
    path1 R 1 (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 - P iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 - P iq ip * M ip iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 16 + P iq ip * M ip iq *
    path1 R 3 (rowS C 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 16 - P iq ip * M ip iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 16 + P iq ip * M ip iq *
    path1 R 5 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS M 0) / 16 - P iq ip * M ip iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 16 + P iq ip * M ip iq *
    path1 R 1 (rowS P 1) (colS M 1) * pathSq R (-1) u (colS M 0) / 16 + P iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 8 + P iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 8 + P iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 8 + P iq iq * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 8 + P iq iq * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + P iq iq * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 8 - P iq iq * M iq ip *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 - P iq iq * M iq ip *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 4 - M ip ip * M ip iq *
    path1 R 1 (rowS P 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 8 + M ip ip * M ip iq *
    path1 R 3 (rowS P 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 12 - M ip ip * M iq ip *
    path1 R 1 (rowS P 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + M ip ip * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4 + M ip iq * M iq ip *
    path1 R 3 (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 16 - M ip iq * M iq ip *
    path1 R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 16 - M ip iq * M iq ip *
    path1 R 1 (rowS P 1) (colS P 1) * pathSq R (-1) u (colS M 0) / 16 + M ip iq * M iq iq *
    path1 R 3 (rowS P 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 24 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 4) + ci ν * (C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 + C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + C ip iq *
    pathSq R (-1) u (colS M 0) * path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 +
    C ip iq * pathSq R (-1) u (colS M 0) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 1) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 1) / 2 +
    C iq ip * pathSq R (-1) u (colS M 0) * path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂
    (colS M 1) / 2 + C iq ip * pathSq R (-1) u (colS M 0) * path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂
    (colS C 1) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 1 (rowS C 0) C.toBlocks₂₂
    (colS M 0) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 3 (rowS C 0) M.toBlocks₂₂
    (colS C 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R (-1) 1 (rowS C 0)
    M.toBlocks₂₂ (colS C 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 1 (rowS M 0)
    C.toBlocks₂₂ (colS C 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 3 (rowS M 0)
    M.toBlocks₂₂ (colS P 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 (-1) (rowS M 0)
    P.toBlocks₂₂ (colS M 0) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 3 (rowS M 0)
    C.toBlocks₂₂ (colS C 0) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 5 (rowS M 0)
    M.toBlocks₂₂ (colS P 0) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 1 (rowS M 0)
    P.toBlocks₂₂ (colS M 0) / 2 + P ip ip * pathSq R (-1) u (colS M 0) * path2 R (-1) 1 (rowS P 0)
    M.toBlocks₂₂ (colS M 0) / 2 - P ip ip * pathSq R (-1) u (colS M 0) * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R 1 1
    (rowS C 0) C.toBlocks₂₂ (colS M 1) / 4 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R 1 3
    (rowS C 0) M.toBlocks₂₂ (colS C 1) / 4 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R 3 3
    (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R 3 5
    (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R 3 1
    (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 + P iq ip * pathSq R (-1) u (colS M 0) * path2 R (-1) 1
    (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 1
    (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 (-1)
    (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 3
    (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 1
    (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R 3 1
    (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 5 3
    (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 1
    (rowS P 0) C.toBlocks₂₂ (colS C 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 3
    (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 + M ip ip * pathSq R (-1) u (colS M 0) * path2 R 1 (-1)
    (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R (-1)
    (-1) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R
    (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS M 0) * path2 R
    (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 + M ip iq * pathSq R (-1) u (colS M 0) * path2
    R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 + M ip iq * pathSq R (-1) u (colS M 0) * path2 R 3
    1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 + M ip iq * pathSq R (-1) u (colS M 0) * path2 R 5 3
    (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + M ip iq * pathSq R (-1) u (colS M 0) * path2 R 1 1
    (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 + M ip iq * pathSq R (-1) u (colS M 0) * path2 R 1 3
    (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 + M ip iq * pathSq R (-1) u (colS M 0) * path2 R 1 (-1)
    (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS C 1) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 1 (rowS C 0) (colS C 1) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 1 (rowS C 0) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R 1 (rowS C 0) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 1 (rowS C 0) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 4 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS C 0) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 2 - path1 R 1 (rowS C 0) (colS P 0) *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 3 (rowS C 0) (colS P 0) * path1 R 3 (rowS M 0) (colS C 0) *
    pathSq R (-1) u (colS M 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 1 (rowS C 1) (colS C 0) * path1 R 3 (rowS M 0) (colS P 1) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 3 (rowS C 1) (colS P 0) * path1 R 3 (rowS M 0) (colS C 1) *
    pathSq R (-1) u (colS M 0) / 4 - path1 R (-1) (rowS P 0) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 +
    path1 R 1 (rowS P 0) (colS C 0) * path1 R 3 (rowS M 0) (colS C 0) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R 1 (rowS P 1) (colS C 0) *
    path1 R 3 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 4 +
    path1 R 3 (rowS M 0) (colS M 0) * path1 R 3 (rowS P 0) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 4 + path1 R 3 (rowS M 0) (colS M 1) *
    path1 R 3 (rowS P 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 6 +
    path1 R 3 (rowS M 0) (colS P 1) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 3 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 0) *
    pathSq R (-1) u (colS M 0) / 4 + path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS M 0) / 2 -
    path1 R (-1) (rowS M 1) (colS M 0) * path1 R (-1) (rowS P 0) (colS P 1) *
    pathSq R (-1) u (colS M 0) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 2 - C ip ip * C ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip * C ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * C ip iq *
    pathSq R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS M 0) / 2 - C ip ip * C iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS C 1) / 2 - C ip ip * C iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 1) / 2 - C ip ip * C iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 2 - C ip ip * P ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS M 0) / 2 + C ip ip * P ip ip *
    pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 2 + C ip ip * P ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * P ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS C 0) / 2 - C ip ip * P iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS M 1) / 4 - C ip ip * P iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS C 1) / 4 + C ip ip * M ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS P 0) / 2 - C ip ip * M ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS C 0) (colS P 0) / 2 - C ip ip * M ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS P 0) (colS C 0) / 2 + C ip ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 - C ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS C 1) (colS P 0) / 4 - C ip ip * M ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS P 1) (colS C 0) / 4 - C ip iq * C iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS C 0) / 2 - C ip iq * C iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) / 2 - C ip iq * C iq ip *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 2 + C ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS P 0) / 2 - C ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 1) (colS P 1) / 2 + C ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS C 0) * pathSq R (-1) u (colS M 0) / 2 - C ip iq * M iq ip *
    pathSq R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS M 0) / 2 + C iq ip * M ip ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS P 1) / 2 + C iq ip * M ip ip *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 2 - C iq ip * M iq iq *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS P 1) / 2 - C iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 2 + P ip ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS M 0) / 2 + P ip ip * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + P ip ip * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS C 0) / 4 - P iq ip * M ip iq *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) / 4 - P iq ip * M ip iq *
    pathSq R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) / 4 - P iq iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS C 0) (colS C 1) / 2 - P iq iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 1) / 2 - P iq iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS M 0) / 2 - M ip ip * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS P 0) (colS P 1) / 2 + M ip iq * M iq ip *
    pathSq R (-1) (rowS P 0) (colS P 0) * pathSq R (-1) u (colS M 0) / 4 - M ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathSq R 1 (rowS P 1) (colS P 1) / 4 + M iq ip * M iq iq *
    pathSq R (-1) (rowS P 0) (colS P 1) * pathSq R (-1) u (colS M 0) / 2) +
    (pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) + pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS M 0) * pathW (rowS C 0)
    [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathSq R (-1) u (colS M 0) * pathW
    (rowS C 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS M 0) *
    pathW (rowS C 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)]
    (colS M 0) + pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathSq R (-1) u (colS M 0) * pathW
    (rowS M 0) [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS M 0) *
    pathW (rowS M 0) [R 3, C.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
    pathSq R (-1) u (colS M 0) * pathW (rowS M 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂, R 3]
    (colS P 0) + pathSq R (-1) u (colS M 0) * pathW (rowS M 0) [R 3,
    P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathSq R (-1) u (colS M 0) * pathW (rowS M 0)
    [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS M 0) * pathW
    (rowS M 0) [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathSq R (-1) u (colS M 0) * pathW
    (rowS P 0) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
    pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1]
    (colS C 0) + pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS M 0) * pathW (rowS P 0)
    [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathSq R (-1) u (colS M 0) *
    pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) +
    C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, R 1, R 1] (colS C 0) +
    C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 0) * pathW (rowS M 0) [R 3, R 3, R 3] (colS P 0) +
    C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)]
    (colS M 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0)
    [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, R 1, M.toBlocks₂₂, R 3]
    (colS P 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS M 0)
    [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS M 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS M 0) *
    pathW (rowS M 0) [R 3, R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS M 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0)
    [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS M 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathSq R (-1) u (colS M 0) *
    pathW (rowS M 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), C.toBlocks₂₂, R (-1), R (-1)]
    (colS C 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0)
    [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) -
    M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) - path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) -
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS M 0) - path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS P 1) - path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) -
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS P 1) - path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS P 0) (colS C 1) * pathSq R (-1) u (colS M 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS M 0) *
    pathSq R 1 (rowS C 0) (colS C 0) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) u (colS M 0) + C ip ip * M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS C 0)
    [R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathSq R (-1) u (colS M 0) * pathW (rowS P 0)
    [R (-1), R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS C 0) [R 1, R 1, R 1] (colS P 1) + C iq iq * M iq ip * pathSq R (-1) u (colS M 0) * pathW
    (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS C 0) [R 1, R 1, R 1] (colS C 0) + P ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS M 0) [R 3, R 3, R 3] (colS P 0) + P ip iq * M iq ip *
    pathSq R (-1) u (colS M 0) * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
omit [DecidableEq Y] in
/-- **`c5m1s10 u` is the stable part of c₅(−1) for its term, dotted with `u`**:
`c5m1s10 u ν R C P M` is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term
`t = resA4 ν R C P M • resC1m1 ν R C P M` of `ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s10_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    c5m1s10 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resA4 ν R C P M • resC1m1 ν R C P M) (Sum.inr y) := by
  rw [c5m1s10, resC1m1, elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resA4, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the critical row `p` for the term `resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)`,
expanded** (296 monomials): `solveR ν R (-1) t ip` for the term `t` of `ModalSixthOrder.resC5m1`,
distributed into monomials in the critical entries, `(jν)⁻¹` and path words, grouped by the powers
of `(jν)⁻¹`; read as `(A₊)_pp · c5m1p11` in `resA6x5f` and `C_qp · c5m1p11` in `resB6x3c`. -/
def c5m1p11 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (5 : ℕ) * (-C ip iq ^ (2 : ℕ) * C iq ip ^ (2 : ℕ) * M iq iq / 16 + C ip ip * C ip iq *
    C iq ip ^ (2 : ℕ) * M ip iq / 32 + C ip ip * C ip iq ^ (2 : ℕ) * C iq ip * M iq ip / 32 +
    C ip ip ^ (2 : ℕ) * C ip iq * C iq ip * M iq iq / 32 - C ip iq * C iq ip ^ (2 : ℕ) * C iq iq *
    M ip iq / 32 - C ip iq ^ (2 : ℕ) * C iq ip * C iq iq * M iq ip / 32 + C ip iq * C iq ip *
    C iq iq ^ (2 : ℕ) * M iq iq / 32 - C ip iq * C iq ip * P ip ip * M ip ip ^ (2 : ℕ) / 64 +
    C ip iq * C iq ip * P ip ip * M iq iq ^ (2 : ℕ) / 64 - C ip iq * C iq ip * P iq iq *
    M ip ip ^ (2 : ℕ) / 64 + C ip iq ^ (2 : ℕ) * P iq iq * M iq ip ^ (2 : ℕ) / 16 - 3 * C ip iq *
    C iq ip * P iq iq * M iq iq ^ (2 : ℕ) / 64 - C ip ip * C ip iq * C iq ip * C iq iq *
    M iq iq / 16 - 3 * C ip ip * C ip iq * P iq ip * M iq iq ^ (2 : ℕ) / 128 + 3 * C ip iq *
    C iq iq * P iq ip * M iq iq ^ (2 : ℕ) / 128 - C ip iq * C iq ip * P ip ip * M ip iq *
    M iq ip / 128 - C ip iq * C iq ip * P ip iq * M ip ip * M iq ip / 16 + C ip iq * C iq ip *
    P ip iq * M iq ip * M iq iq / 8 + 5 * C ip iq * C iq ip * P iq ip * M ip ip * M ip iq / 128 +
    C ip iq ^ (2 : ℕ) * P iq ip * M ip ip * M iq ip / 128 - 9 * C ip iq * C iq ip * P iq ip *
    M ip iq * M iq iq / 128 + 5 * C ip iq ^ (2 : ℕ) * P iq ip * M iq ip * M iq iq / 128 + C ip iq *
    C iq ip * P iq iq * M ip ip * M iq iq / 16 + 7 * C ip iq * C iq ip * P iq iq * M ip iq *
    M iq ip / 128 - C ip ip * C ip iq * P ip ip * M iq ip * M iq iq / 32 + C ip ip * C ip iq *
    P iq ip * M ip ip * M iq iq / 32 + C ip ip * C ip iq * P iq ip * M ip iq * M iq ip / 256 +
    C ip ip * C ip iq * P iq iq * M ip ip * M iq ip / 32 + C ip iq * C iq iq * P ip ip * M iq ip *
    M iq iq / 32 - C ip iq * C iq iq * P iq ip * M ip ip * M iq iq / 32 - C ip iq * C iq iq *
    P iq ip * M ip iq * M iq ip / 256 - C ip iq * C iq iq * P iq iq * M ip ip * M iq ip / 32) +
    ci ν ^ (4 : ℕ) * (-C ip iq * C iq ip ^ (2 : ℕ) * path1 R (-1) (rowS C 0) (colS M 1) / 16 -
    C ip iq ^ (2 : ℕ) * C iq ip * path1 R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq *
    C iq ip ^ (2 : ℕ) * path1 R 1 (rowS M 0) (colS C 1) / 16 - C ip iq ^ (2 : ℕ) * C iq ip *
    path1 R 1 (rowS M 1) (colS C 0) / 16 - C ip ip * C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip ip * C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip iq * C iq ip * C iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) / 16 + C ip iq * C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * C iq ip * P ip ip *
    path1 R 1 (rowS M 1) (colS M 1) / 32 + C ip iq * C iq ip * P ip iq *
    path1 R 1 (rowS M 1) (colS M 0) / 16 + C ip iq * C iq ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip iq * C iq ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) / 32 - C ip iq * C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) / 32 + C ip iq ^ (2 : ℕ) * P iq ip *
    path1 R 1 (rowS M 1) (colS M 0) / 32 + C ip iq ^ (2 : ℕ) * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) / 32 + C ip iq * C iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) / 32 + C ip iq * C iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 1) / 32 - C ip iq * C iq ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) / 16 + C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS P 0) / 32 + C ip iq * C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) / 16 - C ip iq * C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) / 16 + C ip iq * M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS C 0) / 32 - C ip iq * C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip iq * C iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip iq * C iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - C ip iq * C iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip iq * C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 - C ip iq * C iq ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) / 16 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 0) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) / 16 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R 1 (rowS M 1) (colS P 0) / 16 - C ip iq * C iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) / 16 - C ip iq ^ (2 : ℕ) * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) / 16 + C ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 0) / 32 - C ip iq * C iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) / 16 + C ip iq * C iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) / 16 - C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) / 16 + C ip iq * M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) / 32 + C ip iq * C iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) / 16 - C ip ip * C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 64 - C ip ip * C ip iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 - C ip ip * C ip iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * C iq iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) / 64 + C ip iq * C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) / 16 + C ip iq * C iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip iq * P ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 + C ip iq * P ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 0) / 16 + C ip iq * P ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 0) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 32 + C ip iq * P iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) / 32 - C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 + C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) / 32 + C ip iq * P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) / 32 - C ip iq * P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 64 - C ip iq * P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) / 64 - C ip iq * P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) / 64 - C ip iq * P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) / 64 - C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 + C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) / 32 + C ip iq * P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) / 32 - C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) / 16 + C ip iq * P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) / 32 + C ip iq * P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 1) / 32 + C ip iq * P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) / 16 + C ip iq * P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) / 16 + C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) / 16 + C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) / 16 - C ip iq * P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) / 16 - C ip iq * P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq * P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) / 8 + C ip iq * M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS P 1) / 16 + C ip iq * M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS C 1) / 16 - C ip iq * M ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) / 16 - C ip iq * M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) / 16 - C ip iq * M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS P 0) / 64 - C ip iq * M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS C 0) / 64 + C ip iq * M iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS P 1) / 16 + C ip iq * M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) / 16 - C ip iq * M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS C 1) / 16) + ci ν ^ (3 : ℕ) * (-C ip iq ^ (2 : ℕ) * C iq ip *
    pathSq R (-1) (rowS C 1) (colS M 0) / 8 - C ip iq ^ (2 : ℕ) * C iq ip *
    pathSq R 1 (rowS M 1) (colS C 0) / 8 - C ip iq * C iq ip * path2 R (-1) (-1) (rowS C 0)
    C.toBlocks₂₂ (colS M 0) / 8 - C ip iq * C iq ip * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂
    (colS C 0) / 8 + C ip iq * C iq ip * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 8 +
    C ip iq * C iq ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 8 - C ip iq * C iq ip *
    path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 8 - C ip iq * C iq ip * path2 R 1 3 (rowS M 0)
    M.toBlocks₂₂ (colS P 0) / 8 - C ip iq * C iq ip * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS M 0) / 8 + C ip iq * C iq ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 8 +
    C ip iq * C iq ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 8 + C ip iq * C iq ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 8 - C ip iq * C iq ip * path2 R (-3) (-1)
    (rowS P 0) M.toBlocks₂₂ (colS M 0) / 8 + C ip iq * C iq ip * path2 R (-3) (-1) (rowS P 1)
    M.toBlocks₂₂ (colS M 1) / 8 + C ip ip * C ip iq * C iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) / 8 - C ip ip * C ip iq * C iq ip *
    pathSq R (-1) (rowS C 1) (colS M 1) / 8 + C ip ip * C ip iq * C iq ip *
    pathSq R 1 (rowS M 0) (colS C 0) / 8 - C ip ip * C ip iq * C iq ip *
    pathSq R 1 (rowS M 1) (colS C 1) / 8 + C ip iq * P ip ip * path2 R (-1) 1 (rowS C 1)
    M.toBlocks₂₂ (colS M 0) / 8 + C ip iq * P ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂
    (colS M 0) / 8 + C ip iq * P ip ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 -
    C ip iq * P iq ip * path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 16 + C ip iq *
    P iq ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 16 - C ip iq * P iq ip * path2 R
    (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 16 - C ip iq * P iq ip * path2 R (-1) 1
    (rowS M 0) M.toBlocks₂₂ (colS C 0) / 16 + C ip iq * P iq ip * path2 R 1 1 (rowS M 1)
    C.toBlocks₂₂ (colS M 1) / 16 + C ip iq * P iq ip * path2 R 1 3 (rowS M 1) M.toBlocks₂₂
    (colS C 1) / 16 - C ip iq * P iq iq * path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * P iq iq * path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip iq *
    P iq iq * path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * C iq ip * M ip ip *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 + C ip iq * C iq ip * M ip ip *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 + C ip iq * C iq ip * M ip ip *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 - C ip iq * M ip ip * path2 R (-1) (-1) (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M ip ip * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 - C ip iq * M ip ip * path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 -
    C ip iq * M ip ip * path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 - C ip iq * M ip ip *
    path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 - C ip iq * M ip ip * path2 R (-3) (-3)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 - C ip iq * M ip ip * path2 R (-3) (-1) (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) / 8 + C ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 0) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R 1 (rowS M 0) (colS P 1) / 8 + C ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R 1 (rowS M 1) (colS P 0) / 8 + C ip iq * C iq ip * M iq ip *
    pathSq R (-3) (rowS P 0) (colS M 1) / 8 + C ip iq ^ (2 : ℕ) * M iq ip *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 - C ip iq * C iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS C 1) / 8 - C ip iq * C iq ip * M iq iq *
    pathSq R 1 (rowS M 1) (colS P 1) / 8 - C ip iq * C iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS M 1) / 8 + C ip iq * M iq iq * path2 R 1 1 (rowS C 1)
    C.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M iq iq * path2 R 1 3 (rowS C 1) M.toBlocks₂₂
    (colS P 0) / 8 + C ip iq * M iq iq * path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 8 +
    C ip iq * M iq iq * path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 8 + C ip iq * M iq iq *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 8 + C ip iq * M iq iq * path2 R (-1) (-1)
    (rowS P 1) C.toBlocks₂₂ (colS M 0) / 8 + C ip iq * M iq iq * path2 R (-1) 1 (rowS P 1)
    M.toBlocks₂₂ (colS C 0) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS M 0) *
    path1 R 3 (rowS C 0) (colS P 0) / 8 - C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS C 1) (colS C 0) / 8 - C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R 1 (rowS M 1) (colS P 0) / 8 - C ip iq * path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 1) *
    path1 R 1 (rowS C 1) (colS C 0) / 8 + C ip iq * path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS M 1) *
    path1 R 3 (rowS C 1) (colS P 0) / 16 - C ip iq * path1 R (-1) (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * path1 R (-1) (rowS C 1) (colS P 0) *
    path1 R (-1) (rowS M 0) (colS M 0) / 16 - C ip iq * path1 R (-1) (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip iq * path1 R 1 (rowS M 0) (colS C 0) *
    path1 R 1 (rowS M 1) (colS P 0) / 8 - C ip iq * path1 R (-3) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) / 8 - C ip iq * path1 R (-1) (rowS M 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS C 0) / 16 + C ip iq * path1 R 1 (rowS M 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) / 8 + C ip iq * path1 R (-1) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 1) (colS C 1) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) / 8 + C ip iq * path1 R 1 (rowS M 1) (colS M 1) *
    path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip iq * path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS C 1) / 8 - C ip ip * C ip iq * P ip ip *
    pathSq R 1 (rowS M 1) (colS M 0) / 8 + C ip ip * C ip iq * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) / 16 - C ip ip * C ip iq * P iq ip *
    pathSq R 1 (rowS M 1) (colS M 1) / 16 + C ip ip * C ip iq * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) / 8 + C ip ip * C ip iq * M ip ip *
    pathSq R (-1) (rowS C 1) (colS C 0) / 8 + C ip ip * C ip iq * M ip ip *
    pathSq R 1 (rowS M 1) (colS P 0) / 8 + C ip ip * C ip iq * M ip ip *
    pathSq R (-3) (rowS P 1) (colS M 0) / 8 - C ip ip * C ip iq * M iq iq *
    pathSq R 1 (rowS C 1) (colS C 0) / 8 - C ip ip * C ip iq * M iq iq *
    pathSq R 3 (rowS M 1) (colS P 0) / 8 - C ip ip * C ip iq * M iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) / 8 - C ip iq * P iq ip * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) / 16 - C ip iq * P iq ip * M ip iq *
    pathSq R 1 (rowS M 1) (colS C 0) / 16 + C ip iq * P iq ip * M iq ip *
    pathSq R (-3) (rowS C 0) (colS M 1) / 16 + C ip iq * P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) / 16 - C ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS M 1) / 8 + C ip iq * P iq iq * M iq ip *
    pathSq R (-3) (rowS C 1) (colS M 1) / 8 - C ip iq * P iq iq * M iq ip *
    pathSq R 1 (rowS M 1) (colS C 1) / 8 + C ip iq * P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) / 8 + C ip iq * M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS P 0) / 16 + C ip iq * M ip iq * M iq ip *
    pathSq R (-3) (rowS P 1) (colS C 0) / 16 - C ip iq * M iq ip * M iq iq *
    pathSq R 1 (rowS C 1) (colS P 1) / 8 + C ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS P 1) / 8 - C ip iq * M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) / 8 + C ip iq * M iq ip * M iq iq *
    pathSq R (-3) (rowS P 1) (colS C 1) / 8) + ci ν ^ (2 : ℕ) * (C ip iq * pathW (rowS C 1) [R (-1),
    C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS C 1) [R (-1),
    C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip iq * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS C 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS M 1) [R 1,
    P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip iq * pathW (rowS P 1) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 + C ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 + C ip ip ^ (2 : ℕ) * C ip iq * pathW
    (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 + C ip ip ^ (2 : ℕ) * C ip iq * pathW
    (rowS M 1) [R 1, R 1, R 1] (colS C 0) / 4 - C ip ip * C ip iq * pathW (rowS C 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C ip iq * pathW (rowS C 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * pathW (rowS C 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS C 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS C 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    R 1, M.toBlocks₂₂, R 3] (colS P 0) / 4 - C ip ip * C ip iq * pathW (rowS M 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) / 4 - C ip ip * C ip iq * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    R (-1), M.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    R (-1), P.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip iq * M iq ip * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) / 4 - C ip iq * M iq ip * pathW (rowS M 1) [R 1,
    P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS M 1) [R 1,
    R 1, C.toBlocks₂₂, R 1] (colS P 1) / 4 - C ip iq * M iq ip * pathW (rowS M 1) [R 1,
    R 1, P.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    C.toBlocks₂₂, R (-3), R (-3)] (colS M 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) / 4 - C ip iq * M iq ip * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS C 1) / 4 - C ip iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * path1 R 1 (rowS C 0) (colS C 0) *
    pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) (rowS C 1) (colS C 1) / 4 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip iq * path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C ip iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R 1 (rowS M 1) (colS C 0) / 4 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 1) (colS C 1) / 4 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R 1 (rowS M 1) (colS P 1) / 4 - C ip iq * path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-3) (rowS P 1) (colS M 1) / 4 - C ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R 1 (rowS M 1) (colS C 0) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS C 1) [R (-1),
    R (-1), R (-1)] (colS C 1) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1, R 1]
    (colS P 1) / 4 + C ip ip * C ip iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)]
    (colS M 1) / 4 + C ip iq * C iq iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)]
    (colS C 1) / 4 + C ip iq * C iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) / 4 +
    C ip iq * C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) / 4 +
    C ip iq * P ip iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) / 4 +
    C ip iq * P ip iq * M iq ip * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) / 4))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1p11` is the critical row `p` of c₅(−1) for its term**: `c5m1p11 ν R C P M` is
`solveR ν R (-1) t ip` for the term `t = resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)` of
`ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1p11_eq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j)) :
    c5m1p11 ν R C P M = solveR ν R (-1) (resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)) ip := by
  rw [c5m1p11, (cjS_one _).trans (cj_resC1p1 ν R C P M hR hC), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB4, ci]
  qpoly_rfl

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **c₅(−1) at the stable rows for the term `resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)`, dotted
with a row vector `u`, expanded** (296 monomials): `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term `t` of
`ModalSixthOrder.resC5m1`, distributed into monomials in the critical entries, `(jν)⁻¹` and path
words (`u` is the first vector of one path word in each monomial), grouped by the powers of
`(jν)⁻¹`; read at `u = rowS P 0` (`(A₊)_{p·}`) in `resA6x5f` and at `u = rowS C 1` (`C_{q·}`) in
`resB6x3c`. -/
def c5m1s11 (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (ci ν ^ (3 : ℕ) * (C ip ip * C iq ip ^ (2 : ℕ) * M ip iq * pathSq R (-1) u (colS C 1) / 8 +
    C ip ip ^ (2 : ℕ) * C iq ip * M iq iq * pathSq R (-1) u (colS C 1) / 8 - 3 * C ip ip * P iq ip *
    M iq iq ^ (2 : ℕ) * pathSq R (-1) u (colS C 1) / 32 - C ip iq * C iq ip ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) u (colS C 1) / 4 + C ip iq * P iq iq * M iq ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 4 - C iq ip ^ (2 : ℕ) * C iq iq * M ip iq *
    pathSq R (-1) u (colS C 1) / 8 + C iq ip * C iq iq ^ (2 : ℕ) * M iq iq *
    pathSq R (-1) u (colS C 1) / 8 - C iq ip * P ip ip * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 16 + C iq ip * P ip ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 16 - C iq ip * P iq iq * M ip ip ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 16 - 3 * C iq ip * P iq iq * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 16 + 3 * C iq iq * P iq ip * M iq iq ^ (2 : ℕ) *
    pathSq R (-1) u (colS C 1) / 32 + C ip ip * C ip iq * C iq ip * M iq ip *
    pathSq R (-1) u (colS C 1) / 8 - C ip ip * C iq ip * C iq iq * M iq iq *
    pathSq R (-1) u (colS C 1) / 4 - C ip ip * P ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 8 + C ip ip * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 8 + C ip ip * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) / 64 + C ip ip * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) / 8 - C ip iq * C iq ip * C iq iq * M iq ip *
    pathSq R (-1) u (colS C 1) / 8 + C ip iq * P iq ip * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) / 32 + 5 * C ip iq * P iq ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 32 - C iq ip * P ip ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) / 32 - C iq ip * P ip iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) / 4 + C iq ip * P ip iq * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 2 + 5 * C iq ip * P iq ip * M ip ip * M ip iq *
    pathSq R (-1) u (colS C 1) / 32 - 9 * C iq ip * P iq ip * M ip iq * M iq iq *
    pathSq R (-1) u (colS C 1) / 32 + C iq ip * P iq iq * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 4 + 7 * C iq ip * P iq iq * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) / 32 + C iq iq * P ip ip * M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 8 - C iq iq * P iq ip * M ip ip * M iq iq *
    pathSq R (-1) u (colS C 1) / 8 - C iq iq * P iq ip * M ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) / 64 - C iq iq * P iq iq * M ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) / 8) + ci ν ^ (2 : ℕ) * (-C iq ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip ^ (2 : ℕ) *
    path1 R 1 (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 + M ip ip ^ (2 : ℕ) *
    path1 R (-1) (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 8 + M ip ip ^ (2 : ℕ) *
    path1 R (-3) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 8 + M iq iq ^ (2 : ℕ) *
    path1 R 3 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 8 + M iq iq ^ (2 : ℕ) *
    path1 R 1 (rowS P 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 8 - C ip ip * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * C iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 16 - C ip ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C ip iq * C iq ip *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C ip iq * C iq ip *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + C ip iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 + C ip iq * P iq ip *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 - C ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - C ip iq * M iq ip *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * C iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * C iq iq *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * P ip ip *
    path1 R 1 (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * P ip ip *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 + C iq ip * P ip ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 + C iq ip * P ip iq *
    path1 R 1 (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * P ip iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * P iq ip *
    path1 R 1 (rowS M 0) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 - C iq ip * P iq ip *
    path1 R (-1) (rowS M 0) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 + C iq ip * P iq iq *
    path1 R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 + C iq ip * P iq iq *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 - C iq ip * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip ip *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip ip *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip ip *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M ip ip *
    path1 R (-3) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M ip iq *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq ip *
    path1 R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq ip *
    path1 R 1 (rowS M 0) (colS P 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq ip *
    path1 R (-3) (rowS P 0) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq iq *
    path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq iq *
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS P 1) * pathSq R (-1) u (colS C 1) / 4 - C iq ip * M iq iq *
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 + C iq iq * P iq ip *
    path1 R 1 (rowS M 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 16 + C iq iq * P iq iq *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + C iq iq * M iq iq *
    path1 R 1 (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + C iq iq * M iq iq *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 + C iq iq * M iq iq *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 + P ip ip * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 + P ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + P ip ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + P iq ip * M ip ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 + P iq ip * M ip ip *
    path1 R (-3) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 8 - P iq ip * M ip ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 + P iq ip * M ip ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 8 + P iq ip * M ip ip *
    path1 R (-1) (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 8 - P iq ip * M ip ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - P iq ip * M ip iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 16 - P iq ip * M ip iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R (-3) (rowS C 0) (colS M 1) * pathSq R (-1) u (colS C 1) / 16 - P iq ip * M iq ip *
    path1 R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 1) / 16 - P iq ip * M iq iq *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + P iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 + P iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 8 - P iq ip * M iq iq *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + P iq ip * M iq iq *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 8 + P iq ip * M iq iq *
    path1 R 3 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 8 + P iq iq * M ip ip *
    path1 R (-3) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 + P iq iq * M ip ip *
    path1 R (-1) (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 + P iq iq * M iq ip *
    path1 R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R (-3) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 4 + P iq iq * M iq ip *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq ip *
    path1 R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq iq *
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 - P iq iq * M iq iq *
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 + M ip ip * M iq ip *
    path1 R (-1) (rowS C 1) (colS P 1) * pathSq R (-1) u (colS C 1) / 4 + M ip ip * M iq ip *
    path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - M ip ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - M ip ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - M ip iq * M iq ip *
    path1 R (-1) (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 16 - M ip iq * M iq ip *
    path1 R (-3) (rowS P 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 16 + M iq ip * M iq iq *
    path1 R 3 (rowS C 0) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 - M iq ip * M iq iq *
    path1 R 1 (rowS C 1) (colS P 1) * pathSq R (-1) u (colS C 1) / 4 - M iq ip * M iq iq *
    path1 R (-1) (rowS C 1) (colS P 1) * pathSq R (-1) u (colS C 1) / 4 + M iq ip * M iq iq *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 4 - M iq ip * M iq iq *
    path1 R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - M iq ip * M iq iq *
    path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 4) + ci ν * (C iq ip *
    M ip ip * pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 - C iq ip *
    M iq iq * pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 - C iq ip *
    pathSq R (-1) u (colS C 1) * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 -
    C iq ip * pathSq R (-1) u (colS C 1) * path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 +
    C iq ip * pathSq R (-1) u (colS C 1) * path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂
    (colS M 1) / 2 + C iq ip * pathSq R (-1) u (colS C 1) * path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂
    (colS C 1) / 2 - C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 1 (rowS M 0) C.toBlocks₂₂
    (colS C 0) / 2 - C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 3 (rowS M 0) M.toBlocks₂₂
    (colS P 0) / 2 - C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂
    (colS M 0) / 2 + C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 1 (rowS M 1) C.toBlocks₂₂
    (colS C 1) / 2 + C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 3 (rowS M 1) M.toBlocks₂₂
    (colS P 1) / 2 + C iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂
    (colS M 1) / 2 - C iq ip * pathSq R (-1) u (colS C 1) * path2 R (-3) (-1) (rowS P 0)
    M.toBlocks₂₂ (colS M 0) / 2 + C iq ip * pathSq R (-1) u (colS C 1) * path2 R (-3) (-1)
    (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 + P ip ip * pathSq R (-1) u (colS C 1) * path2 R (-1) 1
    (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 + P ip ip * pathSq R (-1) u (colS C 1) * path2 R 1 1
    (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 + P ip ip * pathSq R (-1) u (colS C 1) * path2 R 1 3
    (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 - P iq ip * pathSq R (-1) u (colS C 1) * path2 R (-3)
    (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 + P iq ip * pathSq R (-1) u (colS C 1) * path2 R
    (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 - P iq ip * pathSq R (-1) u (colS C 1) * path2 R
    (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 - P iq ip * pathSq R (-1) u (colS C 1) * path2
    R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq ip * pathSq R (-1) u (colS C 1) * path2 R
    1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 + P iq ip * pathSq R (-1) u (colS C 1) * path2 R 1 3
    (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 - P iq iq * pathSq R (-1) u (colS C 1) * path2 R (-3)
    (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 - P iq iq * pathSq R (-1) u (colS C 1) * path2 R
    (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 - P iq iq * pathSq R (-1) u (colS C 1) * path2
    R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2 R
    (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2
    R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2 R
    (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2
    R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2 R 1
    (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2 R
    (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 - M ip ip * pathSq R (-1) u (colS C 1) * path2
    R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + M iq iq * pathSq R (-1) u (colS C 1) *
    path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 + M iq iq *
    pathSq R (-1) u (colS C 1) * path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 +
    path1 R 1 (rowS M 1) (colS M 0) * path1 R 3 (rowS C 0) (colS P 0) *
    pathSq R (-1) u (colS C 1) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 -
    path1 R (-1) (rowS C 0) (colS M 0) * path1 R 1 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS C 1) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 +
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R 1 (rowS C 1) (colS C 0) *
    pathSq R (-1) u (colS C 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 +
    path1 R 1 (rowS M 1) (colS M 1) * path1 R 3 (rowS C 1) (colS P 0) *
    pathSq R (-1) u (colS C 1) / 4 - path1 R (-1) (rowS C 1) (colS C 0) *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 +
    path1 R (-1) (rowS C 1) (colS M 1) * path1 R 3 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS C 1) / 2 + path1 R (-1) (rowS C 1) (colS M 1) *
    path1 R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 -
    path1 R (-1) (rowS C 1) (colS P 0) * path1 R (-1) (rowS M 0) (colS M 0) *
    pathSq R (-1) u (colS C 1) / 4 - path1 R (-1) (rowS C 1) (colS P 1) *
    path1 R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 -
    path1 R 1 (rowS M 0) (colS C 0) * path1 R 1 (rowS M 1) (colS P 0) *
    pathSq R (-1) u (colS C 1) / 2 - path1 R (-3) (rowS P 1) (colS M 0) *
    path1 R 1 (rowS M 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 -
    path1 R (-1) (rowS M 0) (colS M 0) * path1 R (-3) (rowS P 1) (colS C 0) *
    pathSq R (-1) u (colS C 1) / 4 + path1 R 1 (rowS M 1) (colS C 1) *
    path1 R 3 (rowS M 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 2 +
    path1 R (-1) (rowS P 1) (colS M 0) * path1 R 1 (rowS M 1) (colS C 1) *
    pathSq R (-1) u (colS C 1) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
    path1 R 1 (rowS P 0) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 +
    path1 R 1 (rowS M 1) (colS M 1) * path1 R 1 (rowS P 1) (colS C 0) *
    pathSq R (-1) u (colS C 1) / 4 - path1 R (-1) (rowS M 1) (colS M 0) *
    path1 R (-3) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 + C ip ip * C iq ip *
    pathSq R (-1) (rowS C 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 - C ip ip * C iq ip *
    pathSq R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 2 + C ip ip * C iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * C iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS C 1) / 2 - C ip ip * P ip ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS M 0) / 2 + C ip ip * P iq ip *
    pathSq R (-1) (rowS M 0) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - C ip ip * P iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS M 1) / 4 + C ip ip * P iq iq *
    pathSq R (-1) (rowS M 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 + C ip ip * M ip ip *
    pathSq R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 + C ip ip * M ip ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 0) / 2 + C ip ip * M ip ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 - C ip ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 - C ip iq * C iq ip *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 2 - C ip iq * C iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS C 0) * pathSq R (-1) u (colS C 1) / 2 + C ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 0) / 2 + C ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C iq ip * M ip ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) / 2 + C iq ip * M ip ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C iq ip * M iq ip *
    pathSq R (-1) (rowS C 0) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 + C iq ip * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 0) (colS P 1) / 2 + C iq ip * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) / 2 - C iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS M 1) / 2 - P iq ip * M ip iq *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) / 4 - P iq ip * M ip iq *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS C 0) / 4 + P iq ip * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS C 0) (colS M 1) / 4 + P iq ip * M iq ip *
    pathSq R (-1) (rowS M 0) (colS C 1) * pathSq R (-1) u (colS C 1) / 4 - P iq iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS M 1) * pathSq R (-1) u (colS C 1) / 2 + P iq iq * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS C 1) (colS M 1) / 2 - P iq iq * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS C 1) / 2 + P iq iq * M iq ip *
    pathSq R (-1) (rowS M 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 + M ip iq * M iq ip *
    pathSq R (-1) (rowS C 1) (colS P 0) * pathSq R (-1) u (colS C 1) / 4 + M ip iq * M iq ip *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 0) / 4 - M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS C 1) (colS P 1) / 2 + M iq ip * M iq iq *
    pathSq R (-1) (rowS C 1) (colS P 1) * pathSq R (-1) u (colS C 1) / 2 - M iq ip * M iq iq *
    pathSq R (-1) (rowS P 1) (colS C 1) * pathSq R (-1) u (colS C 1) / 2 + M iq ip * M iq iq *
    pathSq R (-1) u (colS C 1) * pathSq R (-3) (rowS P 1) (colS C 1) / 2) +
    (-path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) *
    pathSq R (-1) u (colS C 1) - path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) (rowS C 1) (colS C 1) * pathSq R (-1) u (colS C 1) + pathSq R (-1) u (colS C 1) *
    pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathSq R (-1) u (colS C 1) * pathW (rowS C 1)
    [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS C 1) * pathW
    (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
    pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    P.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathSq R (-1) u (colS C 1) * pathW
    (rowS M 1) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathSq R (-1) u (colS C 1) *
    pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) +
    pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)]
    (colS M 0) + pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1,
    M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathSq R (-1) u (colS C 1) * pathW (rowS M 1)
    [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathSq R (-1) u (colS C 1) * pathW
    (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3),
    C.toBlocks₂₂, R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathSq R (-1) u (colS C 1) * pathW
    (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
    pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1]
    (colS C 0) + C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    R (-1), R (-1)] (colS M 0) + C ip ip ^ (2 : ℕ) * pathSq R (-1) u (colS C 1) * pathW (rowS M 1)
    [R 1, R 1, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS C 1) *
    pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) -
    C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1]
    (colS C 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1,
    M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathSq R (-1) u (colS C 1) *
    pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂, R 3] (colS P 0) - C ip ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
    C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)]
    (colS M 0) - C ip ip * pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3),
    R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) -
    M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), P.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS P 1) - M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂, R (-3)]
    (colS M 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1,
    C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1)
    [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathSq R (-1) u (colS C 1) *
    pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), R (-3)]
    (colS M 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3),
    M.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂, R (-3)] (colS M 1) - M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)]
    (colS C 1) - path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) u (colS C 1) - path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) u (colS C 1) *
    pathSq R 1 (rowS M 1) (colS C 0) - path1 R (-1) (rowS C 1) (colS M 0) *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) -
    path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) - path1 R 3 (rowS M 0) (colS P 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) -
    path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) u (colS C 1) *
    pathSq R 1 (rowS M 1) (colS C 0) - path1 R 1 (rowS M 1) (colS C 0) *
    pathSq R (-1) u (colS C 1) * pathSq R 1 (rowS M 1) (colS P 1) -
    path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) u (colS C 1) *
    pathSq R (-3) (rowS P 1) (colS M 1) - path1 R (-1) (rowS P 0) (colS M 0) *
    pathSq R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) u (colS C 1) -
    path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) u (colS C 1) *
    pathSq R 1 (rowS M 1) (colS C 0) + C ip ip * M iq ip * pathSq R (-1) u (colS C 1) * pathW
    (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip *
    pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + C iq iq *
    M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) +
    C iq iq * M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) +
    C iq iq * M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS P 1) [R (-3), R (-3), R (-3)]
    (colS M 1) + P ip iq * M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS C 1) [R (-1),
    R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathSq R (-1) u (colS C 1) * pathW (rowS M 1)
    [R 1, R 1, R 1] (colS C 0)))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- **`c5m1s11 u` is the stable part of c₅(−1) for its term, dotted with `u`**:
`c5m1s11 u ν R C P M` is `u ⬝ᵥ (solveR ν R (-1) t)_Y` for the term
`t = resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)` of `ModalSixthOrder.resC5m1`. -/
@[tmio T, powerlib_foundation] theorem c5m1s11_eq (u : Y → ℂ) (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j)) :
    c5m1s11 u ν R C P M =
      u ⬝ᵥ fun y => solveR ν R (-1) (resB4 ν R C P M • cjS 1 (resC1p1 ν R C P M)) (Sum.inr y) := by
  rw [c5m1s11, (cjS_one _).trans (cj_resC1p1 ν R C P M hR hC), elim_smul, solveR_m1]
  simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
    dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, path1, pathSq, path2, pathW,
    List.foldr_cons, List.foldr_nil, Sum.elim_inr, resB4, ci]
  qpoly_rfl

end powerlib.ParametricResonance.ModalSixthExpandedShared4
