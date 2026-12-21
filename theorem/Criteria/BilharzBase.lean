import theorem.Criteria.BilharzQuartic

/-! # The Bilharz determinants: cubic and quartic layer

Import layer of the Bilharz criteria: it re-exports `theorem/Criteria/BilharzPolynomial.lean`
(the determinant polynomials), `theorem/Criteria/BilharzCubic.lean` and
`theorem/Criteria/BilharzQuartic.lean`, on which the quintic of `theorem/Criteria/Bilharz.lean`
is built. It declares nothing.

Source: proof split of the Bilharz criteria; see the header of
`theorem/Criteria/BilharzPolynomial.lean` for the literature and the method.

Results
* None of its own; re-exports `complexCubicHom_roots_re_neg_iff`,
  `complexQuartic_roots_re_neg_iff`, `complexQuarticHom_roots_re_neg_iff` and the polynomials
  `BilharzPoly.cubic2` … `BilharzPoly.quintic10`.

Scope.
* Static algebra of complex polynomials; no model family.
-/
