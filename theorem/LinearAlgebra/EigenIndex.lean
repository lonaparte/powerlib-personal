import theorem.Attributes
import dependencies.Mathlib

/-! # The index of an eigenvalue and semisimplicity (foundation)

Two notions that the spectral results of the library state about one eigenvalue `μ` of a complex
square matrix `A`, named once here instead of being written out in every statement:

* the **index** `eigIndex A μ` of `μ`, its multiplicity as a root of the minimal polynomial of
  `A`: the size of the largest Jordan block of `μ` (`0` when `μ` is not an eigenvalue); it is the
  order of the pole of the resolvent `(z − A)⁻¹` at `μ` and the exponent in the Puiseux rate
  `|μ_ε − μ| = O(ε^{1/eigIndex})` of a perturbed eigenvalue;
* **semisimplicity** `SemisimpleAt A μ`: `ker (A − μ)² = ker (A − μ)` (every generalized
  eigenvector of `μ` of order two is an eigenvector: no Jordan block of `μ` larger than one; it
  holds trivially when `μ` is not an eigenvalue). Powers `‖Aᵏ‖` grow like `ρᵏ` exactly when the
  eigenvalues of modulus `ρ` are semisimple.

Scope.
* Complex square matrices over a finite index type `ι`; real matrices enter through their
  complexification `A.map (algebraMap ℝ ℂ)`. Definitions only; no model family.

Source: the Jordan decomposition (Horn and Johnson, *Matrix Analysis*, §3.1–3.3: the index of an
eigenvalue as its multiplicity in the minimal polynomial); audit item `U12 F10` of this library
(the semisimplicity condition and the index were written out inline in each statement). Read by
`theorem/LTI/PowerBounded.lean`, `theorem/Map/ExactRate.lean`,
`theorem/LinearAlgebra/ResolventGrowth.lean` and the boundary-rate and multiplier files of
`theorem/Periodic` and `theorem/ParametricResonance`.

Results.
* `eigIndex` — the index of an eigenvalue (multiplicity in the minimal polynomial).
* `SemisimpleAt` — `(A − μ)² v = 0 → (A − μ) v = 0` for every `v`.

Corrections.
None.

Family and connection conclusions.
None: definitions of linear algebra.
-/

namespace powerlib.LinearAlgebra

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The index of the eigenvalue `μ` of `A`**: its multiplicity as a root of the minimal
polynomial, the size of the largest Jordan block of `μ` (`0` if `μ` is not an eigenvalue). -/
noncomputable abbrev eigIndex (A : Matrix ι ι ℂ) (μ : ℂ) : ℕ :=
  (minpoly ℂ A).rootMultiplicity μ

/-- **`μ` is semisimple for `A`**: `ker (A − μ)² = ker (A − μ)`, i.e. every `v` with
`(A − μ)² v = 0` has `(A − μ) v = 0` (no Jordan block of `μ` of size two or more; trivially true
when `μ` is not an eigenvalue). -/
abbrev SemisimpleAt (A : Matrix ι ι ℂ) (μ : ℂ) : Prop :=
  ∀ v : ι → ℂ, (A - μ • (1 : Matrix ι ι ℂ)) ^ 2 *ᵥ v = 0 → (A - μ • (1 : Matrix ι ι ℂ)) *ᵥ v = 0

end powerlib.LinearAlgebra
