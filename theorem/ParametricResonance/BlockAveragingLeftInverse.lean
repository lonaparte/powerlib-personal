import theorem.ParametricResonance.BlockAveragingPhysical
import theorem.Periodic.InvariantSubsystem

/-! # Modal Floquet multipliers through a one-sided similarity

`BlockAveraging.spectrum_conj` states that the constant real similarity `P M Q` (`P Q = I`,
`Q P = I`) has the same complexified spectrum as `M`. One half of it needs only the left inverse
`Q P = I`: then `(P M Q) P = P M`, so the image of `P` is invariant under `P M Q`, on which it acts
as `M`, and every eigenvalue of `M` is one of `P M Q` (`Periodic.spectrum_subset_of_mul_eq`).
With `P` only left invertible (more physical states than modal ones), `P M Q` may have further
eigenvalues (`0` on the kernel of `Q`), so the converse inclusion needs `P Q = I`.

Scope.
* Generic: real matrices on finite index types, `P : X × (2 + Y)`, `Q : (2 + Y) × X` with
  `Q P = I`; the complexified spectrum.
* Generic mathematics; no model family.

Source: invariant subspaces of a linear map; `Periodic.spectrum_subset_of_mul_eq`
(`theorem/Periodic/InvariantSubsystem.lean`).

Results.
* `mem_spectrum_conj_of_left_inv` — every modal multiplier is a physical one when `Q P = I`.

Corrections.
* `BlockAveraging.spectrum_conj` asks for `P Q = I` as well; its inclusion from the modal to the
  physical spectrum holds without it.

Family and connection conclusions.
None: static evidence on linear maps (spectra).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAveraging
open Matrix

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Every modal Floquet multiplier is a physical one: with only `Q P = I`, an eigenvalue of `M` is
an eigenvalue of `P M Q` (`(P M Q) P = P M`, `Periodic.spectrum_subset_of_mul_eq`). -/
@[tmio T, powerlib_foundation] theorem mem_spectrum_conj_of_left_inv {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hQP : Q * P = 1) {M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {μ : ℂ} (h : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    μ ∈ spectrum ℂ ((P * M * Q).map (algebraMap ℝ ℂ)) := by
  refine Periodic.spectrum_subset_of_mul_eq (E := P) ?_ hQP h
  rw [Matrix.mul_assoc, hQP, Matrix.mul_one]

end powerlib.ParametricResonance.BlockAveraging
