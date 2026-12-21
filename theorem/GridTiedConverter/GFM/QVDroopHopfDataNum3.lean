import theorem.GridTiedConverter.GFM.QVDroopHopfDataNum2

/-! # Q–V droop on the Hopf surface, part `DataNum3`

Part `DataNum3` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopfNum3` — Part 3 of `hopfNum`.
* `hopfNum` — **The numerator of `ℓ₁` on the Hopf surface** (269 monomials in
  `M, D, ω_q, ω, k, c, μ`, in 3 parts): `ℓ₁ = hopfNum/hopfDen` at the critical pair `hopfQ`,
  `hopfP`.
* `hopfDen` — The denominator `4 c² ω³ L ((L² + M² ω²)(L² + 4 M² ω²))`, `L = D + M ω_q k`.
* `hopfR` — The resolvent vector `r = A⁻¹ B(q, q̄)` (real).
* `hopfS` — The resolvent vector `s = (2iω − A)⁻¹ B(q, q)`.
* `hopfJ` — The Jacobian on the Hopf surface.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.
-/

noncomputable section
namespace powerlib.GFM.QVDroop
open Complex Matrix Polynomial
open powerlib.Dynamics (State mk3 mk3_zero mk3_one mk3_two state3_ext)
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.Criteria (droopJacobian)

section Core

/-- Part 3 of `hopfNum`. -/
def hopfNum3 (M D ω w k c μ : ℝ) : ℝ :=
    -13 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 21 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + 7 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ)
    - 12 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 12 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + 5 * M ^ (2:ℕ) * D ^ (3:ℕ) * ω * w ^ (6:ℕ) * k * c ^ (2:ℕ)
    - 3 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (5:ℕ) * c ^ (4:ℕ) * μ
    - 4 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ) * μ
    - 3 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (3:ℕ) * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - 7 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - 5 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ
    - 4 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ
    - 10 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - 5 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - 2 * M ^ (2:ℕ) * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k * c ^ (4:ℕ) * μ
    + M ^ (2:ℕ) * D * ω ^ (5:ℕ) * k ^ (5:ℕ) * c ^ (4:ℕ)
    - M ^ (2:ℕ) * D * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (6:ℕ) * μ ^ (2:ℕ)
    - 2 * M ^ (2:ℕ) * D * ω ^ (5:ℕ) * k * c ^ (8:ℕ) * μ ^ (4:ℕ)
    + 7 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ)
    + 8 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (6:ℕ) * μ ^ (2:ℕ)
    + 6 * M ^ (2:ℕ) * D * ω * w ^ (4:ℕ) * k * c ^ (4:ℕ) - M * D ^ (6:ℕ) * ω ^ (8:ℕ) * k ^ (8:ℕ)
    - 5 * M * D ^ (6:ℕ) * ω ^ (8:ℕ) * k ^ (6:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M * D ^ (6:ℕ) * ω ^ (8:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (4:ℕ)
    - 3 * M * D ^ (6:ℕ) * ω ^ (6:ℕ) * w ^ (2:ℕ) * k ^ (6:ℕ)
    - 3 * M * D ^ (6:ℕ) * ω ^ (6:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 3 * M * D ^ (6:ℕ) * ω ^ (6:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (4:ℕ)
    - 3 * M * D ^ (6:ℕ) * ω ^ (4:ℕ) * w ^ (4:ℕ) * k ^ (4:ℕ)
    + 2 * M * D ^ (6:ℕ) * ω ^ (4:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - M * D ^ (6:ℕ) * ω ^ (2:ℕ) * w ^ (6:ℕ) * k ^ (2:ℕ)
    - 3 * M * D ^ (5:ℕ) * ω ^ (7:ℕ) * k ^ (6:ℕ) * c ^ (2:ℕ) * μ
    - 5 * M * D ^ (5:ℕ) * ω ^ (7:ℕ) * k ^ (5:ℕ) * c ^ (2:ℕ) * μ
    - 3 * M * D ^ (5:ℕ) * ω ^ (7:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    - 8 * M * D ^ (5:ℕ) * ω ^ (7:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    - M * D ^ (5:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ) * μ
    - 4 * M * D ^ (5:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 8 * M * D ^ (5:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    + 4 * M * D ^ (5:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ ^ (3:ℕ)
    + 2 * M * D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + M * D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    + 2 * M * D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    + M * D ^ (4:ℕ) * ω ^ (6:ℕ) * k ^ (6:ℕ) * c ^ (2:ℕ)
    - 4 * M * D ^ (4:ℕ) * ω ^ (6:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 3 * M * D ^ (4:ℕ) * ω ^ (6:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 5 * M * D ^ (4:ℕ) * ω ^ (6:ℕ) * k ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (4:ℕ)
    - 4 * M * D ^ (4:ℕ) * ω ^ (6:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 3 * M * D ^ (4:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ)
    - 12 * M * D ^ (4:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 9 * M * D ^ (4:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + M * D ^ (4:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (4:ℕ)
    + M * D ^ (4:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 5 * M * D ^ (4:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    + M * D ^ (4:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - M * D ^ (4:ℕ) * w ^ (6:ℕ) * c ^ (2:ℕ)
    - 3 * M * D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ) * μ
    - 2 * M * D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ
    - 3 * M * D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - 5 * M * D ^ (3:ℕ) * ω ^ (5:ℕ) * k * c ^ (6:ℕ) * μ ^ (3:ℕ)
    + M * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ
    - 2 * M * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ
    + 2 * M * D ^ (2:ℕ) * ω ^ (4:ℕ) * k ^ (4:ℕ) * c ^ (4:ℕ)
    + M * D ^ (2:ℕ) * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (2:ℕ)
    - M * D ^ (2:ℕ) * ω ^ (4:ℕ) * c ^ (8:ℕ) * μ ^ (4:ℕ)
    - M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (6:ℕ) * μ ^ (2:ℕ)
    - 2 * M * D ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (4:ℕ)
    - D ^ (7:ℕ) * ω ^ (7:ℕ) * k ^ (5:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - D ^ (7:ℕ) * ω ^ (7:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (4:ℕ)
    - D ^ (7:ℕ) * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - D ^ (6:ℕ) * ω ^ (6:ℕ) * k ^ (5:ℕ) * c ^ (2:ℕ) * μ
    - D ^ (6:ℕ) * ω ^ (6:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ) * μ
    - D ^ (6:ℕ) * ω ^ (6:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    - 2 * D ^ (6:ℕ) * ω ^ (6:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (3:ℕ)
    - D ^ (6:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - D ^ (6:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 2 * D ^ (6:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ ^ (3:ℕ)
    + D ^ (5:ℕ) * ω ^ (5:ℕ) * k ^ (5:ℕ) * c ^ (2:ℕ)
    - D ^ (5:ℕ) * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - D ^ (5:ℕ) * ω ^ (5:ℕ) * k * c ^ (6:ℕ) * μ ^ (4:ℕ)
    - D ^ (5:ℕ) * ω ^ (5:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ)
    - 2 * D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 2 * D ^ (5:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - D ^ (4:ℕ) * ω ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ) * μ
    - D ^ (4:ℕ) * ω ^ (4:ℕ) * k * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - D ^ (4:ℕ) * ω ^ (4:ℕ) * c ^ (6:ℕ) * μ ^ (3:ℕ)
    - D ^ (4:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (4:ℕ) * μ
    + D ^ (3:ℕ) * ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (4:ℕ)
    + D ^ (3:ℕ) * ω ^ (3:ℕ) * k * c ^ (6:ℕ) * μ ^ (2:ℕ)
    + D ^ (3:ℕ) * ω * w ^ (2:ℕ) * k * c ^ (4:ℕ)

/-- **The numerator of `ℓ₁` on the Hopf surface** (269 monomials in
`M, D, ω_q, ω, k, c, μ`, in 3 parts): `ℓ₁ = hopfNum/hopfDen` at the critical pair `hopfQ`,
`hopfP`. -/
def hopfNum (M D ω w k c μ : ℝ) : ℝ :=
  hopfNum1 M D ω w k c μ + hopfNum2 M D ω w k c μ + hopfNum3 M D ω w k c μ

/-- The denominator `4 c² ω³ L ((L² + M² ω²)(L² + 4 M² ω²))`, `L = D + M ω_q k`. -/
def hopfDen (M D ω w k c : ℝ) : ℝ :=
  4 * c ^ 2 * w ^ 3 * hopfL M D ω k * hopfQ1 M D ω w k * hopfQ4 M D ω w k

/-- The resolvent vector `r = A⁻¹ B(q, q̄)` (real). -/
def hopfR (M D ω w k c μ : ℝ) : Fin 3 → ℂ :=
  ![((hopfR0 M D ω w k c μ : ℝ) : ℂ), 0, ((hopfR2 M D ω w k c μ : ℝ) : ℂ)]

/-- The resolvent vector `s = (2iω − A)⁻¹ B(q, q)`. -/
def hopfS (M D ω w k c μ : ℝ) : Fin 3 → ℂ :=
  ![((hopfS0re M D ω w k c μ : ℝ) : ℂ) + ((hopfS0im M D ω w k c μ : ℝ) : ℂ) * I,
    ((hopfS1re M D ω w k c μ : ℝ) : ℂ) + ((hopfS1im M D ω w k c μ : ℝ) : ℂ) * I,
    ((hopfS2re M D ω w k c μ : ℝ) : ℂ) + ((hopfS2im M D ω w k c μ : ℝ) : ℂ) * I]

/-- The Jacobian on the Hopf surface. -/
abbrev hopfJ (M D ω w k c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  droopJacobian M D ω (hopfA M D ω w k) (hopfB D ω w k c) c k

end Core
end powerlib.GFM.QVDroop
