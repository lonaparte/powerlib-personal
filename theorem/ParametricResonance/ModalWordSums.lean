import theorem.ParametricResonance.ModalSixthModes

/-! # The harmonic solve at diagonal and Jordan resolvents

From the sixth order on the harmonics of the recursion are computed with the solve
`BlockThirdOrderClosedForm.solveR` rather than written out as path words (`ModalSixthOrder`,
`ModalSixthModes`); the path words of every length through diagonal and Jordan resolvents are
`ModalFourthOrder.pathW_modalRes_runWord` and `ModalFourthOrder.pathW_jordanRes_runWord`. This
file gives the solve at diagonal and Jordan resolvents.

* `solveR_modalRes`, `solveR_jordanRes`: the solve of the recursion at diagonal resolvents divides
  the stable part mode by mode, `yᵢ ↦ yᵢ/(jmν − λᵢ)`; at Jordan resolvents
  `yᵢ ↦ ∑_{a<q} ∑ⱼ (N^a)ᵢⱼ yⱼ/(jmν − λⱼ)^{a+1}`. With `ModalSixthModes.coeffs6_modal`,
  `ModalSixthModes.coeffs6_jordan` this writes `c₅(m)`, `a₆`, `b₆` and `resSixthK` of a
  diagonalizable or Jordan stable block as nested finite sums over the modes.

Scope.
* Generic mathematics: complex `Y × Y` matrices (`Y` finite), any `ν`, any `λ` (Lean's inverse at
  a pole `jmν = λᵢ`); no hypothesis on `N` for the Jordan solve.
* The sixth-order coefficients `a₆`, `b₆` written out monomial by monomial (2.6–2.9 · 10⁴
  monomials, for real data) are `ModalSixthExpanded.resA6_expanded`, `resB6_expanded`; over the
  modes they are the nested sums obtained from `solveR_modalRes`, `solveR_jordanRes` and
  `ModalFourthOrder.pathW_modalRes_runWord`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the sixth-order words as sums over the modes, left
open in `theorem/ParametricResonance/ModalSixthModes.lean`, Scope);
`ModalThirdOrder.modalRes`, `ModalThirdOrder.jordanRes`, `JordanStableBlock.jordanRes_apply`,
`BlockThirdOrderClosedForm.solveR` (`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/JordanStableBlock.lean`,
`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`); the resolvent of a Jordan block
(Kato, *Perturbation Theory for Linear Operators*, Ch. I §5.3).

Results.
* `solveR_modalRes`, `solveR_jordanRes` — the solve at diagonal and Jordan resolvents.

Corrections.
None: an extension (the modal and Jordan forms of the solve `solveR` used by `ModalSixthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalWordSums

open Matrix Complex Finset
open ModalThirdOrder (modalRes jordanRes)
open JordanStableBlock (jordanRes_apply)
open BlockThirdOrderClosedForm (solveR)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The solve at diagonal resolvents**: `solveR ν (modalRes ν λ) m v` keeps the critical
solve and divides the stable part mode by mode, `yᵢ ↦ yᵢ/(jmν − λᵢ)`. -/
@[tmio T, powerlib_foundation] theorem solveR_modalRes (ν : ℝ) (lam : Y → ℂ) (m : ℤ)
    (v : Fin 2 ⊕ Y → ℂ) :
    solveR ν (modalRes ν lam) m v =
      Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
        v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))]
        (fun i => v (Sum.inr i) / (I * (m : ℂ) * (ν : ℂ) - lam i)) := by
  rw [solveR]
  congr 1
  funext i
  rw [modalRes, mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- **The solve at Jordan resolvents**: `solveR ν (jordanRes ν λ N q) m v` keeps the critical
solve, and its stable part is `yᵢ ↦ ∑_{a<q} ∑ⱼ (N^a)ᵢⱼ yⱼ/(jmν − λⱼ)^{a+1}`. -/
@[tmio T, powerlib_foundation] theorem solveR_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) :
    solveR ν (jordanRes ν lam N q) m v =
      Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
        v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))]
        (fun i => ∑ a ∈ Finset.range q, ∑ j, (N ^ a) i j * v (Sum.inr j) /
          (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1)) := by
  rw [solveR]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, jordanRes_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end powerlib.ParametricResonance.ModalWordSums
