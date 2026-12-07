import theorem.WPT.Bifurcation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Parity–time symmetric power transfer: the free oscillation

The model layer of `theorem/WPT/PTSymmetry.lean` (see its header for the model boundary and the
source): a free oscillation of an inductive link is a nonzero current pair solving its phasor
equations without a source, that is a null vector of the loaded impedance matrix.

Model boundary. The coil pair `w : Passive.Coupled` (boundary of `theorem/Passive/Coupled.lean`),
the secondary terminated by the load `R_L`, one real angular frequency `ω`, RMS phasors in
sinusoidal steady state; no source, gain element or hypothesis on the resistances yet.

Source: Mathlib `Matrix.exists_mulVec_eq_zero_iff` (a nonzero solution exists iff the determinant
vanishes).

Results.
* `Oscillates` (the link `⟨w, R_L, ω⟩` of `theorem/WPT/Link.lean` solving its equations with zero
  source voltage), `loadedMatrix` (`Z(jω) + diag(0, R_L)`), `oscillates_iff_mulVec`,
  `exists_oscillation_iff_det` (a free oscillation exists iff `det = 0`).
-/

noncomputable section

namespace powerlib.WPT.PT

open Complex Matrix

/-- A free oscillation: the link `⟨w, R_L, ω⟩` solves its phasor equations with zero source
voltage. -/
def Oscillates (w : Passive.Coupled) (RL ω : ℝ) (I₁ I₂ : ℂ) : Prop :=
  (⟨w, RL, ω⟩ : Link).Solves 0 I₁ I₂

/-- The loaded impedance matrix `Z(jω) + diag(0, R_L)`. -/
def loadedMatrix (w : Passive.Coupled) (RL ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  w.impedanceMatrix (ω * I) + !![0, 0; 0, (RL : ℂ)]

/-- A free oscillation is a null vector of the loaded impedance matrix. -/
@[tmio M, powerlib_domain] theorem oscillates_iff_mulVec (w : Passive.Coupled) (RL ω : ℝ)
    (I₁ I₂ : ℂ) : Oscillates w RL ω I₁ I₂ ↔ loadedMatrix w RL ω *ᵥ ![I₁, I₂] = 0 := by
  rw [Oscillates, Link.solves_iff]
  simp only [loadedMatrix, Passive.Coupled.impedanceMatrix, Matrix.add_mulVec, funext_iff,
    Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Pi.add_apply, Pi.zero_apply, Link.Z₁, Link.Z₂,
    Link.mutualReactance]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩

/-- A free oscillation exists exactly when the loaded impedance matrix is singular
(Mathlib `Matrix.exists_mulVec_eq_zero_iff`). -/
@[tmio M, powerlib_domain] theorem exists_oscillation_iff_det (w : Passive.Coupled) (RL ω : ℝ) :
    (∃ I₁ I₂ : ℂ, (I₁ ≠ 0 ∨ I₂ ≠ 0) ∧ Oscillates w RL ω I₁ I₂) ↔
      (loadedMatrix w RL ω).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨I₁, I₂, hne, h⟩
    refine ⟨![I₁, I₂], fun h0 => ?_, (oscillates_iff_mulVec w RL ω I₁ I₂).mp h⟩
    rcases hne with h' | h'
    · exact h' (by simpa using congrFun h0 0)
    · exact h' (by simpa using congrFun h0 1)
  · rintro ⟨v, hv, h⟩
    refine ⟨v 0, v 1, ?_, ?_⟩
    · by_contra hc
      obtain ⟨h0, h1⟩ := not_or.mp hc
      apply hv
      funext i
      fin_cases i
      exacts [not_not.mp h0, not_not.mp h1]
    · rw [oscillates_iff_mulVec]
      convert h using 2
      funext i
      fin_cases i <;> rfl

end powerlib.WPT.PT
