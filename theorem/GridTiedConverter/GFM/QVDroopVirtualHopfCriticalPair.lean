import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfAlgebra
import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfResolvent

/-! # Q–V droop with a virtual impedance on the Hopf surface, part `CriticalPair`

Part `CriticalPair` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; see its header for the
model boundary and the literature.

Results
* `hopf_isCriticalPair_firstLyapunov` — **The Hopf point algebra with a virtual impedance.** A field
  whose Jacobian at `x₀` is the droop-loop pattern on the Hopf surface (`a = M ω² − D ω_q k`,
  `b = −D(ω² + ω_q² k²)/(ω_q c)`, `M, ω_q, ω > 0`, `c ≠ 0`, `L = D + M ω_q k > 0`), whose second and
  third derivatives are the forms `bForm`, `cForm` with the angle curvatures `ρ`, `τ`, and that
  vanishes at `x₀` has the critical pair `(QVDroop.hopfQ, QVDroop.hopfP)` at the frequency `ω` and
  `ℓ₁ = hopfNum/QVDroop.hopfDen`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`.
-/

noncomputable section
namespace powerlib.GFM.QVDroopVirtual
open Complex Matrix Polynomial
open powerlib.Dynamics (State mk3 mk3_zero mk3_one mk3_two state3_ext)
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.Criteria (droopJacobian)

section Core

variable {M D ω w k c μ ρ τ : ℝ}

/-- **The Hopf point algebra with a virtual impedance.** A field whose Jacobian at `x₀` is the
droop-loop pattern on the Hopf surface (`a = M ω² − D ω_q k`, `b = −D(ω² + ω_q² k²)/(ω_q c)`,
`M, ω_q, ω > 0`, `c ≠ 0`, `L = D + M ω_q k > 0`), whose second and third derivatives are the forms
`bForm`, `cForm` with the angle curvatures `ρ`, `τ`, and that vanishes at `x₀` has the critical
pair `(QVDroop.hopfQ, QVDroop.hopfP)` at the frequency `ω` and
`ℓ₁ = hopfNum/QVDroop.hopfDen`. -/
@[tmio M, powerlib_domain] theorem hopf_isCriticalPair_firstLyapunov {F : State 3 → State 3}
    {x₀ : State 3} (hM : 0 < M) (hω : 0 < ω) (hw : 0 < w) (hc : c ≠ 0)
    (hL : 0 < QVDroop.hopfL M D ω k) (h0 : F x₀ = 0)
    (hJ : jacobianC F x₀ = Linear.complexify (QVDroop.hopfJ M D ω w k c))
    (hB : ∀ u v, bilinC F x₀ u v =
      bForm M ω (QVDroop.hopfA M D ω w k) (QVDroop.hopfB D ω w k c) c k μ ρ τ u v)
    (hT : ∀ u v z, trilinC F x₀ u v z = cForm M ω (QVDroop.hopfA M D ω w k) c μ ρ τ u v z) :
    IsCriticalPair F x₀ w (QVDroop.hopfQ ω w k c) (QVDroop.hopfP M D ω w k c) ∧
      firstLyapunov F x₀ w (QVDroop.hopfQ ω w k c) (QVDroop.hopfP M D ω w k c) =
        hopfNum M D ω w k c μ ρ τ / QVDroop.hopfDen M D ω w k c := by
  have hN := QVDroop.hopfN0_ne hw hL
  have hQ4 : 0 < QVDroop.hopfQ4 M D ω w k := by unfold QVDroop.hopfQ4; positivity
  have hpstar : star (QVDroop.hopfP M D ω w k c) =
      fun j => QVDroop.hopfY M D ω w k c j / QVDroop.hopfN0 M D ω w k := by
    funext j; simp [QVDroop.hopfP]
  have hpair : ∀ v, pairing (QVDroop.hopfP M D ω w k c) v =
      (QVDroop.hopfY M D ω w k c ⬝ᵥ v) / QVDroop.hopfN0 M D ω w k := by
    intro v
    rw [pairing_eq_dotProduct, hpstar]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨⟨⟨hw, ?_, ?_, ?_⟩, h0⟩, ?_⟩
  · rw [hJ]; exact QVDroop.hopf_right hM.ne' hω.ne' hc
  · rw [hJ]
    have h := transpose_mulVec_conj_div (z := starRingEnd ℂ (QVDroop.hopfN0 M D ω w k))
      (QVDroop.hopf_leftY (D := D) (w := w) (k := k) hM.ne' hω.ne' hc)
    have e : starRingEnd ℂ ((w : ℂ) * I) = -((w : ℂ) * I) := by simp
    rw [e] at h
    exact h
  · rw [hpstar]
    simp only [dotProduct, Fin.sum_univ_three]
    have h := QVDroop.hopf_dotYQ (M := M) (D := D) (w := w) (k := k) hω.ne' hc
    simp only [dotProduct, Fin.sum_univ_three] at h
    rw [show QVDroop.hopfY M D ω w k c 0 / QVDroop.hopfN0 M D ω w k * QVDroop.hopfQ ω w k c 0 +
        QVDroop.hopfY M D ω w k c 1 / QVDroop.hopfN0 M D ω w k * QVDroop.hopfQ ω w k c 1 +
        QVDroop.hopfY M D ω w k c 2 / QVDroop.hopfN0 M D ω w k * QVDroop.hopfQ ω w k c 2 =
        (QVDroop.hopfY M D ω w k c 0 * QVDroop.hopfQ ω w k c 0 +
          QVDroop.hopfY M D ω w k c 1 * QVDroop.hopfQ ω w k c 1 +
          QVDroop.hopfY M D ω w k c 2 * QVDroop.hopfQ ω w k c 2) /
          QVDroop.hopfN0 M D ω w k by ring, h, div_self hN]
  · have hA : IsUnit (jacobianC F x₀).det := by
      rw [hJ, QVDroop.hopf_det hM.ne' hω.ne' hc]
      refine isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ?_)
      have : 0 < w ^ 2 * QVDroop.hopfL M D ω k / M := by positivity
      linarith
    have h2 : IsUnit (shift2 (jacobianC F x₀) w).det := by
      rw [hJ, QVDroop.hopf_det2 hM.ne' hω.ne' hc]
      refine isUnit_iff_ne_zero.mpr fun h => ?_
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero,
        add_zero] at h'
      have : 0 < 3 * w ^ 2 * QVDroop.hopfL M D ω k / M := by positivity
      linarith
    have hr : jacobianC F x₀ *ᵥ hopfR M D ω w k c μ ρ τ =
        bilinC F x₀ (QVDroop.hopfQ ω w k c) (star (QVDroop.hopfQ ω w k c)) := by
      rw [hJ, hB]; exact Internal.hopf_r hM.ne' hω.ne' hc hw.ne' hL.ne'
    have hs : shift2 (jacobianC F x₀) w *ᵥ hopfS M D ω w k c μ ρ τ =
        bilinC F x₀ (QVDroop.hopfQ ω w k c) (QVDroop.hopfQ ω w k c) := by
      rw [hJ, hB]; exact Internal.hopf_s hM.ne' hω.ne' hc hw.ne' hQ4.ne'
    rw [firstLyapunov_eq_of_solve hA h2 hr hs, hpair, hpair, hpair, hT, hB, hB,
      Internal.hopf_Z1 hM.ne' hω.ne' hc, Internal.hopf_Z2 hM.ne' hω.ne' hc hw.ne' hL.ne',
      Internal.hopf_Z3 hM.ne' hω.ne' hc hw.ne' hQ4.ne', ← Internal.hopf_final (μ := μ) (ρ := ρ) (τ := τ) hc hw hL]
    congr 2
    ring


end Core

end QVDroopVirtual

end powerlib.GFM
