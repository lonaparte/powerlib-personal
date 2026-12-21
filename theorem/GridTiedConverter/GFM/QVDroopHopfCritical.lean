import theorem.GridTiedConverter.GFM.QVDroopHopfInternalFinal

/-! # Q–V droop on the Hopf surface, part `Critical`

Part `Critical` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopf_isCriticalPair_firstLyapunov` — **The Hopf point algebra.** A field whose Jacobian, second
  and third derivatives at `x₀` are the droop-loop data on the Hopf surface (`a = M ω² − D ω_q k`,
  `b = −D(ω² + ω_q² k²)/(ω_q c)`, `M, ω_q, ω > 0`, `c ≠ 0`, `L = D + M ω_q k > 0`) and that vanishes
  at `x₀` has the critical pair `(hopfQ, hopfP)` at the frequency `ω` and `ℓ₁ = hopfNum/hopfDen`.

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
open Internal

section Core
variable {M D ω w k c μ : ℝ}

/-- **The Hopf point algebra.** A field whose Jacobian, second and third derivatives at `x₀` are
the droop-loop data on the Hopf surface (`a = M ω² − D ω_q k`, `b = −D(ω² + ω_q² k²)/(ω_q c)`,
`M, ω_q, ω > 0`, `c ≠ 0`, `L = D + M ω_q k > 0`) and that vanishes at `x₀` has the critical pair
`(hopfQ, hopfP)` at the frequency `ω` and `ℓ₁ = hopfNum/hopfDen`. -/
@[tmio M, powerlib_domain] theorem hopf_isCriticalPair_firstLyapunov {F : State 3 → State 3}
    {x₀ : State 3} (hM : 0 < M) (hω : 0 < ω) (hw : 0 < w) (hc : c ≠ 0)
    (hL : 0 < hopfL M D ω k) (h0 : F x₀ = 0)
    (hJ : jacobianC F x₀ = Linear.complexify (hopfJ M D ω w k c))
    (hB : ∀ u v, bilinC F x₀ u v =
      bForm M ω (hopfA M D ω w k) (hopfB D ω w k c) c k μ u v)
    (hT : ∀ u v z, trilinC F x₀ u v z = cForm M ω (hopfA M D ω w k) c μ u v z) :
    IsCriticalPair F x₀ w (hopfQ ω w k c) (hopfP M D ω w k c) ∧
      firstLyapunov F x₀ w (hopfQ ω w k c) (hopfP M D ω w k c) =
        hopfNum M D ω w k c μ / hopfDen M D ω w k c := by
  have hN := hopfN0_ne hw hL
  have hQ4 : 0 < hopfQ4 M D ω w k := by unfold hopfQ4; positivity
  have hpstar : star (hopfP M D ω w k c) = fun j => hopfY M D ω w k c j / hopfN0 M D ω w k := by
    funext j; simp [hopfP]
  have hpair : ∀ v, pairing (hopfP M D ω w k c) v =
      (hopfY M D ω w k c ⬝ᵥ v) / hopfN0 M D ω w k := by
    intro v
    rw [pairing_eq_dotProduct, hpstar]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨⟨⟨hw, ?_, ?_, ?_⟩, h0⟩, ?_⟩
  · rw [hJ]; exact hopf_right hM.ne' hω.ne' hc
  · rw [hJ]
    have h := transpose_mulVec_conj_div (z := starRingEnd ℂ (hopfN0 M D ω w k))
      (hopf_leftY (D := D) (w := w) (k := k) hM.ne' hω.ne' hc)
    have e : starRingEnd ℂ ((w : ℂ) * I) = -((w : ℂ) * I) := by simp
    rw [e] at h
    exact h
  · rw [hpstar]
    simp only [dotProduct, Fin.sum_univ_three]
    have h := hopf_dotYQ (M := M) (D := D) (w := w) (k := k) hω.ne' hc
    simp only [dotProduct, Fin.sum_univ_three] at h
    rw [show hopfY M D ω w k c 0 / hopfN0 M D ω w k * hopfQ ω w k c 0 +
        hopfY M D ω w k c 1 / hopfN0 M D ω w k * hopfQ ω w k c 1 +
        hopfY M D ω w k c 2 / hopfN0 M D ω w k * hopfQ ω w k c 2 =
        (hopfY M D ω w k c 0 * hopfQ ω w k c 0 + hopfY M D ω w k c 1 * hopfQ ω w k c 1 +
          hopfY M D ω w k c 2 * hopfQ ω w k c 2) / hopfN0 M D ω w k by ring, h,
      div_self hN]
  · have hA : IsUnit (jacobianC F x₀).det := by
      rw [hJ, hopf_det hM.ne' hω.ne' hc]
      refine isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ?_)
      have : 0 < w ^ 2 * hopfL M D ω k / M := by positivity
      linarith
    have h2 : IsUnit (shift2 (jacobianC F x₀) w).det := by
      rw [hJ, hopf_det2 hM.ne' hω.ne' hc]
      refine isUnit_iff_ne_zero.mpr fun h => ?_
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero,
        add_zero] at h'
      have : 0 < 3 * w ^ 2 * hopfL M D ω k / M := by positivity
      linarith
    have hr : jacobianC F x₀ *ᵥ hopfR M D ω w k c μ =
        bilinC F x₀ (hopfQ ω w k c) (star (hopfQ ω w k c)) := by
      rw [hJ, hB]; exact hopf_r hM.ne' hω.ne' hc hw.ne' hL.ne'
    have hs : shift2 (jacobianC F x₀) w *ᵥ hopfS M D ω w k c μ =
        bilinC F x₀ (hopfQ ω w k c) (hopfQ ω w k c) := by
      rw [hJ, hB]; exact hopf_s hM.ne' hω.ne' hc hw.ne' hQ4.ne'
    rw [firstLyapunov_eq_of_solve hA h2 hr hs, hpair, hpair, hpair, hT, hB, hB,
      hopf_Z1 hM.ne' hω.ne' hc, hopf_Z2 hM.ne' hω.ne' hc hw.ne' hL.ne',
      hopf_Z3 hM.ne' hω.ne' hc hw.ne' hQ4.ne', ← hopf_final (μ := μ) hc hw hL]
    congr 2
    ring


end Core
end powerlib.GFM.QVDroop
