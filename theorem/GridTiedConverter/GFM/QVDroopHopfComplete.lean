import theorem.GridTiedConverter.GFM.QVDroopHopfSurface

/-! # Q–V droop on the Hopf surface: the complete local asymptotic and Lyapunov denotations

Part `Complete` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`. Sections: the
complete local asymptotic and Lyapunov denotations.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `mem_den_locallyAsymptoticallyStable_iff_complete` — **Local asymptotic stability, complete off
  the degenerate set.** For `M, D, ω_q > 0` and `E* ≠ 0`, off the cusp set
  (`C = 0 → K ≠ 0 ∧ 𝔉 ≠ 0`), the double-zero set (`C = 0 → G ≠ 0`) and the Bautin set
  (`IsHopf → hopfNum ≠ 0`): the model is locally asymptotically stable iff the point is an
  equilibrium with `A, C, G > 0`, or a Hopf point with `hopfNum < 0`.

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

/-! ## The complete local asymptotic and Lyapunov denotations -/

/-- **Local asymptotic stability, complete off the degenerate set.** For `M, D, ω_q > 0` and
`E* ≠ 0`, off the cusp set (`C = 0 → K ≠ 0 ∧ 𝔉 ≠ 0`), the double-zero set (`C = 0 → G ≠ 0`) and
the Bautin set (`IsHopf → hopfNum ≠ 0`): the model is locally asymptotically stable iff the point
is an equilibrium with `A, C, G > 0`, or a Hopf point with `hopfNum < 0`. -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_iff_complete (m : Model)
    (hM : 0 < m.q.M) (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0)
    (hcusp : m.q.routhFold m.δ (m.q.emf m.Qf) = 0 → m.q.gain m.δ (m.q.emf m.Qf) ≠ 0 ∧
      foldQuad (m.q.Pδ m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf))
        (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.nq / m.q.emf m.Qf) ≠ 0)
    (hbt : m.q.routhFold m.δ (m.q.emf m.Qf) = 0 → m.q.routhHopf m.δ (m.q.emf m.Qf) ≠ 0)
    (hbautin : m.IsHopf → m.hopfNumAt ≠ 0) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      m ∈ {m : Model | (m.q.field m.point = 0 ∧ 0 < m.q.routhTrace m.δ (m.q.emf m.Qf) ∧
        0 < m.q.routhFold m.δ (m.q.emf m.Qf) ∧ 0 < m.q.routhHopf m.δ (m.q.emf m.Qf)) ∨
        (m.IsHopf ∧ m.hopfNumAt < 0)}) := by
  have hles := mem_den_locallyExponentiallyStable_iff m hM hω
  unfold powerlib.TMIO.Statement at hles ⊢
  constructor
  · intro hl
    have hly := Spectral.den_las_subset_lyapunovStable hl
    have heq : m.q.field m.point = 0 :=
      Dynamics.isEquilibrium_of_lyapunovStable m.q.contDiff_field
        ((Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.q.field)
          (pt := Model.point) family_isAutonomous).mp hly)
    have nu : m ∉ family.den (.flow .unstable) := fun hu =>
      Spectral.not_mem_den_lyapunovStable_of_unstable hu hly
    by_cases hG : m.q.routhHopf m.δ (m.q.emf m.Qf) = 0
    · right
      have hC : 0 < m.q.routhFold m.δ (m.q.emf m.Qf) := by
        rcases lt_trichotomy (m.q.routhFold m.δ (m.q.emf m.Qf)) 0 with hC | hC | hC
        · exact absurd (mem_den_unstable_of_violation m hM hω heq (Or.inr (Or.inl hC))) nu
        · exact absurd hG (hbt hC)
        · exact hC
      have hA : 0 < m.q.routhTrace m.δ (m.q.emf m.Qf) := by
        have hGe := m.q.routhHopf_eq m.δ (m.q.emf m.Qf)
        rw [hG] at hGe
        rcases lt_trichotomy (m.q.routhTrace m.δ (m.q.emf m.Qf)) 0 with hA | hA | hA
        · exact absurd (mem_den_unstable_of_violation m hM hω heq (Or.inl hA)) nu
        · rw [hA, zero_mul, zero_sub] at hGe
          nlinarith [mul_pos (mul_pos hM hω) hC]
        · exact hA
      have hH : m.IsHopf := ⟨heq, hA, hC, hG⟩
      refine ⟨hH, ?_⟩
      rcases (hbautin hH).lt_or_gt with hN | hN
      · exact hN
      · exact absurd (mem_den_unstable_of_hopfNum_pos m hM hD hω hE hH hN) nu
    · left
      have hfold : m.q.routhFold m.δ (m.q.emf m.Qf) = 0 → m.q.gain m.δ (m.q.emf m.Qf) ≠ 0 ∧
          m.q.emf m.Qf ≠ 0 ∧ foldQuad (m.q.Pδ m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf))
            (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.nq / m.q.emf m.Qf) ≠ 0 := fun h0 =>
        ⟨(hcusp h0).1, hE, (hcusp h0).2⟩
      have h := mem_den_locallyAsymptoticallyStable_iff_of_hopf_ne m hM hω hG hfold
      unfold powerlib.TMIO.Statement at h
      exact h.mp hl
  · rintro (h | ⟨hH, hN⟩)
    · exact Spectral.den_locallyExponentiallyStable_subset_las (hles.mpr h)
    · have h := mem_den_locallyAsymptoticallyStable_of_hopfNum_neg m hM hD hω hE hH hN
      unfold powerlib.TMIO.Statement at h
      exact h


end powerlib.GFM.QVDroop
