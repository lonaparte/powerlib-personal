import theorem.GridTiedConverter.GFM.QVDroopHopfComplete

/-! # Q–V droop on the Hopf surface: witnesses: a supercritical and a subcritical Hopf point

Part `Witnesses` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`. Sections:
witnesses: a supercritical and a subcritical Hopf point.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `hopfSuper` — A supercritical Hopf point at no load: `R = X = V = n_q = E₀ = 1`,
  `Q_ref = P_ref = 0`, `ω_q = 1/10`, `D = 10/13`, `M = 800/13`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`,
  `ω = 1/10`).
* `hopfSub` — A subcritical Hopf point at no load: `R = 2`, `X = V = n_q = E₀ = 1`,
  `Q_ref = P_ref = 0`, `ω_q = 1/10`, `D = 40/661`, `M = 548/661`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`,
  `ω = 1/2`).
* `hopfSuper_hopfNumAt` — The supercritical witness has `hopfNum < 0`.
* `hopfSub_hopfNumAt` — The subcritical witness has `hopfNum > 0`.
* `hopfSuper_mem_den_locallyAsymptoticallyStable` — **The supercritical witness is locally
  asymptotically stable**, not exponentially.
* `hopfSub_mem_den_unstable` — **The subcritical witness is unstable.**
* `not_exact_locallyAsymptoticallyStable` — **The local asymptotic translation of `QVDroop.family`
  is not exact**: the supercritical witness is locally asymptotically stable without a Hurwitz
  Jacobian (`G = 0`).
* `mem_den_lyapunovStable_iff_complete` — **Lyapunov stability, complete off the degenerate set**:
  under the hypotheses of `mem_den_locallyAsymptoticallyStable_iff_complete`, the same two
  alternatives.
* `not_exact_lyapunovStable` — **The Lyapunov translation of `QVDroop.family` is not exact** (the
  supercritical witness).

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

/-! ## Witnesses: a supercritical and a subcritical Hopf point -/

/-- A supercritical Hopf point at no load: `R = X = V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`,
`ω_q = 1/10`, `D = 10/13`, `M = 800/13`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/10`). -/
def hopfSuper : Model := ⟨⟨800 / 13, 10 / 13, 1 / 10, 1, 1, 0, 0, 1, 1, 1⟩, 0, 0⟩

/-- A subcritical Hopf point at no load: `R = 2`, `X = V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`,
`ω_q = 1/10`, `D = 40/661`, `M = 548/661`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/2`). -/
def hopfSub : Model := ⟨⟨548 / 661, 40 / 661, 1 / 10, 1, 1, 0, 0, 1, 2, 1⟩, 0, 0⟩

@[tmio M, powerlib_domain] private theorem hopfSuper_isHopf : hopfSuper.IsHopf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Dynamics.state3_ext <;>
      simp [hopfSuper, Model.point, field, P_eq, Q_eq, emf, zsq]
  all_goals norm_num [hopfSuper, routhTrace, routhFold, routhHopf, gain, coupling, Pδ, PE, Qδ,
    QE, emf, zsq]

@[tmio M, powerlib_domain] private theorem hopfSub_isHopf : hopfSub.IsHopf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Dynamics.state3_ext <;>
      simp [hopfSub, Model.point, field, P_eq, Q_eq, emf, zsq]
  all_goals norm_num [hopfSub, routhTrace, routhFold, routhHopf, gain, coupling, Pδ, PE, Qδ,
    QE, emf, zsq]

@[tmio M, powerlib_domain] private theorem hopfSuper_freq : hopfSuper.hopfFreq = 1 / 10 := by
  rw [Model.hopfFreq, show (hopfSuper.q.Pδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) +
    hopfSuper.q.D * hopfSuper.q.ωq * hopfSuper.q.gain hopfSuper.δ
      (hopfSuper.q.emf hopfSuper.Qf)) / hopfSuper.q.M = (1 / 10) ^ 2 by
    norm_num [hopfSuper, gain, Pδ, QE, emf, zsq]]
  exact Real.sqrt_sq (by norm_num)

@[tmio M, powerlib_domain] private theorem hopfSub_freq : hopfSub.hopfFreq = 1 / 2 := by
  rw [Model.hopfFreq, show (hopfSub.q.Pδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) +
    hopfSub.q.D * hopfSub.q.ωq * hopfSub.q.gain hopfSub.δ
      (hopfSub.q.emf hopfSub.Qf)) / hopfSub.q.M = (1 / 2) ^ 2 by
    norm_num [hopfSub, gain, Pδ, QE, emf, zsq]]
  exact Real.sqrt_sq (by norm_num)

/-- The supercritical witness has `hopfNum < 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem hopfSuper_hopfNumAt : hopfSuper.hopfNumAt < 0 := by
  rw [Model.hopfNumAt, hopfSuper_freq]
  have e1 : hopfSuper.q.gain hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = 3 / 2 := by
    norm_num [hopfSuper, gain, QE, emf, zsq]
  have e2 : hopfSuper.q.Qδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = -1 / 2 := by
    norm_num [hopfSuper, Qδ, emf, zsq]
  have e3 : hopfSuper.q.nq / hopfSuper.q.emf hopfSuper.Qf = 1 := by norm_num [hopfSuper, emf]
  rw [e1, e2, e3]
  norm_num [hopfSuper, hopfNum, hopfNum1, hopfNum2, hopfNum3]

/-- The subcritical witness has `hopfNum > 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem hopfSub_hopfNumAt : 0 < hopfSub.hopfNumAt := by
  rw [Model.hopfNumAt, hopfSub_freq]
  have e1 : hopfSub.q.gain hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = 6 / 5 := by
    norm_num [hopfSub, gain, QE, emf, zsq]
  have e2 : hopfSub.q.Qδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = -2 / 5 := by
    norm_num [hopfSub, Qδ, emf, zsq]
  have e3 : hopfSub.q.nq / hopfSub.q.emf hopfSub.Qf = 1 := by norm_num [hopfSub, emf]
  rw [e1, e2, e3]
  norm_num [hopfSub, hopfNum, hopfNum1, hopfNum2, hopfNum3]

/-- **The supercritical witness is locally asymptotically stable**, not exponentially. -/
@[tmio TM, powerlib_domain] theorem hopfSuper_mem_den_locallyAsymptoticallyStable :
    connection% (hopfSuper ∈ family.den (.flow .locallyAsymptoticallyStable)) :=
  mem_den_locallyAsymptoticallyStable_of_hopfNum_neg hopfSuper (by norm_num [hopfSuper])
    (by norm_num [hopfSuper]) (by norm_num [hopfSuper]) (by norm_num [hopfSuper, emf])
    hopfSuper_isHopf hopfSuper_hopfNumAt

/-- **The subcritical witness is unstable.** -/
@[tmio TM, powerlib_domain] theorem hopfSub_mem_den_unstable :
    connection% (hopfSub ∈ family.den (.flow .unstable)) :=
  mem_den_unstable_of_hopfNum_pos hopfSub (by norm_num [hopfSub]) (by norm_num [hopfSub])
    (by norm_num [hopfSub]) (by norm_num [hopfSub, emf]) hopfSub_isHopf hopfSub_hopfNumAt

/-- **The local asymptotic translation of `QVDroop.family` is not exact**: the supercritical
witness is locally asymptotically stable without a Hurwitz Jacobian (`G = 0`). -/
@[tmio TM, powerlib_domain] theorem not_exact_locallyAsymptoticallyStable :
    connection% (¬ family.Exact (.flow .locallyAsymptoticallyStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.not_exact_of_witness hopfSuper_mem_den_locallyAsymptoticallyStable
    (q := .stable) rfl ?_
  rintro ⟨-, hH⟩
  have h := (hopfSuper.q.isHurwitz_jacobian_iff (by norm_num [hopfSuper])
    (by norm_num [hopfSuper]) _ _).mp hH
  have hG := hopfSuper_isHopf.2.2.2
  exact lt_irrefl 0 (hG ▸ h.2.2)

/-- **Lyapunov stability, complete off the degenerate set**: under the hypotheses of
`mem_den_locallyAsymptoticallyStable_iff_complete`, the same two alternatives. -/
@[tmio TM, powerlib_domain] theorem mem_den_lyapunovStable_iff_complete (m : Model)
    (hM : 0 < m.q.M) (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0)
    (hcusp : m.q.routhFold m.δ (m.q.emf m.Qf) = 0 → m.q.gain m.δ (m.q.emf m.Qf) ≠ 0 ∧
      foldQuad (m.q.Pδ m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf))
        (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.nq / m.q.emf m.Qf) ≠ 0)
    (hbt : m.q.routhFold m.δ (m.q.emf m.Qf) = 0 → m.q.routhHopf m.δ (m.q.emf m.Qf) ≠ 0)
    (hbautin : m.IsHopf → m.hopfNumAt ≠ 0) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      m ∈ {m : Model | (m.q.field m.point = 0 ∧ 0 < m.q.routhTrace m.δ (m.q.emf m.Qf) ∧
        0 < m.q.routhFold m.δ (m.q.emf m.Qf) ∧ 0 < m.q.routhHopf m.δ (m.q.emf m.Qf)) ∨
        (m.IsHopf ∧ m.hopfNumAt < 0)}) := by
  have hlas := mem_den_locallyAsymptoticallyStable_iff_complete m hM hD hω hE hcusp hbt hbautin
  unfold powerlib.TMIO.Statement at hlas ⊢
  constructor
  · intro hly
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
      have h := mem_den_lyapunovStable_iff_of_hopf_ne m hM hω hG hfold
      unfold powerlib.TMIO.Statement at h
      exact h.mp hly
  · intro h
    exact Spectral.den_las_subset_lyapunovStable (hlas.mpr h)

/-- **The Lyapunov translation of `QVDroop.family` is not exact** (the supercritical witness). -/
@[tmio TM, powerlib_domain] theorem not_exact_lyapunovStable :
    connection% (¬ family.Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.not_exact_of_witness
    (Spectral.den_las_subset_lyapunovStable hopfSuper_mem_den_locallyAsymptoticallyStable)
    (q := .stable) rfl ?_
  rintro ⟨-, hH⟩
  have h := (hopfSuper.q.isHurwitz_jacobian_iff (by norm_num [hopfSuper])
    (by norm_num [hopfSuper]) _ _).mp hH
  have hG := hopfSuper_isHopf.2.2.2
  exact lt_irrefl 0 (hG ▸ h.2.2)

end powerlib.GFM.QVDroop
