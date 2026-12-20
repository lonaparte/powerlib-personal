import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfModel

/-! # Q–V droop with a virtual impedance on the Hopf surface, part `Witness`

Part `Witness` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`. Sections:
witnesses: a supercritical and a subcritical Hopf point with a virtual impedance.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopVirtualHopf`; see its header for the
model boundary and the literature.

Results
* `hopfSuper` — A supercritical Hopf point at no load with a virtual impedance:
  `R_g = X_g = R_v = 1`, `X_v = 1/2`, `V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`, `ω_q = 1/10`,
  `D = 320/793`, `M = 23000/793`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/10`).
* `hopfSub` — A subcritical Hopf point at no load with a virtual impedance: `R_g = X_g = R_v = 1`,
  `X_v = 2`, `V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`, `ω_q = 1/10`, `D = 8/85`, `M = 412/17`, at
  `δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/10`).
* `hopfSuper_hopfNumAt` — The supercritical witness has `hopfNum < 0`.
* `hopfSub_hopfNumAt` — The subcritical witness has `hopfNum > 0`.
* `hopfSuper_mem_den_locallyAsymptoticallyStable` — **The supercritical witness is locally
  asymptotically stable**, not exponentially.
* `hopfSub_mem_den_unstable` — **The subcritical witness is unstable.**
* `not_exact_locallyAsymptoticallyStable` — **The local asymptotic translation of
  `QVDroopVirtual.family` is not exact**: the supercritical witness is locally asymptotically stable
  without a Hurwitz Jacobian (`G = 0`).
* `not_exact_lyapunovStable` — **The Lyapunov translation of `QVDroopVirtual.family` is not exact**
  (the supercritical witness).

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

/-! ## Witnesses: a supercritical and a subcritical Hopf point with a virtual impedance -/

/-- A supercritical Hopf point at no load with a virtual impedance: `R_g = X_g = R_v = 1`,
`X_v = 1/2`, `V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`, `ω_q = 1/10`, `D = 320/793`,
`M = 23000/793`, at `δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/10`). -/
def hopfSuper : Model := ⟨⟨23000 / 793, 320 / 793, 1 / 10, 1, 1, 0, 0, 1, 1, 1, 1, 1 / 2⟩, 0, 0⟩

/-- A subcritical Hopf point at no load with a virtual impedance: `R_g = X_g = R_v = 1`,
`X_v = 2`, `V = n_q = E₀ = 1`, `Q_ref = P_ref = 0`, `ω_q = 1/10`, `D = 8/85`, `M = 412/17`, at
`δ* = 0`, `Q_f* = 0` (`E* = 1`, `ω = 1/10`). -/
def hopfSub : Model := ⟨⟨412 / 17, 8 / 85, 1 / 10, 1, 1, 0, 0, 1, 1, 1, 1, 2⟩, 0, 0⟩

@[tmio M, powerlib_domain] private theorem hopfSuper_isHopf : hopfSuper.IsHopf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Dynamics.state3_ext <;>
      simp [hopfSuper, Model.point, field, Pt_eq, Qt_eq, emf, ztsq]
  all_goals norm_num [hopfSuper, routhTrace, routhFold, routhHopf, gain, coupling, Ptδ, PtE,
    Qtδ, QtE, emf, ztsq]

@[tmio M, powerlib_domain] private theorem hopfSub_isHopf : hopfSub.IsHopf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Dynamics.state3_ext <;>
      simp [hopfSub, Model.point, field, Pt_eq, Qt_eq, emf, ztsq]
  all_goals norm_num [hopfSub, routhTrace, routhFold, routhHopf, gain, coupling, Ptδ, PtE,
    Qtδ, QtE, emf, ztsq]

@[tmio M, powerlib_domain] private theorem hopfSuper_freq : hopfSuper.hopfFreq = 1 / 10 := by
  rw [Model.hopfFreq, show (hopfSuper.q.Ptδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) +
    hopfSuper.q.D * hopfSuper.q.ωq * hopfSuper.q.gain hopfSuper.δ
      (hopfSuper.q.emf hopfSuper.Qf)) / hopfSuper.q.M = (1 / 10) ^ 2 by
    norm_num [hopfSuper, gain, Ptδ, QtE, emf, ztsq]]
  exact Real.sqrt_sq (by norm_num)

@[tmio M, powerlib_domain] private theorem hopfSub_freq : hopfSub.hopfFreq = 1 / 10 := by
  rw [Model.hopfFreq, show (hopfSub.q.Ptδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) +
    hopfSub.q.D * hopfSub.q.ωq * hopfSub.q.gain hopfSub.δ
      (hopfSub.q.emf hopfSub.Qf)) / hopfSub.q.M = (1 / 10) ^ 2 by
    norm_num [hopfSub, gain, Ptδ, QtE, emf, ztsq]]
  exact Real.sqrt_sq (by norm_num)

/-- The supercritical witness has `hopfNum < 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem hopfSuper_hopfNumAt : hopfSuper.hopfNumAt < 0 := by
  rw [Model.hopfNumAt, hopfSuper_freq]
  have e1 : hopfSuper.q.gain hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = 31 / 25 := by
    norm_num [hopfSuper, gain, QtE, emf, ztsq]
  have e2 : hopfSuper.q.Qtδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = -8 / 25 := by
    norm_num [hopfSuper, Qtδ, emf, ztsq]
  have e3 : hopfSuper.q.nq / hopfSuper.q.emf hopfSuper.Qf = 1 := by norm_num [hopfSuper, emf]
  have e4 : hopfSuper.q.Ptδδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = 0 := by
    norm_num [hopfSuper, Ptδδ, emf, ztsq]
  have e5 : hopfSuper.q.Qtδδ hopfSuper.δ (hopfSuper.q.emf hopfSuper.Qf) = 2 / 25 := by
    norm_num [hopfSuper, Qtδδ, emf, ztsq]
  rw [e1, e2, e3, e4, e5]
  norm_num [hopfSuper, hopfNum, hopfNum1, hopfNum2, hopfNum3]

/-- The subcritical witness has `hopfNum > 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem hopfSub_hopfNumAt : 0 < hopfSub.hopfNumAt := by
  rw [Model.hopfNumAt, hopfSub_freq]
  have e1 : hopfSub.q.gain hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = 16 / 13 := by
    norm_num [hopfSub, gain, QtE, emf, ztsq]
  have e2 : hopfSub.q.Qtδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = -2 / 13 := by
    norm_num [hopfSub, Qtδ, emf, ztsq]
  have e3 : hopfSub.q.nq / hopfSub.q.emf hopfSub.Qf = 1 := by norm_num [hopfSub, emf]
  have e4 : hopfSub.q.Ptδδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = 0 := by
    norm_num [hopfSub, Ptδδ, emf, ztsq]
  have e5 : hopfSub.q.Qtδδ hopfSub.δ (hopfSub.q.emf hopfSub.Qf) = -1 / 13 := by
    norm_num [hopfSub, Qtδδ, emf, ztsq]
  rw [e1, e2, e3, e4, e5]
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

/-- **The local asymptotic translation of `QVDroopVirtual.family` is not exact**: the
supercritical witness is locally asymptotically stable without a Hurwitz Jacobian (`G = 0`). -/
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

/-- **The Lyapunov translation of `QVDroopVirtual.family` is not exact** (the supercritical
witness). -/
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


end QVDroopVirtual

end powerlib.GFM
