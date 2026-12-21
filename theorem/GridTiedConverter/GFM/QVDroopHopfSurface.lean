import theorem.GridTiedConverter.GFM.QVDroopHopfCritical

/-! # Q–V droop on the Hopf surface: the Hopf surface of the Q–V droop model

Part `Surface` of the proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`. Sections: the Hopf
surface of the Q–V droop model.

Source: proof split of `theorem.GridTiedConverter.GFM.QVDroopHopf`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Results
* `Model.hopfFreq` — The frequency `ω = √((P_δ + D ω_q K)/M)` at the selected point.
* `Model.hopfNumAt` — The numerator `hopfNum` at the data of the selected point.
* `Model.IsHopf` — A Hopf point of the Routh region: an equilibrium with `A > 0`, `C > 0`, `G = 0`.
* `Model.hopf_relations` — **The Hopf relations.** At a Hopf point with `M, D, ω_q > 0`:
  `ω = hopfFreq > 0`, `P_δ = M ω² − D ω_q K`, `Q_δ ≠ 0` and `n_q P_E = −D (ω² + ω_q² K²)/(ω_q Q_δ)`.
* `Model.hopf_data` — **The Hopf data of the model.** At a Hopf point with `M, D, ω_q > 0` and
  `E* ≠ 0`, the pair `(hopfQ, hopfP)` (at the data `ω = hopfFreq`, `k = K`, `c = Q_δ`) is critical,
  `ℓ₁ = hopfNum/hopfDen` and `det(sI − J) = (s² + ω²)(s + A/M)`.
* `Model.sign_firstLyapunov_hopf` — **The sign law of `ℓ₁`.** At a Hopf point with `M, D, ω_q > 0`,
  `E* ≠ 0`, the first Lyapunov coefficient of every critical pair has the sign of `hopfNum` at the
  data of the point (`hopfDen > 0`; `Dynamics.CenterManifold.sign_firstLyapunov_eq_of_charpoly`).
* `mem_den_unstable_of_hopfNum_pos` — **A subcritical Hopf point is unstable.** For `M, D, ω_q > 0`,
  `E* ≠ 0`, a Hopf point (`A > 0`, `C > 0`, `G = 0`) with `hopfNum > 0` is unstable
  (`Dynamics.CenterManifold.unstable_of_firstLyapunov_pos_of_charpoly`).
* `mem_den_locallyAsymptoticallyStable_of_hopfNum_neg` — **A supercritical Hopf point is locally
  asymptotically stable.** For `M, D, ω_q > 0`, `E* ≠ 0`, a Hopf point with `hopfNum < 0` is locally
  asymptotically stable
  (`Dynamics.CenterManifold.localAsymptoticStable_of_firstLyapunov_neg_of_charpoly`); it is not
  locally exponentially stable (`G = 0`, `mem_den_locallyExponentiallyStable_iff`).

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

/-! ## The Hopf surface of the Q–V droop model -/

/-- The frequency `ω = √((P_δ + D ω_q K)/M)` at the selected point. -/
def Model.hopfFreq (m : Model) : ℝ :=
  √((m.q.Pδ m.δ (m.q.emf m.Qf) + m.q.D * m.q.ωq * m.q.gain m.δ (m.q.emf m.Qf)) / m.q.M)

/-- The numerator `hopfNum` at the data of the selected point. -/
def Model.hopfNumAt (m : Model) : ℝ :=
  hopfNum m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
    (m.q.Qδ m.δ (m.q.emf m.Qf)) (m.q.nq / m.q.emf m.Qf)

/-- A Hopf point of the Routh region: an equilibrium with `A > 0`, `C > 0`, `G = 0`. -/
def Model.IsHopf (m : Model) : Prop :=
  m.q.field m.point = 0 ∧ 0 < m.q.routhTrace m.δ (m.q.emf m.Qf) ∧
    0 < m.q.routhFold m.δ (m.q.emf m.Qf) ∧ m.q.routhHopf m.δ (m.q.emf m.Qf) = 0

/-- **The Hopf relations.** At a Hopf point with `M, D, ω_q > 0`: `ω = hopfFreq > 0`,
`P_δ = M ω² − D ω_q K`, `Q_δ ≠ 0` and `n_q P_E = −D (ω² + ω_q² K²)/(ω_q Q_δ)`. Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem Model.hopf_relations (m : Model) (hM : 0 < m.q.M)
    (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (h : m.IsHopf) :
    0 < m.hopfFreq ∧
      m.q.Pδ m.δ (m.q.emf m.Qf) = hopfA m.q.M m.q.D m.q.ωq m.hopfFreq
        (m.q.gain m.δ (m.q.emf m.Qf)) ∧
      m.q.Qδ m.δ (m.q.emf m.Qf) ≠ 0 ∧
      m.q.nq * m.q.PE m.δ (m.q.emf m.Qf) = hopfB m.q.D m.q.ωq m.hopfFreq
        (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf)) := by
  obtain ⟨-, hA, hC, hG⟩ := h
  have hGe := m.q.routhHopf_eq m.δ (m.q.emf m.Qf)
  have ha1 : 0 < m.q.Pδ m.δ (m.q.emf m.Qf) + m.q.D * m.q.ωq * m.q.gain m.δ (m.q.emf m.Qf) := by
    rw [hG] at hGe
    have : 0 < m.q.routhTrace m.δ (m.q.emf m.Qf) *
        (m.q.Pδ m.δ (m.q.emf m.Qf) + m.q.D * m.q.ωq * m.q.gain m.δ (m.q.emf m.Qf)) := by
      nlinarith [mul_pos (mul_pos hM hω) hC]
    exact pos_of_mul_pos_right this hA.le
  have hw : 0 < m.hopfFreq := Real.sqrt_pos.mpr (div_pos ha1 hM)
  have hw2 : m.hopfFreq ^ 2 = (m.q.Pδ m.δ (m.q.emf m.Qf) +
      m.q.D * m.q.ωq * m.q.gain m.δ (m.q.emf m.Qf)) / m.q.M :=
    Real.sq_sqrt (div_pos ha1 hM).le
  generalize m.hopfFreq = w at hw hw2 ⊢
  have ha : m.q.Pδ m.δ (m.q.emf m.Qf) = hopfA m.q.M m.q.D m.q.ωq w
      (m.q.gain m.δ (m.q.emf m.Qf)) := by
    rw [hopfA, hw2]; field_simp; ring
  have hbc : m.q.ωq * ((m.q.nq * m.q.PE m.δ (m.q.emf m.Qf)) * m.q.Qδ m.δ (m.q.emf m.Qf)) =
      -(m.q.D * (w ^ 2 + m.q.ωq ^ 2 * m.q.gain m.δ (m.q.emf m.Qf) ^ 2)) := by
    have hG' := hG
    simp only [routhHopf, coupling] at hG'
    rw [ha, hopfA] at hG'
    have : m.q.M * (m.q.D * (w ^ 2 + m.q.ωq ^ 2 * m.q.gain m.δ (m.q.emf m.Qf) ^ 2) +
        m.q.ωq * ((m.q.nq * m.q.PE m.δ (m.q.emf m.Qf)) * m.q.Qδ m.δ (m.q.emf m.Qf))) = 0 := by
      linear_combination hG'
    linear_combination (mul_eq_zero.mp this).resolve_left hM.ne'
  have hc : m.q.Qδ m.δ (m.q.emf m.Qf) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hbc
    have : 0 < m.q.D * (w ^ 2 + m.q.ωq ^ 2 * m.q.gain m.δ (m.q.emf m.Qf) ^ 2) := by positivity
    linarith
  refine ⟨hw, ha, hc, ?_⟩
  rw [hopfB, eq_div_iff (mul_ne_zero hω.ne' hc)]
  linear_combination hbc

/-- **The Hopf data of the model.** At a Hopf point with `M, D, ω_q > 0` and `E* ≠ 0`, the pair
`(hopfQ, hopfP)` (at the data `ω = hopfFreq`, `k = K`, `c = Q_δ`) is critical,
`ℓ₁ = hopfNum/hopfDen` and `det(sI − J) = (s² + ω²)(s + A/M)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.hopf_data (m : Model) (hM : 0 < m.q.M)
    (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0) (h : m.IsHopf) :
    IsCriticalPair m.field 0 m.hopfFreq
        (hopfQ m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf)))
        (hopfP m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
          (m.q.Qδ m.δ (m.q.emf m.Qf))) ∧
      firstLyapunov m.field 0 m.hopfFreq
          (hopfQ m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf)))
          (hopfP m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
            (m.q.Qδ m.δ (m.q.emf m.Qf))) =
        m.hopfNumAt / hopfDen m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
          (m.q.Qδ m.δ (m.q.emf m.Qf)) ∧
      (jacobianC m.field 0).charpoly =
        (Polynomial.X ^ 2 + Polynomial.C ((m.hopfFreq : ℂ) ^ 2)) *
          (Polynomial.X +
            Polynomial.C (((m.q.routhTrace m.δ (m.q.emf m.Qf)) / m.q.M : ℝ) : ℂ)) := by
  obtain ⟨hw, ha, hc, hb⟩ := m.hopf_relations hM hD hω h
  obtain ⟨heq, hA, -, -⟩ := h
  have hL : 0 < hopfL m.q.M m.q.D m.q.ωq (m.q.gain m.δ (m.q.emf m.Qf)) := by
    have : hopfL m.q.M m.q.D m.q.ωq (m.q.gain m.δ (m.q.emf m.Qf)) =
        m.q.routhTrace m.δ (m.q.emf m.Qf) := by simp only [hopfL, routhTrace]; ring
    rw [this]; exact hA
  have hJ : jacobianC m.field 0 = Linear.complexify (hopfJ m.q.M m.q.D m.q.ωq m.hopfFreq
      (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf))) := by
    rw [m.jacobianC_field, Model.jacobian, jacobian_eq_droopJacobian, ha, hb]
  have hB : ∀ u v, bilinC m.field 0 u v = bForm m.q.M m.q.ωq (hopfA m.q.M m.q.D m.q.ωq
      m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))) (hopfB m.q.D m.q.ωq m.hopfFreq
      (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.Qδ m.δ (m.q.emf m.Qf))) (m.q.Qδ m.δ (m.q.emf m.Qf))
      (m.q.gain m.δ (m.q.emf m.Qf)) (m.q.nq / m.q.emf m.Qf) u v := by
    intro u v; rw [m.bilinC_field hE, ha, hb]
  have hT : ∀ u v z, trilinC m.field 0 u v z = cForm m.q.M m.q.ωq (hopfA m.q.M m.q.D m.q.ωq
      m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))) (m.q.Qδ m.δ (m.q.emf m.Qf))
      (m.q.nq / m.q.emf m.Qf) u v z := by
    intro u v z; rw [m.trilinC_field hE, ha]
  have h0 : m.field 0 = 0 := by simpa [Model.field] using heq
  obtain ⟨hcp, hl⟩ := hopf_isCriticalPair_firstLyapunov hM hω hw hc hL h0 hJ hB hT
  refine ⟨hcp, hl, ?_⟩
  refine Polynomial.funext fun s => ?_
  rw [hJ, ← Linear.det_characteristicMatrix_eq_eval,
    Criteria.det_characteristicMatrix_droopJacobian hM.ne']
  have e1 : ((hopfA m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf)) +
      m.q.D * m.q.ωq * m.q.gain m.δ (m.q.emf m.Qf)) / m.q.M : ℝ) = m.hopfFreq ^ 2 := by
    rw [hopfA]; field_simp; ring
  have e0 : (m.q.ωq * (m.q.gain m.δ (m.q.emf m.Qf) *
      hopfA m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf)) -
      hopfB m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
        (m.q.Qδ m.δ (m.q.emf m.Qf)) * m.q.Qδ m.δ (m.q.emf m.Qf)) / m.q.M : ℝ) =
      m.q.routhTrace m.δ (m.q.emf m.Qf) / m.q.M * m.hopfFreq ^ 2 := by
    rw [hopfA, hopfB, routhTrace, gain]
    field_simp
    ring
  rw [e1, e0]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, routhTrace]
  push_cast
  ring

/-- **The sign law of `ℓ₁`.** At a Hopf point with `M, D, ω_q > 0`, `E* ≠ 0`, the first Lyapunov
coefficient of every critical pair has the sign of `hopfNum` at the data of the point
(`hopfDen > 0`; `Dynamics.CenterManifold.sign_firstLyapunov_eq_of_charpoly`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sign_firstLyapunov_hopf (m : Model) (hM : 0 < m.q.M)
    (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0) (h : m.IsHopf) {q p : Fin 3 → ℂ}
    (hqp : IsCriticalPair m.field 0 m.hopfFreq q p) :
    SignType.sign (firstLyapunov m.field 0 m.hopfFreq q p) = SignType.sign m.hopfNumAt := by
  obtain ⟨hcp, hl, hchar⟩ := m.hopf_data hM hD hω hE h
  obtain ⟨hw, -, hc, -⟩ := m.hopf_relations hM hD hω h
  have hA := h.2.1
  rw [Dynamics.CenterManifold.sign_firstLyapunov_eq_of_charpoly hchar
    (re_neg_of_eval_X_add_C (div_pos hA hM)) hcp hqp, hl]
  have hL : 0 < hopfL m.q.M m.q.D m.q.ωq (m.q.gain m.δ (m.q.emf m.Qf)) := by
    have : hopfL m.q.M m.q.D m.q.ωq (m.q.gain m.δ (m.q.emf m.Qf)) =
        m.q.routhTrace m.δ (m.q.emf m.Qf) := by simp only [hopfL, routhTrace]; ring
    rw [this]; exact hA
  have hDen : 0 < hopfDen m.q.M m.q.D m.q.ωq m.hopfFreq (m.q.gain m.δ (m.q.emf m.Qf))
      (m.q.Qδ m.δ (m.q.emf m.Qf)) := by
    unfold hopfDen hopfQ1 hopfQ4
    have := pow_pos (abs_pos.mpr hc) 2
    rw [sq_abs] at this
    positivity
  rcases lt_trichotomy m.hopfNumAt 0 with h0 | h0 | h0
  · rw [sign_neg h0, sign_neg (div_neg_of_neg_of_pos h0 hDen)]
  · rw [h0, zero_div]
  · rw [sign_pos h0, sign_pos (div_pos h0 hDen)]

/-- **A subcritical Hopf point is unstable.** For `M, D, ω_q > 0`, `E* ≠ 0`, a Hopf point
(`A > 0`, `C > 0`, `G = 0`) with `hopfNum > 0` is unstable
(`Dynamics.CenterManifold.unstable_of_firstLyapunov_pos_of_charpoly`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_hopfNum_pos (m : Model)
    (hM : 0 < m.q.M) (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0)
    (h : m.IsHopf) (hN : 0 < m.hopfNumAt) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  obtain ⟨hcp, hl, hchar⟩ := m.hopf_data hM hD hω hE h
  have hs := m.sign_firstLyapunov_hopf hM hD hω hE h hcp
  rw [sign_pos hN, sign_eq_one_iff] at hs
  exact Dynamics.CenterManifold.unstable_of_firstLyapunov_pos_of_charpoly
    (m.contDiff_field (k := 1)) m.analyticAt_field hcp hchar
    (re_neg_of_eval_X_add_C (div_pos h.2.1 hM)) hs

/-- **A supercritical Hopf point is locally asymptotically stable.** For `M, D, ω_q > 0`,
`E* ≠ 0`, a Hopf point with `hopfNum < 0` is locally asymptotically stable
(`Dynamics.CenterManifold.localAsymptoticStable_of_firstLyapunov_neg_of_charpoly`); it is not
locally exponentially stable (`G = 0`, `mem_den_locallyExponentiallyStable_iff`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_of_hopfNum_neg
    (m : Model) (hM : 0 < m.q.M) (hD : 0 < m.q.D) (hω : 0 < m.q.ωq) (hE : m.q.emf m.Qf ≠ 0)
    (h : m.IsHopf) (hN : m.hopfNumAt < 0) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  obtain ⟨hcp, hl, hchar⟩ := m.hopf_data hM hD hω hE h
  have hs := m.sign_firstLyapunov_hopf hM hD hω hE h hcp
  rw [sign_neg hN, sign_eq_neg_one_iff] at hs
  exact Dynamics.CenterManifold.localAsymptoticStable_of_firstLyapunov_neg_of_charpoly
    (m.contDiff_field (k := 1)) m.analyticAt_field hcp hchar
    (re_neg_of_eval_X_add_C (div_pos h.2.1 hM)) hs


end powerlib.GFM.QVDroop
