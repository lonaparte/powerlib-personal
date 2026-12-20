import theorem.GridTiedConverter.GFM.HopfLinePSCFold

/-! # Hopf and fold points of power synchronization on a dynamic line, part `Membership`

Part `Membership` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`. Sections:
complete Lyapunov and local asymptotic membership off the degenerate set.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `Model.Degenerate` — The degenerate balanced points of power synchronization on the line still
  undecided: the fold points `K = 0` (`a₀ = 0`, a zero eigenvalue) with `a₁ ≥ 0` and a pair of
  imaginary eigenvalues or a triple zero (`a₂ = 0`, i.e. `K_p Q = 2σ`: zero–Hopf), and the
  Bautin-type points of the Hopf boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`, `𝔅_P = 0`).
* `mem_den_locallyAsymptoticallyStable_iff` — **Complete local asymptotic membership** (the
  counterpart of the rate-coupled GFL PLL's `GFL.RatePLL.mem_den_locallyAsymptoticallyStable_iff`):
  a physical model off the degenerate set (`Line.PSC.Model.Degenerate`) is locally asymptotically
  stable iff it is balanced and either meets the strict cubic Routh conditions or lies on the Hopf
  boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`) with `𝔅_P > 0`.
* `mem_den_lyapunovStable_iff` — **Complete Lyapunov membership**: off the degenerate set
  (`Line.PSC.Model.Degenerate`) a physical model is Lyapunov stable iff it is locally asymptotically
  stable, i.e. iff it is balanced and either meets the strict cubic Routh conditions or lies on the
  Hopf boundary with `𝔅_P > 0` (`Line.PSC.mem_den_locallyAsymptoticallyStable_iff`); every other
  non-degenerate physical model is unstable or not an equilibrium.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
open Internal


/-! ## Complete Lyapunov and local asymptotic membership off the degenerate set -/

/-- The degenerate balanced points of power synchronization on the line still undecided: the
fold points `K = 0` (`a₀ = 0`, a zero eigenvalue) with `a₁ ≥ 0` and a pair of imaginary
eigenvalues or a triple zero (`a₂ = 0`, i.e. `K_p Q = 2σ`: zero–Hopf), and the Bautin-type points
of the Hopf boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`, `𝔅_P = 0`). The other fold points, the
Bogdanov–Takens gain `K_p D_line = 1` included, are decided
(`Line.PSC.mem_den_unstable_of_fold_of_coeff2_ne`). -/
def Model.Degenerate (m : Model) : Prop :=
  Meets m .balanced ∧ ((m.K = 0 ∧ 0 ≤ m.g.coeff1 m.Q ∧ m.g.coeff2 m.Q = 0) ∨
    (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
      0 < m.g.coeff0 m.Q ∧ bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift = 0))

/-- Off the degenerate set, a balanced physical model that is neither Routh-stable nor a
supercritical Hopf point is unstable (strict Routh violation, the fold law, the subcritical law). -/
@[tmio TM, powerlib_domain] private theorem mem_den_unstable_of_nondegenerate (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) (hb : Meets m .balanced)
    (hn : ¬ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  by_cases hv : m.RouthViolation
  · exact mem_den_unstable m hp hb hv
  obtain ⟨hr, hh⟩ := not_or.mp hn
  unfold Model.RouthViolation at hv
  unfold Model.Routh at hr
  push Not at hv hr hh
  obtain ⟨v2, v1, v0, v3⟩ := hv
  rcases v0.lt_or_eq with h0 | h0
  · have h2 : 0 < m.g.coeff2 m.Q := by
      rcases v2.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at v3
        linarith
    have hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q := le_antisymm (hr h2 h0) v3
    have h1 : 0 < m.g.coeff1 m.Q := by
      by_contra h1
      push Not at h1
      nlinarith
    rcases (hh hH h1 h0).lt_or_eq with hB | hB
    · exact mem_den_unstable_of_bautinForm_neg m hp hb hH h1 h0 hB
    · exact absurd ⟨hb, Or.inr ⟨hH, h1, h0, hB⟩⟩ hd
  · have hK : m.K = 0 := by
      rw [m.coeff0_eq hp.1.L.ne' hp.1.absSq_pos] at h0
      rcases mul_eq_zero.mp h0.symm with h' | h'
      · exact absurd h' hp.2.ne'
      · exact (mul_eq_zero.mp h').resolve_left (fold_ρ_pos hp).ne'
    exact mem_den_unstable_of_fold_of_coeff2_ne m hp hb hK fun h => hd ⟨hb, Or.inl ⟨hK, v1, h⟩⟩

/-- **Complete local asymptotic membership** (the counterpart of the rate-coupled GFL PLL's
`GFL.RatePLL.mem_den_locallyAsymptoticallyStable_iff`): a physical model off the degenerate set
(`Line.PSC.Model.Degenerate`) is locally asymptotically stable iff it is balanced and either meets
the strict cubic Routh conditions or lies on the Hopf boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`) with
`𝔅_P > 0`. Every other physical non-degenerate model is unstable or not an equilibrium: a strict
Routh violation (linear instability), the fold off its degenerate set
(`Line.PSC.mem_den_unstable_of_fold_of_ne`), the Hopf boundary with `𝔅_P < 0` (subcritical). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_iff (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  unfold TMIO.Statement
  have hs := chain_le_semantics
  unfold powerlib.TMIO.Statement at hs
  constructor
  · intro hl
    have hb : Meets m .balanced := by
      by_contra hb
      have hne : m.field 0 ≠ 0 := by
        intro h0
        apply hb
        have h' : m.g.field m.point = 0 := by simpa [Model.field] using h0
        exact (m.field_point_eq_zero_iff hp.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mp h'
      rw [(connection_proof% family_isAutonomous.mem_den_flow)] at hl
      change LocalAsymptoticStable m.field 0 at hl
      exact Dynamics.unstable_of_ne_zero m.contDiff_field hne hl.1
    refine ⟨hb, by_contra fun hn => ?_⟩
    have hu := mem_den_unstable_of_nondegenerate m hp hd hb hn
    unfold powerlib.TMIO.Statement at hu
    exact Spectral.not_mem_den_lyapunovStable_of_unstable hu
      (Spectral.den_las_subset_lyapunovStable hl)
  · rintro ⟨hb, hr | ⟨hH, h1, h0, hB⟩⟩
    · refine (Family.chain_le_semantics_iff.mp hs _) ((TMIO.mem_realize _ _ _).mpr ?_)
      intro q hq
      simp only [family, translate, Spectral.localTable, Spectral.table, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact hb
      · exact hp
      · exact hr
    · exact mem_den_locallyAsymptoticallyStable_of_bautinForm_pos m hp hb hH h1 h0 hB

/-- **Complete Lyapunov membership**: off the degenerate set (`Line.PSC.Model.Degenerate`) a
physical model is Lyapunov stable iff it is locally asymptotically stable, i.e. iff it is balanced
and either meets the strict cubic Routh conditions or lies on the Hopf boundary with `𝔅_P > 0`
(`Line.PSC.mem_den_locallyAsymptoticallyStable_iff`); every other non-degenerate physical model is
unstable or not an equilibrium. -/
@[tmio TM, powerlib_domain] theorem mem_den_lyapunovStable_iff (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  have hlas := mem_den_locallyAsymptoticallyStable_iff m hp hd
  unfold powerlib.TMIO.Statement at hlas ⊢
  constructor
  · intro hl
    have heq : m.g.field m.point = 0 :=
      Dynamics.isEquilibrium_of_lyapunovStable m.g.contDiff_field
        ((Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.g.field)
          (pt := Model.point) family_isAutonomous).mp hl)
    have hb : Meets m .balanced :=
      (m.field_point_eq_zero_iff hp.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mp heq
    refine ⟨hb, by_contra fun hn => ?_⟩
    have hu := mem_den_unstable_of_nondegenerate m hp hd hb hn
    unfold powerlib.TMIO.Statement at hu
    exact Spectral.not_mem_den_lyapunovStable_of_unstable hu hl
  · intro h
    exact Spectral.den_las_subset_lyapunovStable (hlas.mpr h)

end PSC
end powerlib.GFM.Line
