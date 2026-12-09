import theorem.GridTiedConverter.GFM.LinePSCZeroHopf

/-! # Power synchronization on a dynamic R–L line: membership with the fold decided

Domain module.

Model boundary.
* The three-state power-synchronization law `Line.PSC` of
  `theorem/GridTiedConverter/GFM/Line/Model.lean`, unchanged: state `(δ, i_d, i_q) : State 3`,
  grid dq frame at `ω₀`, export-positive power, constant `E`, `δ̇ = K_p (P_ref − P_e)`,
  `L i̇ = E e^{jδ} − V − (R + jX) i`; no damping loop, voltage loop, inner loops, PLL, delay or
  PWM. Read about a selected angle (`Line.PSC.Model`), translated so that the operating point is
  the origin; every physical model, every angle, balanced or not.
* The undecided set (`Line.PSC.Model.Undecided`): the balanced triple-zero points (`K = 0`,
  `a₁ = a₂ = 0`: the Bogdanov–Takens gain `K_p D_line = 1` with `X² = 3R²`, codimension three)
  and the Bautin-type points of the Hopf boundary (`𝔅_P = 0`). Every other fold point is decided:
  the saddle-node, the Bogdanov–Takens cusp and the zero–Hopf points are unstable.
* Level: local asymptotic and Lyapunov stability, instability (LeanForControl's
  `LocalAsymptoticStable`, `LyapunovStable`, `Unstable`) through `Line.PSC.family`.

Source: the closure of the cubic Routh region; the Hopf laws
`Line.PSC.mem_den_locallyAsymptoticallyStable_of_bautinForm_pos`,
`Line.PSC.mem_den_unstable_of_bautinForm_neg`, the degenerate set `Line.PSC.Model.Degenerate` and
the fold law `Line.PSC.mem_den_unstable_of_fold_of_coeff2_ne`
(`theorem/GridTiedConverter/GFM/HopfLinePSC.lean`, the saddle-node and the Bogdanov–Takens cusp);
the pattern of the rate-coupled GFL PLL (`GFL.RatePLL.mem_den_locallyAsymptoticallyStable_iff`);
the zero–Hopf law
`Line.PSC.mem_den_unstable_of_zeroHopf` (`theorem/GridTiedConverter/GFM/LinePSCZeroHopf.lean`);
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.2, §8.4, §8.5. One Bautin-type
point is decided by its second Lyapunov coefficient in
`theorem/GridTiedConverter/GFM/HopfBautinPSC.lean` (`Line.PSC.unitLine_bautin_mem_den_unstable`).

Results.
* `Line.PSC.Model.Undecided`: the triple-zero points and the Bautin-type points.
* Off the degenerate set `Line.PSC.Model.Degenerate` (private steps): a physical model is locally
  asymptotically stable, equivalently Lyapunov stable, iff it is balanced and either meets the
  strict cubic Routh conditions or lies on the Hopf boundary with `𝔅_P > 0`; every other
  non-degenerate physical model is unstable or not an equilibrium (a strict Routh violation, the
  fold off its degenerate set, the Hopf boundary with `𝔅_P < 0`).

Family and connection conclusions.
No new family: connection conclusions on `Line.PSC.family`.
* **`Line.PSC.mem_den_unstable_of_fold_of_ne_tripleZero`** (the fold decided): a balanced
  physical model at `K = 0` other than a triple zero (`a₁ = a₂ = 0`) is unstable.
* **`Line.PSC.mem_den_locallyAsymptoticallyStable_iff_of_not_undecided`**,
  **`Line.PSC.mem_den_lyapunovStable_iff_of_not_undecided`**: off `Line.PSC.Model.Undecided` a
  physical model is locally asymptotically stable, equivalently Lyapunov stable, iff it is
  balanced and either meets the strict cubic Routh conditions or lies on the Hopf boundary with
  `𝔅_P > 0`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC

/-- The balanced points of power synchronization on the line still undecided once the zero–Hopf
points are decided: the triple zero (`K = 0`, `a₁ = a₂ = 0`) and the Bautin-type points of the
Hopf boundary (`a₂ a₁ = a₀`, `a₁, a₀ > 0`, `𝔅_P = 0`). -/
def Model.Undecided (m : Model) : Prop :=
  Meets m .balanced ∧ ((m.K = 0 ∧ m.g.coeff1 m.Q = 0 ∧ m.g.coeff2 m.Q = 0) ∨
    (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
      0 < m.g.coeff0 m.Q ∧ bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift = 0))

/-- **The fold decided off the triple zero**: a balanced physical model at a fold `K = 0` with
`(a₁, a₂) ≠ (0, 0)` is unstable: `a₂ ≠ 0` (`Line.PSC.mem_den_unstable_of_fold_of_coeff2_ne`),
or `a₂ = 0` with a strict Routh violation (`a₁ < 0`, `Line.PSC.mem_den_unstable`) or the zero–Hopf
law (`a₁ > 0`, `Line.PSC.mem_den_unstable_of_zeroHopf`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_fold_of_ne_tripleZero (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K = 0)
    (h : ¬ (m.g.coeff1 m.Q = 0 ∧ m.g.coeff2 m.Q = 0)) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  by_cases h2 : m.g.coeff2 m.Q = 0
  · rcases lt_trichotomy (m.g.coeff1 m.Q) 0 with h1 | h1 | h1
    · exact mem_den_unstable m hp hb (Or.inr (Or.inl h1))
    · exact absurd ⟨h1, h2⟩ h
    · exact mem_den_unstable_of_zeroHopf m hp hb hK h2 h1
  · exact mem_den_unstable_of_fold_of_coeff2_ne m hp hb hK h2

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
  unfold Model.RouthViolation Criteria.CubicRouthViolation at hv
  unfold Model.Routh Criteria.CubicRouth at hr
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
      · exact (mul_eq_zero.mp h').resolve_left (Internal.fold_ρ_pos hp).ne'
    exact mem_den_unstable_of_fold_of_coeff2_ne m hp hb hK fun h => hd ⟨hb, Or.inl ⟨hK, v1, h⟩⟩

/-- Local asymptotic membership off the degenerate set (`Line.PSC.Model.Degenerate`), the step of
`Line.PSC.mem_den_locallyAsymptoticallyStable_iff_of_not_undecided` off it. -/
@[tmio TM, powerlib_domain] private theorem las_iff_of_not_degenerate (m : Model)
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

/-- Lyapunov membership off the degenerate set (`Line.PSC.Model.Degenerate`), the step of
`Line.PSC.mem_den_lyapunovStable_iff_of_not_undecided` off it. -/
@[tmio TM, powerlib_domain] private theorem lyapunovStable_iff_of_not_degenerate (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  have hlas := las_iff_of_not_degenerate m hp hd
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

/-- At a zero–Hopf point off the triple zero the model is unstable and the right-hand side of the
membership fails (`a₀ = 0`). -/
@[tmio TM, powerlib_domain] private theorem zeroHopf_cases (m : Model) (hp : Meets m .physical)
    (hd : ¬ m.Undecided) (hdeg : m.Degenerate) :
    m ∈ family.den (.flow .unstable) ∧ ¬ (Meets m .balanced ∧ (m.Routh ∨
      (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  obtain ⟨hb, ⟨hK, -, -⟩ | hB⟩ := hdeg
  · have hu := mem_den_unstable_of_fold_of_ne_tripleZero m hp hb hK
      fun h => hd ⟨hb, Or.inl ⟨hK, h.1, h.2⟩⟩
    unfold TMIO.Statement at hu
    have h0 : m.g.coeff0 m.Q = 0 := by
      rw [m.coeff0_eq hp.1.L.ne' hp.1.absSq_pos, hK]; simp
    refine ⟨hu, ?_⟩
    rintro ⟨-, hr | ⟨-, -, h0', -⟩⟩
    · exact (lt_irrefl (0 : ℝ)) (h0 ▸ hr.2.1)
    · exact (lt_irrefl (0 : ℝ)) (h0 ▸ h0')
  · exact absurd ⟨hb, Or.inr hB⟩ hd

/-- **Complete Lyapunov membership off the undecided points**: a physical model off
`Line.PSC.Model.Undecided` (the triple zero and the Bautin-type points) is Lyapunov stable iff it
is balanced and either meets the strict cubic Routh conditions or lies on the Hopf boundary with
`𝔅_P > 0` (off the degenerate set `Line.PSC.Model.Degenerate`, the zero–Hopf points
unstable). -/
@[tmio TM, powerlib_domain] theorem mem_den_lyapunovStable_iff_of_not_undecided (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Undecided) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  by_cases hdeg : m.Degenerate
  · obtain ⟨hu, hn⟩ := zeroHopf_cases m hp hd hdeg
    have hl := Spectral.not_mem_den_lyapunovStable_of_unstable hu
    unfold TMIO.Statement at hl ⊢
    exact ⟨fun h => absurd h hl, fun h => absurd h hn⟩
  · exact lyapunovStable_iff_of_not_degenerate m hp hdeg

/-- **Complete local asymptotic membership off the undecided points**: a physical model off
`Line.PSC.Model.Undecided` is locally asymptotically stable iff it is balanced and either meets
the strict cubic Routh conditions or lies on the Hopf boundary with `𝔅_P > 0`
(off the degenerate set `Line.PSC.Model.Degenerate`, the zero–Hopf points
unstable). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_iff_of_not_undecided
    (m : Model) (hp : Meets m .physical) (hd : ¬ m.Undecided) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q ∧
        0 < m.g.coeff1 m.Q ∧ 0 < m.g.coeff0 m.Q ∧
        0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift))) := by
  by_cases hdeg : m.Degenerate
  · obtain ⟨hu, hn⟩ := zeroHopf_cases m hp hd hdeg
    have hl := Spectral.not_mem_den_lyapunovStable_of_unstable hu
    have hs := Spectral.den_las_subset_lyapunovStable (F := family)
    unfold TMIO.Statement at hl hs ⊢
    exact ⟨fun h => absurd (hs h) hl, fun h => absurd h hn⟩
  · exact las_iff_of_not_degenerate m hp hdeg

end PSC
end powerlib.GFM.Line
