import theorem.GridTiedConverter.GFM.LineVSMZeroHopf

/-! # The VSM on a dynamic R–L line: membership with the fold decided

Domain module.

Model boundary.
* The four-state VSM `Line.VSM` of `theorem/GridTiedConverter/GFM/Line/Model.lean`, unchanged:
  state `(δ, ω, i_d, i_q) : State 4`, grid dq frame at `ω₀`, export-positive power, constant `E`,
  `M ω̇ = P_ref − P_e − D ω`, `L i̇ = E e^{jδ} − V − (R + jX) i`; no power filter, voltage loop,
  inner loops, PLL, delay or PWM. Read about a selected angle (`Line.VSM.Model`), translated so
  that the operating point is the origin; every physical model (`Network.Physical`, `M, D > 0`),
  every angle, balanced or not.
* The undecided set (`Line.VSM.Model.Undecided`): the balanced triple-zero points (`K = 0`,
  `a₁ = a₂ = 0`: the Bogdanov–Takens damping `D = D_line` with zero effective inertia `n = 0`,
  codimension three) and the Bautin-type points of the Hopf boundary (`𝔅_δ = 0`). Every other
  fold point is decided: the saddle-node, the Bogdanov–Takens cusp and the zero–Hopf points are
  unstable.
* Level: local asymptotic and Lyapunov stability, instability (LeanForControl's
  `LocalAsymptoticStable`, `LyapunovStable`, `Unstable`) through `Line.VSM.family`.

Source: the closure of the quartic Routh region (the boundary of the stable coefficients of a
monic quartic with `a₃ > 0` is `a₀ = 0` or the Hopf boundary `a₃ a₂ a₁ = a₁² + a₃² a₀`,
`a₁, a₀ > 0`); the Hopf laws `Line.VSM.mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`,
`Line.VSM.mem_den_unstable_of_bautinFormAngle_neg`
(`theorem/GridTiedConverter/GFM/HopfLyapunovCurrent.lean`); the degenerate set
`Line.VSM.Model.Degenerate` and the fold laws `Line.VSM.mem_den_unstable_of_fold_of_ne`,
`Line.VSM.mem_den_unstable_of_fold_of_ne_zeroHopf`
(`theorem/GridTiedConverter/GFM/HopfLineMembership.lean`); the pattern of the rate-coupled GFL PLL
(`GFL.RatePLL.mem_den_locallyAsymptoticallyStable_iff`,
`theorem/GridTiedConverter/GFL/RatePLLHopf.lean`); the Bogdanov–Takens law
`Line.VSM.mem_den_unstable_of_bt` (`theorem/GridTiedConverter/GFM/BTCoefficientLine.lean`) and the
zero–Hopf law `Line.VSM.mem_den_unstable_of_zeroHopf`
(`theorem/GridTiedConverter/GFM/LineVSMZeroHopf.lean`); Kuznetsov, *Elements of Applied
Bifurcation Theory* (3rd ed.), §3.2, §8.4, §8.5.

Results.
* `Line.VSM.Model.Undecided`: the triple-zero points and the Bautin-type points.
* Off the degenerate set `Line.VSM.Model.Degenerate` (private steps): a physical model is locally
  asymptotically stable, equivalently Lyapunov stable, iff it is balanced and either meets the
  strict quartic Routh conditions or lies on the Hopf boundary with `a₁, a₀ > 0` and
  `𝔅_δ(D/M, R/L, ω₀, Q/M, t) > 0`; the excluded cases are unstable: not balanced (the operating
  point is not an equilibrium), a strict Routh violation (`Line.VSM.mem_den_unstable`), the fold
  off the zero–Hopf points, the Hopf boundary with `𝔅_δ < 0`.

Family and connection conclusions.
No new family: connection conclusions on `Line.VSM.family`.
* **`Line.VSM.mem_den_unstable_of_fold_of_ne_tripleZero`** (the fold decided): a balanced physical
  model at `K = 0` other than a triple zero (`a₁ = a₂ = 0`) is unstable.
* **`Line.VSM.mem_den_locallyAsymptoticallyStable_iff_of_not_undecided`**,
  **`Line.VSM.mem_den_lyapunovStable_iff_of_not_undecided`**: off `Line.VSM.Model.Undecided` a
  physical model is locally asymptotically stable, equivalently Lyapunov stable, iff it is
  balanced and either meets the strict quartic Routh conditions or lies on the Hopf boundary with
  `a₁, a₀ > 0` and `𝔅_δ > 0`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSM

/-- The balanced points of the VSM on the line still undecided once the zero–Hopf points are
decided: the triple zero (`K = 0`, `a₁ = a₂ = 0`) and the Bautin-type points of the Hopf boundary
(`a₃ a₂ a₁ = a₁² + a₃² a₀`, `a₁, a₀ > 0`, `𝔅_δ = 0`). -/
def Model.Undecided (m : Model) : Prop :=
  Meets m .balanced ∧ ((m.K = 0 ∧ m.g.coeff1 m.Q = 0 ∧ m.g.coeff2 m.Q = 0) ∨
    (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
    m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
    0 < m.g.coeff0 m.Q ∧ bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)
      m.angleShift = 0))

/-- **The fold decided off the triple zero**: a balanced physical model at a fold `K = 0` with
`(a₁, a₂) ≠ (0, 0)` is unstable: off the zero–Hopf points
`Line.VSM.mem_den_unstable_of_fold_of_ne_zeroHopf`; at them (`a₃ a₂ = a₁`, so `a₂ ≠ 0`) a strict
Routh violation (`a₂ < 0`, `Line.VSM.mem_den_unstable`) or the zero–Hopf law
(`a₂ > 0`, `Line.VSM.mem_den_unstable_of_zeroHopf`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_fold_of_ne_tripleZero (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K = 0)
    (h : ¬ (m.g.coeff1 m.Q = 0 ∧ m.g.coeff2 m.Q = 0)) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  by_cases h32 : m.g.coeff3 * m.g.coeff2 m.Q = m.g.coeff1 m.Q
  · rcases lt_trichotomy (m.g.coeff2 m.Q) 0 with h2 | h2 | h2
    · exact mem_den_unstable m hp hb (Or.inr (Or.inl h2))
    · exact absurd ⟨by rw [← h32, h2, mul_zero], h2⟩ h
    · exact mem_den_unstable_of_zeroHopf m hp hb hK h32 h2
  · exact mem_den_unstable_of_fold_of_ne_zeroHopf m hp hb hK h32

/-- Off the degenerate set, a Lyapunov stable physical model is balanced and either meets the
strict quartic Routh conditions or lies on the Hopf boundary with `𝔅_δ > 0`: every other case
is unstable (not balanced, a strict Routh violation, the fold off the zero–Hopf points, the
subcritical Hopf boundary). -/
@[tmio TM, powerlib_domain] private theorem rhs_of_lyapunovStable (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate)
    (hl : m ∈ family.den (.flow .lyapunovStable)) :
    Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
      0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
        (m.Q / m.g.M) m.angleShift)) := by
  have hunst : m ∈ family.den (.flow .unstable) →
      m ∉ family.den (.flow .lyapunovStable) := fun hu => by
    have h := Spectral.not_mem_den_lyapunovStable_of_unstable hu
    unfold powerlib.TMIO.Statement at h
    exact h
  obtain ⟨hN, hM, hD⟩ := hp
  have hZ := hN.absSq_pos
  have hρ : 0 < m.g.ρ := by
    have : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
      simp only [Network.ρ, Network.σ, Network.absSq]; field_simp [hN.L.ne']
    rw [this]; exact div_pos hZ (pow_pos hN.L 2)
  have h3 : 0 < m.g.coeff3 := by
    have : 0 ≤ m.g.σ := div_nonneg hN.R hN.L.le
    unfold coeff3; positivity
  have hb : Meets m .balanced := by
    by_contra hb
    have hne : m.field 0 ≠ 0 := by
      intro h0
      apply hb
      have h' : m.g.field m.point = 0 := by simpa [Model.field] using h0
      exact (m.field_point_eq_zero_iff hM.ne' hN.L.ne' hZ.ne').mp h'
    rw [(connection_proof% family_isAutonomous.mem_den_flow)] at hl
    change LyapunovStable m.field 0 at hl
    exact Dynamics.unstable_of_ne_zero m.contDiff_field hne hl
  refine ⟨hb, ?_⟩
  by_cases hv : m.RouthViolation
  · exact absurd hl (hunst (mem_den_unstable m ⟨hN, hM, hD⟩ hb hv))
  by_cases hr : m.Routh
  · exact Or.inl hr
  right
  unfold Model.RouthViolation Criteria.QuarticRouthViolation at hv
  unfold Model.Routh Criteria.QuarticRouth at hr
  push Not at hv hr
  obtain ⟨-, -, v1, v0, v4⟩ := hv
  have h0 : 0 < m.g.coeff0 m.Q := by
    rcases v0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [m.coeff0_eq hN.L.ne' hZ] at h
      have h' : m.g.ρ * m.K = 0 := by
        rcases div_eq_zero_iff.mp h.symm with h'' | h''
        · exact h''
        · exact absurd h'' hM.ne'
      have hK : m.K = 0 := (mul_eq_zero.mp h').resolve_left hρ.ne'
      by_cases hd1 : m.g.coeff3 * m.g.coeff2 m.Q = m.g.coeff1 m.Q
      · exact hd ⟨hb, Or.inl ⟨hK, hd1⟩⟩
      · exact hunst (mem_den_unstable_of_fold_of_ne_zeroHopf m ⟨hN, hM, hD⟩ hb hK hd1) hl
  have h1 : 0 < m.g.coeff1 m.Q := by
    rcases v1.lt_or_eq with h | h
    · exact h
    · rw [← h] at v4
      have : 0 < m.g.coeff3 ^ 2 * m.g.coeff0 m.Q := by positivity
      nlinarith
  have hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q :=
    le_antisymm (hr h3 h1 h0) v4
  refine ⟨hH, h1, h0, ?_⟩
  rcases lt_trichotomy (bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)
    m.angleShift) 0 with hB | hB | hB
  · exact absurd hl (hunst
      (mem_den_unstable_of_bautinFormAngle_neg m ⟨hN, hM, hD⟩ hb hH h1 h0 hB))
  · exact absurd ⟨hb, Or.inr ⟨hH, h1, h0, hB⟩⟩ hd
  · exact hB

/-- The strict Routh conditions and the supercritical Hopf boundary give local asymptotic
stability (the family translation and
`Line.VSM.mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`). -/
@[tmio TM, powerlib_domain] private theorem las_of_rhs (m : Model) (hp : Meets m .physical)
    (h : Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
      0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
        (m.Q / m.g.M) m.angleShift))) :
    m ∈ family.den (.flow .locallyAsymptoticallyStable) := by
  have hs := chain_le_semantics
  unfold powerlib.TMIO.Statement at hs
  obtain ⟨hN, hM, hD⟩ := hp
  revert h
  rintro ⟨hb, hr | ⟨hH, h1, h0, hB⟩⟩
  · refine (Family.chain_le_semantics_iff.mp hs _) ((TMIO.mem_realize _ _ _).mpr ?_)
    intro q hq
    simp only [family, translate, Spectral.localTable, Spectral.table, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hb
    · exact ⟨hN, hM, hD⟩
    · exact hr
  · exact mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos m ⟨hN, hM, hD⟩ hb hH h1
      h0 hB

/-- Local asymptotic membership off the degenerate set (`Line.VSM.Model.Degenerate`: the
zero–Hopf fold points and the Bautin-type points), the step of
`Line.VSM.mem_den_locallyAsymptoticallyStable_iff_of_not_undecided` off them. -/
@[tmio TM, powerlib_domain] private theorem las_iff_of_not_degenerate (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
        m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
          (m.Q / m.g.M) m.angleShift))) := by
  unfold TMIO.Statement
  refine ⟨fun hl => rhs_of_lyapunovStable m hp hd ?_, las_of_rhs m hp⟩
  have h := Spectral.den_las_subset_lyapunovStable (F := family)
  unfold powerlib.TMIO.Statement at h
  exact h hl

/-- Lyapunov membership off the degenerate set (`Line.VSM.Model.Degenerate`), the step of
`Line.VSM.mem_den_lyapunovStable_iff_of_not_undecided` off it. -/
@[tmio TM, powerlib_domain] private theorem lyapunovStable_iff_of_not_degenerate (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Degenerate) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
        m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
          (m.Q / m.g.M) m.angleShift))) := by
  unfold TMIO.Statement
  refine ⟨rhs_of_lyapunovStable m hp hd, fun h => ?_⟩
  have hs := Spectral.den_las_subset_lyapunovStable (F := family)
  unfold powerlib.TMIO.Statement at hs
  exact hs (las_of_rhs m hp h)

/-- At a zero–Hopf point off the triple zero the model is unstable and the right-hand side of the
membership fails (`a₀ = ρK/M = 0`). -/
@[tmio TM, powerlib_domain] private theorem zeroHopf_cases (m : Model) (hp : Meets m .physical)
    (hd : ¬ m.Undecided) (hdeg : m.Degenerate) :
    m ∈ family.den (.flow .unstable) ∧ ¬ (Meets m .balanced ∧ (m.Routh ∨
      (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
        m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
          (m.Q / m.g.M) m.angleShift))) := by
  obtain ⟨hb, ⟨hK, -⟩ | hB⟩ := hdeg
  · have hu := mem_den_unstable_of_fold_of_ne_tripleZero m hp hb hK
      fun h => hd ⟨hb, Or.inl ⟨hK, h.1, h.2⟩⟩
    unfold TMIO.Statement at hu
    have h0 : m.g.coeff0 m.Q = 0 := by
      rw [m.coeff0_eq hp.1.L.ne' hp.1.absSq_pos, hK]; simp
    refine ⟨hu, ?_⟩
    rintro ⟨-, hr | ⟨-, -, h0', -⟩⟩
    · exact (lt_irrefl (0 : ℝ)) (h0 ▸ hr.2.2.1)
    · exact (lt_irrefl (0 : ℝ)) (h0 ▸ h0')
  · exact absurd ⟨hb, Or.inr hB⟩ hd

/-- **Complete Lyapunov membership off the undecided points**: a physical model off
`Line.VSM.Model.Undecided` (the triple zero and the Bautin-type points) is Lyapunov stable iff it
is balanced and either meets the strict quartic Routh conditions or lies on the Hopf boundary
with `a₁, a₀ > 0` and `𝔅_δ > 0` (off the degenerate set `Line.VSM.Model.Degenerate`,
the zero–Hopf points unstable). -/
@[tmio TM, powerlib_domain] theorem mem_den_lyapunovStable_iff_of_not_undecided (m : Model)
    (hp : Meets m .physical) (hd : ¬ m.Undecided) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
        m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
          (m.Q / m.g.M) m.angleShift))) := by
  by_cases hdeg : m.Degenerate
  · obtain ⟨hu, hn⟩ := zeroHopf_cases m hp hd hdeg
    have hl := Spectral.not_mem_den_lyapunovStable_of_unstable hu
    unfold TMIO.Statement at hl ⊢
    exact ⟨fun h => absurd h hl, fun h => absurd h hn⟩
  · exact lyapunovStable_iff_of_not_degenerate m hp hdeg

/-- **Complete local asymptotic membership off the undecided points**: a physical model off
`Line.VSM.Model.Undecided` is locally asymptotically stable iff it is balanced and either meets
the strict quartic Routh conditions or lies on the Hopf boundary with `a₁, a₀ > 0` and `𝔅_δ > 0`
(off the degenerate set `Line.VSM.Model.Degenerate`, the zero–Hopf points
unstable). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_iff_of_not_undecided
    (m : Model) (hp : Meets m .physical) (hd : ¬ m.Undecided) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ (m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
        m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q ∧ 0 < m.g.coeff1 m.Q ∧
        0 < m.g.coeff0 m.Q ∧ 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0
          (m.Q / m.g.M) m.angleShift))) := by
  by_cases hdeg : m.Degenerate
  · obtain ⟨hu, hn⟩ := zeroHopf_cases m hp hd hdeg
    have hl := Spectral.not_mem_den_lyapunovStable_of_unstable hu
    have hs := Spectral.den_las_subset_lyapunovStable (F := family)
    unfold TMIO.Statement at hl hs ⊢
    exact ⟨fun h => absurd (hs h) hl, fun h => absurd h hn⟩
  · exact las_iff_of_not_degenerate m hp hdeg

end VSM
end powerlib.GFM.Line
