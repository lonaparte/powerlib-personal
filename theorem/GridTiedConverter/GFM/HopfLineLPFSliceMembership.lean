import theorem.GridTiedConverter.GFM.HopfLineLPFSliceModelLyapunov

/-! # The VSM with a power filter on the zero-current slice, part `Membership`

Part `Membership` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`. Sections:
complete local asymptotic membership on the slice.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Internal.sl_quintic_boundary` — The boundary `Δ₄ = 0` of the quintic Routh region with
  `a₀, Δ₂, Δ₃ > 0` is a Hopf point: `ω = √(a₀ Δ₂/Δ₃)` solves both frequency equations and the cubic
  cofactor is Hurwitz.
* `Model.sliceOmega` — **The Hopf frequency of a slice model read from its coefficients**,
  `ω = √(a₀ Δ₂/Δ₃)` (`Δ₂`, `Δ₃` the Hurwitz determinants of the quintic at the operating point): on
  the boundary `Δ₄ = 0` with `Δ₂, Δ₃ > 0` it is the frequency of the critical pair `±iω`.
* `Model.hopfAt_sliceOmega` — **The Hopf frequency read from the coefficients**: a physical slice
  model on the boundary `Δ₄ = 0` of the quintic Routh region with `Δ₂, Δ₃ > 0` has a Hopf point at
  `Line.VSMLPF.Model.sliceOmega` (`a₀ = c g w > 0` on the slice).
* `Model.SliceDegenerate` — **The degenerate balanced slice models**: a vanishing third Hurwitz
  determinant `Δ₃ = 0` of the quintic (two critical pairs, a multiple critical pair or worse), or a
  Hopf point (`Δ₄ = 0`, `Δ₂, Δ₃ > 0`) with a vanishing slice Bautin form `𝔅` at its frequency
  `Line.VSMLPF.Model.sliceOmega`.
* `mem_den_locallyAsymptoticallyStable_iff_slice` — **Complete local asymptotic membership on the
  zero-current slice**: a physical model on the slice (`δ* = 0`, `V = E`) off the degenerate set
  (`Line.VSMLPF.Model.SliceDegenerate`) is locally asymptotically stable iff it is balanced and
  either meets the strict quintic Routh conditions or has a Hopf point at some `ω` with
  `𝔅(D/M, R/L, ω₀, ω) > 0` (supercritical).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
namespace Internal
end Internal
open Internal

/-! ## Complete local asymptotic membership on the slice -/

/-- The boundary `Δ₄ = 0` of the quintic Routh region with `a₀, Δ₂, Δ₃ > 0` is a Hopf point:
`ω = √(a₀ Δ₂/Δ₃)` solves both frequency equations and the cubic cofactor is Hurwitz. -/
@[tmio M, powerlib_domain] theorem Internal.sl_quintic_boundary {a4 a3 a2 a1 a0 : ℝ}
    (h0 : 0 < a0) (d2 : 0 < Criteria.quinticHurwitzDet2 a4 a3 a2)
    (d3 : 0 < Criteria.quinticHurwitzDet3 a4 a3 a2 a1 a0)
    (d4 : Criteria.quinticHurwitzDet4 a4 a3 a2 a1 a0 = 0) {ω : ℝ}
    (hω : ω = Real.sqrt (a0 * Criteria.quinticHurwitzDet2 a4 a3 a2 /
      Criteria.quinticHurwitzDet3 a4 a3 a2 a1 a0)) :
    0 < ω ∧ ω ^ 4 - a3 * ω ^ 2 + a1 = 0 ∧ a4 * ω ^ 4 - a2 * ω ^ 2 + a0 = 0 ∧
      0 < a2 - a4 * ω ^ 2 ∧ a2 - a4 * ω ^ 2 < a4 * (a3 - ω ^ 2) := by
  subst hω
  unfold Criteria.quinticHurwitzDet4 Criteria.quinticHurwitzDet3 Criteria.quinticHurwitzDet2
    at d4
  unfold Criteria.quinticHurwitzDet3 Criteria.quinticHurwitzDet2 at d3 ⊢
  unfold Criteria.quinticHurwitzDet2 at d2
  set D2 := a4 * a3 - a2 with hD2
  set D3 := a2 * D2 - a4 * (a4 * a1 - a0) with hD3
  set x := a0 * D2 / D3 with hx
  have hxpos : 0 < x := by positivity
  have hxD : x * D3 = a0 * D2 := by rw [hx]; field_simp
  have e1 : x ^ 2 - a3 * x + a1 = 0 := by
    have h : D3 ^ 2 * (x ^ 2 - a3 * x + a1) = 0 := by
      rw [show D3 ^ 2 * (x ^ 2 - a3 * x + a1) = (x * D3) ^ 2 - a3 * D3 * (x * D3) + a1 * D3 ^ 2
        by ring, hxD, hD3, hD2]
      linear_combination (-a1 * a4 ^ 2 - a2 ^ 2 + a2 * a3 * a4) * d4
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 d3.ne')
  have e2 : a4 * x ^ 2 - a2 * x + a0 = 0 := by
    have h : D3 ^ 2 * (a4 * x ^ 2 - a2 * x + a0) = 0 := by
      rw [show D3 ^ 2 * (a4 * x ^ 2 - a2 * x + a0) =
        a4 * (x * D3) ^ 2 - a2 * D3 * (x * D3) + a0 * D3 ^ 2 by ring, hxD, hD3, hD2]
      linear_combination (-a0 * a4 ^ 2) * d4
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 d3.ne')
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  have hs4 : Real.sqrt x ^ 4 = x ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
  refine ⟨Real.sqrt_pos.mpr hxpos, ?_, ?_, ?_, ?_⟩
  · rw [hs4, hs2]; exact e1
  · rw [hs4, hs2]; exact e2
  · rw [hs2]
    by_contra hn
    push Not at hn
    nlinarith
  · rw [hs2]
    linarith

/-- **The Hopf frequency of a slice model read from its coefficients**,
`ω = √(a₀ Δ₂/Δ₃)` (`Δ₂`, `Δ₃` the Hurwitz determinants of the quintic at the operating point): on
the boundary `Δ₄ = 0` with `Δ₂, Δ₃ > 0` it is the frequency of the critical pair `±iω`. -/
def Model.sliceOmega (m : Model) : ℝ :=
  Real.sqrt (m.g.coeff0 m.Q * Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) /
    Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
      (m.g.coeff0 m.Q))

/-- **The Hopf frequency read from the coefficients**: a physical slice model on the boundary
`Δ₄ = 0` of the quintic Routh region with `Δ₂, Δ₃ > 0` has a Hopf point at
`Line.VSMLPF.Model.sliceOmega` (`a₀ = c g w > 0` on the slice). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.hopfAt_sliceOmega {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice)
    (d2 : 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q))
    (d3 : 0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q)
      (m.g.coeff1 m.Q) (m.g.coeff0 m.Q))
    (d4 : Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
      (m.g.coeff0 m.Q) = 0) :
    m.HopfAt m.sliceOmega := by
  obtain ⟨-, c4, -, -, -, c0⟩ := sl_coeffs hp hs
  obtain ⟨hd0, hσ, hG⟩ := sl_pos hp
  have h4 : 0 < m.g.coeff4 := by rw [c4]; have := hp.2.2.2; positivity
  have h0 : 0 < m.g.coeff0 m.Q := by rw [c0]; exact hG
  obtain ⟨hω, e1, e2, e0, eg⟩ := sl_quintic_boundary h0 d2 d3 d4 (ω := m.sliceOmega) rfl
  exact ⟨hω, e1, e2, h4, e0, eg⟩

/-- **The degenerate balanced slice models**: a vanishing third Hurwitz determinant `Δ₃ = 0`
of the quintic (two critical pairs, a multiple critical pair or worse), or a Hopf point
(`Δ₄ = 0`, `Δ₂, Δ₃ > 0`) with a vanishing slice Bautin form `𝔅` at its frequency
`Line.VSMLPF.Model.sliceOmega`. -/
def Model.SliceDegenerate (m : Model) : Prop :=
  Meets m .balanced ∧ (Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q)
    (m.g.coeff1 m.Q) (m.g.coeff0 m.Q) = 0 ∨
    (Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
      (m.g.coeff0 m.Q) = 0 ∧
    0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) ∧
    0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
      (m.g.coeff0 m.Q) ∧
    sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 m.sliceOmega = 0))

/-- **Complete local asymptotic membership on the zero-current slice**: a physical model on the
slice (`δ* = 0`, `V = E`) off the degenerate set (`Line.VSMLPF.Model.SliceDegenerate`) is locally
asymptotically stable iff it is balanced and either meets the strict quintic Routh conditions or
has a Hopf point at some `ω` with `𝔅(D/M, R/L, ω₀, ω) > 0` (supercritical). The excluded cases
are unstable: not balanced, a strict Routh violation (`Line.VSMLPF.mem_den_unstable`), a Hopf
point with `𝔅 < 0` (`Line.VSMLPF.mem_den_unstable_of_sliceBautin_neg`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_iff_slice (m : Model)
    (hp : Meets m .physical) (hs : m.OnSlice) (hd : ¬ m.SliceDegenerate) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable) ↔
      Meets m .balanced ∧ (m.Routh ∨ ∃ ω, m.HopfAt ω ∧
        0 < sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω)) := by
  unfold TMIO.Statement
  have hsem := chain_le_semantics
  unfold powerlib.TMIO.Statement at hsem
  have hunst : m ∈ family.den (.flow .unstable) →
      m ∉ family.den (.flow .locallyAsymptoticallyStable) := by
    intro hu hl
    rw [(connection_proof% family_isAutonomous.mem_den_flow)] at hu hl
    change Unstable m.field 0 at hu
    change LocalAsymptoticStable m.field 0 at hl
    exact hu hl.1
  obtain ⟨-, c4, -, -, -, c0⟩ := sl_coeffs hp hs
  obtain ⟨hd0, hσ, hG⟩ := sl_pos hp
  have h4 : 0 < m.g.coeff4 := by rw [c4]; have := hp.2.2.2; positivity
  have h0 : 0 < m.g.coeff0 m.Q := by rw [c0]; exact hG
  constructor
  · intro hl
    have hb : Meets m .balanced := by
      by_contra hb
      have hne : m.field 0 ≠ 0 := by
        intro h0'
        apply hb
        have h' : m.g.field m.point = 0 := by simpa [Model.field] using h0'
        exact (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne'
          hp.1.absSq_pos.ne').mp h'
      rw [(connection_proof% family_isAutonomous.mem_den_flow)] at hl
      change LocalAsymptoticStable m.field 0 at hl
      exact Dynamics.unstable_of_ne_zero m.contDiff_field hne hl.1
    refine ⟨hb, ?_⟩
    by_cases hv : m.RouthViolation
    · exact absurd hl (hunst (mem_den_unstable m hp hb hv))
    by_cases hr : m.Routh
    · exact Or.inl hr
    right
    unfold Model.RouthViolation Criteria.QuinticRouthViolation at hv
    unfold Model.Routh Criteria.QuinticRouth at hr
    push Not at hv hr
    obtain ⟨-, -, -, v1, -, v2, v3, v4⟩ := hv
    have d3 : 0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q)
        (m.g.coeff1 m.Q) (m.g.coeff0 m.Q) := by
      rcases v3.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨hb, Or.inl h.symm⟩ hd
    have d2 : 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) := by
      rcases v2.lt_or_eq with h | h
      · exact h
      · exfalso
        unfold Criteria.quinticHurwitzDet4 at v4
        unfold Criteria.quinticHurwitzDet3 at d3 v4
        rw [← h] at d3 v4
        have ht : m.g.coeff4 * m.g.coeff1 m.Q - m.g.coeff0 m.Q < 0 := by nlinarith
        nlinarith [mul_pos_of_neg_of_neg ht ht]
    have d4 : Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q)
        (m.g.coeff1 m.Q) (m.g.coeff0 m.Q) = 0 := by
      rcases v4.lt_or_eq with h | h
      · exfalso
        have h5 : 0 < Criteria.quinticHurwitzDet5 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q)
            (m.g.coeff1 m.Q) (m.g.coeff0 m.Q) := by
          unfold Criteria.quinticHurwitzDet5; positivity
        exact absurd (hr h4 d2 d3 h) (not_le.mpr h5)
      · exact h.symm
    have hH : m.HopfAt m.sliceOmega := m.hopfAt_sliceOmega hp hs d2 d3 d4
    refine ⟨m.sliceOmega, hH, ?_⟩
    rcases lt_trichotomy (sliceBautin (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 m.sliceOmega) 0 with
      hB | hB | hB
    · exact absurd hl (hunst (mem_den_unstable_of_sliceBautin_neg m hp hb hs hH hB))
    · exact absurd ⟨hb, Or.inr ⟨d4, d2, d3, hB⟩⟩ hd
    · exact hB
  · rintro ⟨hb, hr | ⟨ω, hH, hB⟩⟩
    · refine (Family.chain_le_semantics_iff.mp hsem _) ((TMIO.mem_realize _ _ _).mpr ?_)
      intro q hq
      simp only [family, translate, Spectral.localTable, Spectral.table, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact hb
      · exact hp
      · exact hr
    · exact mem_den_locallyAsymptoticallyStable_of_sliceBautin_pos m hp hb hs hH hB



end VSMLPF
end powerlib.GFM.Line
