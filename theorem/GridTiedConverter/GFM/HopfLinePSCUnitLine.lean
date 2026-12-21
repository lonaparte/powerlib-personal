import theorem.GridTiedConverter.GFM.HopfLinePSCBautin

/-! # Hopf and fold points of power synchronization on a dynamic line, part `UnitLine`

Part `UnitLine` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `unitLine` — The unit line with grid voltage `V` and gain `K_p`, read at `δ* = 0`.
* `unitLine_critGain_mem_den_locallyAsymptoticallyStable` — **A supercritical Hopf point at the
  critical gain**: on the unit line at zero load (`V = 1`, `Q = 0`) the critical gain
  `K_p = K_p,crit = 4` puts the model on the Hopf boundary (`(s² + 2)(s + 2)`) with `𝔅_P = 64 > 0`:
  it is locally asymptotically stable (`mem_den_locallyAsymptoticallyStable_of_bautinForm_pos`),
  although its linearization has the eigenvalues `±i√2`.
* `unitLine_subcritical_mem_den_unstable` — **A subcritical Hopf point**: on the unit line with
  `V = 20/17` and `K_p = 34` (`Q = −3/34`, `κ = −3`; the cubic `(s² + 8)(s + 5)`)
  `𝔅_P = −69440 < 0`: the model is unstable (`mem_den_unstable_of_bautinForm_neg`).
* `unitLine_bautin_firstLyapunov` — **A degenerate (Bautin-type) point, located**: on the unit line
  with `V = 6/5` and `K_p = 20` (`Q = −1/10`, `κ = −2`; the cubic `(s² + 6)(s + 4)`) the model is
  balanced, physical and on the Hopf boundary, it has a critical pair, and every critical pair has
  `ℓ₁ = 0` (`Line.PSC.Model.sign_firstLyapunov_crit`, `ℌ_P(−2, 1, 1) = 0`).
* `not_exactUnder_unstable` — **The instability translation is not exact within physical models**:
  it asks for a strict violation of the cubic Routh conditions, but the subcritical witness lies on
  the Routh boundary (`a₂ a₁ = a₀`) and is unstable (`unitLine_subcritical_mem_den_unstable`).
* `not_exactUnder_locallyAsymptoticallyStable` — **The local asymptotic translation is not exact
  within physical models**: it asks for the strict cubic Routh conditions, but the supercritical
  witness at the critical gain lies on the Routh boundary and is locally asymptotically stable
  (`unitLine_critGain_mem_den_locallyAsymptoticallyStable`).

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

/-! ## Witnesses on the unit line at `δ* = 0`

The line `E = 1`, `R = L = ω₀ = 1` (`X = 1`, `|Z|² = 2`) with grid voltage `V`, gain `K_p` and the
set-point `P_ref = P(0) = (1 − V)/2`, read at `δ* = 0`: `Q = (1 − V)/2`, `t = 0`, and
`a₂ = 2 − K_p Q`, `a₁ = 2 − 2K_p Q`, `a₀ = K_p V`. -/

/-- The unit line with grid voltage `V` and gain `K_p`, read at `δ* = 0`. -/
def unitLine (V Kp : ℝ) : Model := ⟨⟨⟨1, V, 1, 1, 1⟩, Kp, (1 - V) / 2⟩, 0⟩

@[tmio M, powerlib_domain] private theorem unitLine_physical {V Kp : ℝ} (hV : 0 < V)
    (hK : 0 < Kp) : Meets (unitLine V Kp) .physical :=
  ⟨⟨by norm_num [unitLine], hV, by norm_num [unitLine], by norm_num [unitLine],
    by norm_num [unitLine]⟩, hK⟩

@[tmio M, powerlib_domain] private theorem unitLine_balanced (V Kp : ℝ) :
    Meets (unitLine V Kp) .balanced := by
  change (unitLine V Kp).g.qssPower 0 = (1 - V) / 2
  rw [Network.qssPower_eq _ (by norm_num [unitLine, Network.absSq, Network.X])]
  norm_num [unitLine, Network.absSq, Network.X]

@[tmio M, powerlib_domain] private theorem unitLine_Q (V Kp : ℝ) :
    (unitLine V Kp).Q = (1 - V) / 2 := by
  change (unitLine V Kp).g.qssReactive 0 = (1 - V) / 2
  rw [Network.qssReactive_eq _ (by norm_num [unitLine, Network.absSq, Network.X])]
  norm_num [unitLine, Network.absSq, Network.X]

@[tmio M, powerlib_domain] private theorem unitLine_angleShift (V Kp : ℝ) :
    (unitLine V Kp).angleShift = 0 := by
  rw [Model.angleShift, unitLine_Q]
  norm_num [unitLine]

@[tmio M, powerlib_domain] private theorem unitLine_coeffs (V Kp : ℝ) :
    (unitLine V Kp).g.coeff2 (unitLine V Kp).Q = 2 - Kp * ((1 - V) / 2) ∧
      (unitLine V Kp).g.coeff1 (unitLine V Kp).Q = 2 - 2 * (Kp * ((1 - V) / 2)) ∧
      (unitLine V Kp).g.coeff0 (unitLine V Kp).Q = Kp * V := by
  rw [unitLine_Q]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [coeff2, coeff1, coeff0, Network.ρ, Network.σ, Network.X,
    unitLine]

/-- **A supercritical Hopf point at the critical gain**: on the unit line at zero load (`V = 1`,
`Q = 0`) the critical gain `K_p = K_p,crit = 4` puts the model on the Hopf boundary
(`(s² + 2)(s + 2)`) with `𝔅_P = 64 > 0`: it is locally asymptotically stable
(`mem_den_locallyAsymptoticallyStable_of_bautinForm_pos`), although its linearization has the
eigenvalues `±i√2`. -/
@[tmio TM, powerlib_domain] theorem unitLine_critGain_mem_den_locallyAsymptoticallyStable :
    connection% (unitLine 1 4 ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  obtain ⟨h2, h1, h0⟩ := unitLine_coeffs 1 4
  refine mem_den_locallyAsymptoticallyStable_of_bautinForm_pos _
    (unitLine_physical (by norm_num) (by norm_num)) (unitLine_balanced 1 4)
    (by rw [h2, h1, h0]; norm_num) (by rw [h1]; norm_num) (by rw [h0]; norm_num) ?_
  rw [unitLine_angleShift, unitLine_Q]
  norm_num [bautinForm, bautinG, bautinH, unitLine]

/-- **A subcritical Hopf point**: on the unit line with `V = 20/17` and `K_p = 34` (`Q = −3/34`,
`κ = −3`; the cubic `(s² + 8)(s + 5)`) `𝔅_P = −69440 < 0`: the model is unstable
(`mem_den_unstable_of_bautinForm_neg`). -/
@[tmio TM, powerlib_domain] theorem unitLine_subcritical_mem_den_unstable :
    connection% (unitLine (20 / 17) 34 ∈ family.den (.flow .unstable)) := by
  obtain ⟨h2, h1, h0⟩ := unitLine_coeffs (20 / 17) 34
  refine mem_den_unstable_of_bautinForm_neg _
    (unitLine_physical (by norm_num) (by norm_num)) (unitLine_balanced _ _)
    (by rw [h2, h1, h0]; norm_num) (by rw [h1]; norm_num) (by rw [h0]; norm_num) ?_
  rw [unitLine_angleShift, unitLine_Q]
  norm_num [bautinForm, bautinG, bautinH, unitLine]

/-- **A degenerate (Bautin-type) point, located**: on the unit line with `V = 6/5` and `K_p = 20`
(`Q = −1/10`, `κ = −2`; the cubic `(s² + 6)(s + 4)`) the model is balanced, physical and on the
Hopf boundary, it has a critical pair, and every critical pair has `ℓ₁ = 0`
(`Line.PSC.Model.sign_firstLyapunov_crit`, `ℌ_P(−2, 1, 1) = 0`). Its stability is decided by the
second Lyapunov coefficient in `theorem/GridTiedConverter/GFM/HopfBautinPSC.lean` (unstable,
`Line.PSC.unitLine_bautin_mem_den_unstable`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem unitLine_bautin_firstLyapunov :
    (∃ q p : Fin 3 → ℂ, IsCriticalPair (unitLine (6 / 5) 20).field 0 (Real.sqrt 6) q p) ∧
      ∀ ω (q p : Fin 3 → ℂ), IsCriticalPair (unitLine (6 / 5) 20).field 0 ω q p →
        firstLyapunov (unitLine (6 / 5) 20).field 0 ω q p = 0 := by
  obtain ⟨h2, h1, h0⟩ := unitLine_coeffs (6 / 5) 20
  have hp := unitLine_physical (V := 6 / 5) (Kp := 20) (by norm_num) (by norm_num)
  have hb := unitLine_balanced (6 / 5) 20
  have hH : (unitLine (6 / 5) 20).g.coeff2 (unitLine (6 / 5) 20).Q *
      (unitLine (6 / 5) 20).g.coeff1 (unitLine (6 / 5) 20).Q =
      (unitLine (6 / 5) 20).g.coeff0 (unitLine (6 / 5) 20).Q := by rw [h2, h1, h0]; norm_num
  have h1p : 0 < (unitLine (6 / 5) 20).g.coeff1 (unitLine (6 / 5) 20).Q := by rw [h1]; norm_num
  have h0p : 0 < (unitLine (6 / 5) 20).g.coeff0 (unitLine (6 / 5) 20).Q := by rw [h0]; norm_num
  refine ⟨?_, fun ω q p hcp => ?_⟩
  · have h : ∃ q p : Fin 3 → ℂ, IsCriticalPair (unitLine (6 / 5) 20).field 0
        (Real.sqrt ((unitLine (6 / 5) 20).g.coeff1 (unitLine (6 / 5) 20).Q)) q p :=
      ⟨_, _, Model.isCriticalPair_crit hp hb hH (Real.sqrt_pos.mpr h1p) (Real.sq_sqrt h1p.le)⟩
    rwa [h1, show (2 : ℝ) - 2 * (20 * ((1 - 6 / 5) / 2)) = 6 by norm_num] at h
  · have hs := Model.sign_firstLyapunov_crit hp hb hH h1p h0p hcp
    have hB : bautinForm ((unitLine (6 / 5) 20).g.Kp * (unitLine (6 / 5) 20).Q)
        ((unitLine (6 / 5) 20).g.R / (unitLine (6 / 5) 20).g.L) (unitLine (6 / 5) 20).g.ω0
        (unitLine (6 / 5) 20).angleShift = 0 := by
      rw [unitLine_angleShift, unitLine_Q]
      norm_num [bautinForm, bautinG, bautinH, unitLine]
    rw [hB, sign_zero, neg_zero] at hs
    exact sign_eq_zero_iff.mp hs

@[tmio M, powerlib_domain] private theorem unitLine_not_routhViolation :
    ¬ (unitLine (20 / 17) 34).RouthViolation := by
  obtain ⟨h2, h1, h0⟩ := unitLine_coeffs (20 / 17) 34
  rw [Model.RouthViolation, Criteria.CubicRouthViolation, h2, h1, h0]
  norm_num

@[tmio M, powerlib_domain] private theorem unitLine_not_routh : ¬ (unitLine 1 4).Routh := by
  obtain ⟨h2, h1, h0⟩ := unitLine_coeffs 1 4
  rw [Model.Routh, Criteria.CubicRouth, h2, h1, h0]
  norm_num

/-- **The instability translation is not exact within physical models**: it asks for a strict
violation of the cubic Routh conditions, but the subcritical witness lies on the Routh boundary
(`a₂ a₁ = a₀`) and is unstable (`unitLine_subcritical_mem_den_unstable`). -/
@[tmio TM, powerlib_domain] theorem not_exactUnder_unstable :
    connection% (¬ family.ExactUnder {.physical} (.flow .unstable)) := by
  have hmem := unitLine_subcritical_mem_den_unstable
  unfold powerlib.TMIO.Statement at hmem ⊢
  refine Spectral.not_exactUnder_of_witness ?_ hmem (q := .destabilizing) ?_ ?_
  · rw [(connection_proof% TMIO.mem_realize)]
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact unitLine_physical (by norm_num) (by norm_num)
  · simp [family, translate, Spectral.localTable, Spectral.table]
  · exact unitLine_not_routhViolation

/-- **The local asymptotic translation is not exact within physical models**: it asks for the
strict cubic Routh conditions, but the supercritical witness at the critical gain lies on the
Routh boundary and is locally asymptotically stable
(`unitLine_critGain_mem_den_locallyAsymptoticallyStable`). -/
@[tmio TM, powerlib_domain] theorem not_exactUnder_locallyAsymptoticallyStable :
    connection% (¬ family.ExactUnder {.physical} (.flow .locallyAsymptoticallyStable)) := by
  have hmem := unitLine_critGain_mem_den_locallyAsymptoticallyStable
  unfold powerlib.TMIO.Statement at hmem ⊢
  refine Spectral.not_exactUnder_of_witness ?_ hmem (q := .routh) ?_ ?_
  · rw [(connection_proof% TMIO.mem_realize)]
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact unitLine_physical (by norm_num) (by norm_num)
  · simp [family, translate, Spectral.localTable, Spectral.table]
  · exact unitLine_not_routh

end PSC
end powerlib.GFM.Line
