import theorem.GridTiedConverter.GFM.Line.VSMLPFBoundary

/-! # The VSM with a power filter on a dynamic line, part `Witness`

Part `Witness` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`. Sections: the
phasor model stable, the full model unstable.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
The connection `lowDamping_lossy_stable_full_unstable` (the reduced lossy model and the full
line model of one design) follows the Agda scaffold
`theorem/GridTiedConverter/GFM/Line/LineReduction.agda`.

Results
* `Model.toLossy` — The quasi-static reduction of a model: the lossy three-state model
  `GFM.VSMLPFLossy` of the same data about the same angle (`VSMLPF.reducedField_eq_lossy`).
* `lossy_stable_full_unstable_of_violation` — **Phasor model stable, full model unstable**: a
  balanced model with physical parameters whose quasi-static reduction meets `0 < K < D ω_c + D²/M`
  and whose quintic Routh conditions are strictly violated has a locally exponentially stable
  reduction (the lossy three-state model `GFM.VSMLPFLossy`, `VSMLPF.Model.toLossy`) and is itself
  unstable.
* `lossyWitness` — The lossy line `E = V = R = L = ω₀ = 1` (`X = 1`, `|Z|² = 2`) with `M = 1`,
  damping `D`, filter bandwidth `ω_c` and zero set-point, read at `δ* = 0`: the zero-load point,
  current `i_s(0) = 0`, `Q = 0`, `K = κ = 1/2`, `σ = 1`, `ρ = 2`.
* `lowDamping` — The witness below the boundary, `D = 1/2`, `ω_c = 1`.
* `highDamping` — The witness above the boundary, `D = 1`, `ω_c = 1`.
* `lowDamping_lossy_stable_full_unstable` — **Boundary witness below the boundary**: at `D = 1/2`,
  `ω_c = 1` the quasi-static reduction (`K = 1/2 < D ω_c + D²/M = 3/4`) is locally exponentially
  stable while the full model is unstable (`Δ₄ = −233/8`).
* `highDamping_stable` — **Boundary witness above the boundary**: at `D = 1`, `ω_c = 1` the full
  model is locally exponentially stable (`Δ₁, …, Δ₅ = 4, 22, 104, 61, 61`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSMLPF

variable (g : VSMLPF)
/-! ## The phasor model stable, the full model unstable -/

/-- The quasi-static reduction of a model: the lossy three-state model `GFM.VSMLPFLossy` of the
same data about the same angle (`VSMLPF.reducedField_eq_lossy`). -/
def Model.toLossy (m : Model) : powerlib.GFM.VSMLPFLossy.Model := ⟨m.g.toLossy, m.δ⟩

/-- The quasi-static reduction is locally exponentially stable when the angle is balanced, the
parameters physical and `0 < K < D ω_c + D²/M` (the lossless reading,
`GFM.VSMLPFLossy.den_eq_preimage`, and `GFM.VSMLPF.mem_den_locallyExponentiallyStable`). -/
@[tmio TM, powerlib_domain] private theorem toLossy_mem_den_locallyExponentiallyStable
    (m : Model) (hp : Meets m .physical) (hb : Meets m .balanced) (hK : 0 < m.K)
    (hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) :
    m.toLossy ∈ powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) := by
  have hden := powerlib.GFM.VSMLPFLossy.den_eq_preimage
  unfold powerlib.TMIO.Statement at hden
  rw [hden, Set.mem_preimage]
  have hv := powerlib.GFM.VSMLPF.mem_den_locallyExponentiallyStable m.toLossy.toVSMLPF hp.2.1
    hp.2.2.1 hp.2.2.2 ?_ hK hf
  · unfold powerlib.TMIO.Statement at hv
    exact hv
  · change m.g.A * Real.sin (m.δ - m.g.α) = m.g.Pref - m.g.c0
    have hP := m.g.qssPower_eq_polar hp.1.absSq_pos m.δ
    have hb' : m.g.qssPower m.δ = m.g.Pref := hb
    linarith

/-- **Phasor model stable, full model unstable**: a balanced model with physical parameters whose
quasi-static reduction meets `0 < K < D ω_c + D²/M` and whose quintic Routh conditions are
strictly violated has a locally exponentially stable reduction (the lossy three-state model
`GFM.VSMLPFLossy`, `VSMLPF.Model.toLossy`) and is itself unstable. -/
@[tmio TM, powerlib_domain] theorem lossy_stable_full_unstable_of_violation (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : 0 < m.K)
    (hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) (hv : m.RouthViolation) :
    connection% (m.toLossy ∈
        powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) ∧
      m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  exact ⟨toLossy_mem_den_locallyExponentiallyStable m hp hb hK hf, mem_den_unstable m hp hb hv⟩

/-- The lossy line `E = V = R = L = ω₀ = 1` (`X = 1`, `|Z|² = 2`) with `M = 1`, damping `D`,
filter bandwidth `ω_c` and zero set-point, read at `δ* = 0`: the zero-load point, current
`i_s(0) = 0`, `Q = 0`, `K = κ = 1/2`, `σ = 1`, `ρ = 2`. -/
def lossyWitness (D ωc : ℝ) : Model := ⟨⟨⟨⟨1, 1, 1, 1, 1⟩, 1, D, 0⟩, ωc⟩, 0⟩

/-- The witness below the boundary, `D = 1/2`, `ω_c = 1`. -/
def lowDamping : Model := lossyWitness (1 / 2) 1

/-- The witness above the boundary, `D = 1`, `ω_c = 1`. -/
def highDamping : Model := lossyWitness 1 1

@[tmio M, powerlib_domain] private theorem lossyWitness_physical {D ωc : ℝ} (hD : 0 < D)
    (hω : 0 < ωc) : Meets (lossyWitness D ωc) .physical :=
  ⟨⟨by norm_num [lossyWitness], by norm_num [lossyWitness], by norm_num [lossyWitness],
    by norm_num [lossyWitness], by norm_num [lossyWitness]⟩, by norm_num [lossyWitness], hD, hω⟩

@[tmio M, powerlib_domain] private theorem lossyWitness_is (D ωc : ℝ) :
    (lossyWitness D ωc).g.is 0 = 0 := by
  simp [Network.is, lossyWitness]

@[tmio M, powerlib_domain] private theorem lossyWitness_balanced (D ωc : ℝ) :
    Meets (lossyWitness D ωc) .balanced := by
  change (lossyWitness D ωc).g.qssPower 0 = 0
  simp [Network.qssPower, lossyWitness_is, Network.power_eq]

@[tmio M, powerlib_domain] private theorem lossyWitness_Q (D ωc : ℝ) :
    (lossyWitness D ωc).Q = 0 := by
  change (lossyWitness D ωc).g.qssReactive 0 = 0
  simp [Network.qssReactive, lossyWitness_is, Network.reactive_eq]

@[tmio M, powerlib_domain] private theorem lossyWitness_K (D ωc : ℝ) :
    (lossyWitness D ωc).K = 1 / 2 := by
  have hZ : 0 < (lossyWitness D ωc).g.absSq := by
    norm_num [Network.absSq, Network.X, lossyWitness]
  have h := (lossyWitness D ωc).g.syncCoeff_add_qssReactive hZ 0
  have hQ : (lossyWitness D ωc).g.qssReactive 0 = 0 := lossyWitness_Q D ωc
  change (lossyWitness D ωc).g.syncCoeff 0 = 1 / 2
  rw [hQ, add_zero] at h
  rw [h]; norm_num [Network.κ, Network.absSq, Network.X, lossyWitness]

/-- **Boundary witness below the boundary**: at `D = 1/2`, `ω_c = 1` the quasi-static reduction
(`K = 1/2 < D ω_c + D²/M = 3/4`) is locally exponentially stable while the full model is unstable
(`Δ₄ = −233/8`). -/
@[tmio TM, powerlib_domain] theorem lowDamping_lossy_stable_full_unstable :
    connection% (lowDamping.toLossy ∈
        powerlib.GFM.VSMLPFLossy.family.den (.flow .locallyExponentiallyStable) ∧
      lowDamping ∈ family.den (.flow .unstable)) := by
  have hK : lowDamping.K = 1 / 2 := lossyWitness_K _ _
  refine lossy_stable_full_unstable_of_violation lowDamping
    (lossyWitness_physical (by norm_num) (by norm_num)) (lossyWitness_balanced _ _)
    (by rw [hK]; norm_num) (by rw [hK]; norm_num [lowDamping, lossyWitness]) ?_
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
  rw [lowDamping, lossyWitness_Q]
  norm_num [coeff4, coeff3, coeff2, coeff1, coeff0, VSM.coeff1, VSM.coeff0,
    Criteria.quinticHurwitzDet4, Criteria.quinticHurwitzDet3, Criteria.quinticHurwitzDet2,
    Network.ρ, Network.σ, Network.X, lossyWitness]

/-- **Boundary witness above the boundary**: at `D = 1`, `ω_c = 1` the full model is locally
exponentially stable (`Δ₁, …, Δ₅ = 4, 22, 104, 61, 61`). -/
@[tmio TM, powerlib_domain] theorem highDamping_stable :
    connection% (highDamping ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold TMIO.Statement
  refine mem_den_locallyExponentiallyStable highDamping
    (lossyWitness_physical (by norm_num) (by norm_num)) (lossyWitness_balanced 1 1) ?_
  rw [Model.Routh, highDamping, lossyWitness_Q]
  norm_num [coeff4, coeff3, coeff2, coeff1, coeff0, VSM.coeff1, VSM.coeff0, Criteria.QuinticRouth,
    Criteria.quinticHurwitzDet5, Criteria.quinticHurwitzDet4, Criteria.quinticHurwitzDet3,
    Criteria.quinticHurwitzDet2, Network.ρ, Network.σ, Network.X, lossyWitness]

end VSMLPF

end powerlib.GFM.Line
