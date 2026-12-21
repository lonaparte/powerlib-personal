import theorem.GridTiedConverter.GFM.Line.VSMLPFFamily

/-! # The VSM with a power filter on a dynamic line: the exact Routh boundary

Part `Boundary` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`. Sections: the
exact Routh boundary.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `mem_den_locallyExponentiallyStable_iff` — **Exact quintic boundary**: a balanced model with
  physical parameters is locally exponentially stable iff `K > 0` and the Hurwitz determinants
  `Δ₂, Δ₃, Δ₄` of the monic characteristic polynomial at the operating point are positive
  (`Δ₁ = 2σ + D/M + ω_c > 0` always; `Δ₅ = a₀ Δ₄` with `a₀ = ω_c ρ K/M`; exactness
  `VSMLPF.exactUnder_locallyExponentiallyStable`).
* `mem_den_unstable_of_K_neg` — **No reverse disagreement on the saddle side**: a negative
  synchronizing coefficient makes the constant coefficient `ω_c ρ K/M` negative, so a balanced
  physical model with `K < 0` is unstable (as is its quasi-static reduction).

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
/-! ## The exact Routh boundary -/

@[tmio M, powerlib_domain] private theorem ρ_pos {m : Model} (hp : Meets m .physical) :
    0 < m.g.ρ := by
  have : m.g.ρ = m.g.absSq / m.g.L ^ 2 := by
    simp only [Network.ρ, Network.σ, Network.absSq]; field_simp [hp.1.L.ne']
  rw [this]; exact div_pos hp.1.absSq_pos (pow_pos hp.1.L 2)

@[tmio M, powerlib_domain] private theorem routh_iff {m : Model} (hp : Meets m .physical) :
    m.Routh ↔ 0 < m.K ∧ 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) ∧
      0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
        (m.g.coeff0 m.Q) ∧
      0 < Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
        (m.g.coeff0 m.Q) := by
  obtain ⟨hN, hM, hD, hω⟩ := hp
  have hρ := ρ_pos (m := m) ⟨hN, hM, hD, hω⟩
  have hσ : 0 ≤ m.g.σ := div_nonneg hN.R hN.L.le
  have h4 : 0 < m.g.coeff4 := by unfold coeff4; positivity
  have e0 := m.coeff0_eq hN.L.ne' hN.absSq_pos
  have hc : 0 < m.g.ωc * (m.g.ρ / m.g.M) := by positivity
  have e0' : m.g.coeff0 m.Q = m.g.ωc * (m.g.ρ / m.g.M) * m.K := by rw [e0]; ring
  unfold Model.Routh Criteria.QuinticRouth Criteria.quinticHurwitzDet5
  rw [e0']
  constructor
  · rintro ⟨-, h2, h3, h4', h5⟩
    refine ⟨?_, h2, h3, h4'⟩
    have : 0 < m.g.ωc * (m.g.ρ / m.g.M) * m.K := pos_of_mul_pos_left h5 h4'.le
    exact pos_of_mul_pos_right this hc.le
  · rintro ⟨hK, h2, h3, h4'⟩
    exact ⟨h4, h2, h3, h4', mul_pos (mul_pos hc hK) h4'⟩

/-- **Exact quintic boundary**: a balanced model with physical parameters is locally
exponentially stable iff `K > 0` and the Hurwitz determinants `Δ₂, Δ₃, Δ₄` of the monic
characteristic polynomial at the operating point are positive (`Δ₁ = 2σ + D/M + ω_c > 0`
always; `Δ₅ = a₀ Δ₄` with `a₀ = ω_c ρ K/M`; exactness
`VSMLPF.exactUnder_locallyExponentiallyStable`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyExponentiallyStable_iff (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) :
    connection% (m ∈ family.den (.flow .locallyExponentiallyStable) ↔
      0 < m.K ∧ 0 < Criteria.quinticHurwitzDet2 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) ∧
        0 < Criteria.quinticHurwitzDet3 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
          (m.g.coeff0 m.Q) ∧
        0 < Criteria.quinticHurwitzDet4 m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
          (m.g.coeff0 m.Q)) := by
  have hex := exactUnder_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hex ⊢
  rw [← routh_iff hp]
  constructor
  · intro hs
    have hm := (Spectral.exactUnder_iff_forall.mp hex m
      ((TMIO.mem_realize _ _ _).mpr fun q hq => by
        rw [Set.mem_singleton_iff.mp hq]; exact hp)).mpr hs
    exact (TMIO.mem_realize _ _ _).mp hm .routh (by simp [family, translate, Spectral.table])
  · exact mem_den_locallyExponentiallyStable m hp hb

/-- **No reverse disagreement on the saddle side**: a negative synchronizing coefficient makes
the constant coefficient `ω_c ρ K/M` negative, so a balanced physical model with `K < 0` is
unstable (as is its quasi-static reduction). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_K_neg (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hK : m.K < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  refine mem_den_unstable m hp hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  rw [m.coeff0_eq hp.1.L.ne' hp.1.absSq_pos]
  exact mul_neg_of_pos_of_neg hp.2.2.2
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (ρ_pos hp) hK) hp.2.1)

end VSMLPF

end powerlib.GFM.Line
