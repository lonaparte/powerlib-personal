import theorem.GridTiedConverter.GFM.Line.VSMLPFModel

/-! # The VSM with a power filter on a dynamic line: the family

Part `Family` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`. Sections: the
family.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `Requirement` — Static requirements on VSM + power-filter models on the line.
* `Model.Routh` — The quintic Routh–Hurwitz conditions `Δ₁, …, Δ₅ > 0` at the operating point.
* `Model.RouthViolation` — Their strict violation: a negative coefficient or a negative Hurwitz
  determinant `Δ₂`, `Δ₃`, `Δ₄`.
* `Meets` — Satisfaction of a requirement by a model.
* `translate` — The translation of the sentences: the local ones into balance, physical parameters
  and the Routh conditions; instability into balance, physical parameters and a strict violation;
  passivity into nothing; every other sentence into the whole, inconsistent, language.
* `family` — The VSM + power-filter-on-line family.
* `family_isAutonomous` — `family.IsAutonomous Model.field`
* `mem_den_locallyExponentiallyStable` — Balance, physical parameters and the quintic Routh
  conditions place a model in local exponential stability (the Jacobian at the operating point is
  Hurwitz, `Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic`).
* `mem_den_unstable` — Balance, physical parameters and a strict quintic Routh violation place a
  model in instability (a characteristic root in the open right half plane).
* `realize_univ` — The whole requirement language is inconsistent: the quintic Routh conditions
  exclude their strict violation (`Criteria.not_quinticRouthViolation_of_quinticRouth`).
* `chain_le_semantics` — Every translation of the VSM + power-filter-on-line family is sound: the
  quintic Routh conditions prove the local sentences, a strict violation proves instability, and
  passivity holds without requirement.
* `exactUnder_locallyExponentiallyStable` — Within physical parameters the local exponential
  translation is exact: local exponential stability of the operating point forces an equilibrium (a
  balanced angle) whose Jacobian is Hurwitz, i.e. meets the quintic Routh conditions (converse
  linearization).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Family and connection conclusions.
* `family` is defined here, with its requirements, translation and soundness listed above; the
  connection conclusions on it are stated in the header of
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSMLPF

variable (g : VSMLPF)
/-! ## The family -/

/-- Static requirements on VSM + power-filter models on the line. -/
inductive Requirement
  /-- Power balance at the selected angle: `P(δ*) = P_ref`. -/
  | balanced
  /-- Physical network (`Network.Physical`), positive inertia, damping and filter bandwidth. -/
  | physical
  /-- The quintic Routh–Hurwitz conditions of the monic characteristic polynomial at the
  operating point. -/
  | routh
  /-- A strict violation of a quintic Routh–Hurwitz sign condition. -/
  | destabilizing

/-- The quintic Routh–Hurwitz conditions `Δ₁, …, Δ₅ > 0` at the operating point. -/
def Model.Routh (m : Model) : Prop :=
  Criteria.QuinticRouth m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q) (m.g.coeff0 m.Q)

/-- Their strict violation: a negative coefficient or a negative Hurwitz determinant
`Δ₂`, `Δ₃`, `Δ₄`. -/
def Model.RouthViolation (m : Model) : Prop :=
  Criteria.QuinticRouthViolation m.g.coeff4 m.g.coeff3 (m.g.coeff2 m.Q) (m.g.coeff1 m.Q)
    (m.g.coeff0 m.Q)

/-- Satisfaction of a requirement by a model. -/
def Meets (m : Model) : Requirement → Prop
  | .balanced => m.g.qssPower m.δ = m.g.Pref
  | .physical => m.g.Physical ∧ 0 < m.g.M ∧ 0 < m.g.D ∧ 0 < m.g.ωc
  | .routh => m.Routh
  | .destabilizing => m.RouthViolation

/-- The translation of the sentences: the local ones into balance, physical parameters and the
Routh conditions; instability into balance, physical parameters and a strict violation;
passivity into nothing; every other sentence into the whole, inconsistent, language. -/
abbrev translate : Sentence → Set Requirement :=
  Spectral.localTable {.balanced, .physical, .routh} {.balanced, .physical, .routh}
    {.balanced, .physical, .destabilizing} ∅

/-- The VSM + power-filter-on-line family. -/
def family : Family Model Requirement 5 0 :=
  ⟨fun m => Port.System.autonomous m.field, Meets, translate⟩

@[tmio M, powerlib_domain] theorem family_isAutonomous : family.IsAutonomous Model.field :=
  fun _ => rfl

@[tmio TM, powerlib_domain] private theorem mem_den_flow_iff {m : Model} {P : Flow.Property} :
    m ∈ family.den (.flow P) ↔ P.holds m.g.field m.point :=
  Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.g.field) (pt := Model.point)
    family_isAutonomous

@[tmio M, powerlib_domain] private theorem equilibrium_of {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) : m.g.field m.point = 0 :=
  (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mpr hb

/-- Balance, physical parameters and the quintic Routh conditions place a model in local
exponential stability (the Jacobian at the operating point is Hurwitz,
`Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyExponentiallyStable (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hr : m.Routh) :
    connection% (m ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold TMIO.Statement
  rw [mem_den_flow_iff]
  exact hurwitz_linearization_locally_exponentially_stable m.jac m.g.contDiff_field
    (equilibrium_of hp hb) m.fderiv_point
    ((Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic _
      m.det_characteristicMatrix).mpr hr)

/-- Balance, physical parameters and a strict quintic Routh violation place a model in
instability (a characteristic root in the open right half plane). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable (m : Model) (hp : Meets m .physical)
    (hb : Meets m .balanced) (hv : m.RouthViolation) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [mem_den_flow_iff]
  exact unstable_of_exists_complex_eigenvalue_re_pos m.jac m.g.contDiff_field
    (equilibrium_of hp hb) m.fderiv_point
    (Criteria.exists_eigenvalue_re_pos_of_det_characteristicMatrix_quintic_violation _
      m.det_characteristicMatrix hv)

/-- The whole requirement language is inconsistent: the quintic Routh conditions exclude their
strict violation (`Criteria.not_quinticRouthViolation_of_quinticRouth`). -/
@[tmio M, powerlib_domain] theorem realize_univ :
    connection% (TMIO.realize Meets Set.univ = ∅) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.realize_univ_eq_empty_of_forall fun m h =>
    Criteria.not_quinticRouthViolation_of_quinticRouth (h .routh) (h .destabilizing)

/-- Every translation of the VSM + power-filter-on-line family is sound: the quintic Routh
conditions prove the local sentences, a strict violation proves instability, and passivity holds
without requirement. -/
@[tmio TM, powerlib_domain] theorem chain_le_semantics :
    connection% (∀ P, family.chain P ≤ family.semantics P) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.chain_le_semantics_of_localTable_same (fun _ => rfl) realize_univ
    (fun m hm => ?_) (fun m hm => ?_) family_isAutonomous.den_passive
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_locallyExponentiallyStable m (hm .physical (by simp))
      (hm .balanced (by simp)) (hm .routh (by simp))
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_unstable m (hm .physical (by simp)) (hm .balanced (by simp))
      (hm .destabilizing (by simp))

/-- Within physical parameters the local exponential translation is exact: local exponential
stability of the operating point forces an equilibrium (a balanced angle) whose Jacobian is
Hurwitz, i.e. meets the quintic Routh conditions (converse linearization). -/
@[tmio TM, powerlib_domain] theorem exactUnder_locallyExponentiallyStable :
    connection% (family.ExactUnder {.physical} (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.exactUnder_les_of_jacobian (fun m P => mem_den_flow_iff) {.physical}
    Model.jac (fun m _ hm => ?_) (fun m _ => m.g.contDiff_field) (fun m _ => m.fderiv_point)
    fun m hI heq hH => ?_
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_locallyExponentiallyStable m
      (hm .physical (by simp [family, translate, Spectral.table]))
      (hm .balanced (by simp [family, translate, Spectral.table]))
      (hm .routh (by simp [family, translate, Spectral.table]))
  have hp : Meets m .physical := (TMIO.mem_realize _ _ _).mp hI .physical rfl
  have hb : Meets m .balanced :=
    (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mp heq
  have hr : m.Routh :=
    (Criteria.isHurwitz_iff_of_det_characteristicMatrix_quintic _ m.det_characteristicMatrix).mp hH
  rw [(connection_proof% TMIO.mem_realize)]
  rintro q (rfl | rfl | rfl)
  · exact hb
  · exact hp
  · exact hr

end VSMLPF

end powerlib.GFM.Line
