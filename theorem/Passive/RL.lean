import theorem.TMIO.ClaimElab
import theorem.Linear.Family
import theorem.Linear.Realization
import theorem.Port.Linear
import theorem.generated.Conversion
import theorem.Passive.Series
import theorem.SpecialFunctions.Elementary

/-! # The RL branch

Two representations — impedance parameters `(R, L)` and state-space parameters
`(a, b) = (R / L, 1 / L)` — are related by the Agda-generated conversion, an equivalence. The
plant map sends the state-space parameters to `i' = -a i + b v`; the family reads every branch as
the port system of its plant, so every sentence denotes the single semantics pulled back.

Model boundary.
* One series resistor–inductor branch driven by its terminal voltage, in continuous time:
  `L i' = v - R i`.
* State: the branch current `i` (one state, stationary frame, no dq transformation). Port: input
  voltage `v`, output current `i`.
* Inductance `L > 0`; resistance `R` real, of either sign.
* No controller, PLL, PWM, delay, switching or discretization.

Source: scaffold `theorem/Passive/Conversion.agda` (impedance parameters ↔ state-space parameters),
its generated conversion `theorem/generated/Conversion.lean`; the linear family laws
(`theorem/Linear/Family.lean`), KYP certificates (`theorem/Port/Linear.lean`) and realization
theory (`theorem/Linear/Realization.lean`).

Results.
* Representations: `reciprocal` on `SpecialFunctions.Positive` (`reciprocal_involutive`,
  `scale_cancel`),
  `Impedance`, `StateSpace`, `toImpedance` and `toStateSpace` (the generated conversion),
  `state_roundtrip`, `impedance_roundtrip`, `modelEquiv`, `toStateSpace_decay`,
  `toStateSpace_inputGain`.
* The plant: `StateSpace.plant`, `Impedance.plant`, `plant_toImpedance`, `plant_A`,
  `isHurwitz_plant_iff` (static: `−R/L` is Hurwitz exactly when the resistance is positive) and
  its family reading `isHurwitz_iff`.
* Certificates: `synthesize` (the closed-form Lyapunov certificate `P = L / (2 R)` for a positive
  resistance), `kyp` (the physical energy `L i² / 2` for a nonnegative resistance),
  `Impedance.energy_pos`.
* Frequency domain: `transfer_eq` (the admittance `1 / (R + L s)`), `minimal` (no hidden mode).
* Static evidence: `field_hold`, `supply_hold` (a constant current `c` held by the terminal
  voltage `R c` draws the power `R c²`), `family_isLinear`.

Family and connection conclusions.
* `Passive.RL.family : Family Impedance Requirement 1 1`: every branch read as the port system
  of its plant. Requirements: positive, nonnegative or negative resistance, lossless, a decay rate
  at least `a`, and bounds on the resistance and inductance. Lyapunov stability and passivity
  translate into a nonnegative resistance, the attractive sentences and sampled contraction into a
  positive one, instability into a negative one, conservation into a lossless branch, decay at
  `a` into `a ≤ R / L`.
* The family is faithful: its translation chain is its semantics connection
  (`chain_eq_semantics`). Every sentence — the stability sentences, decay at a rate, sampled
  contraction, conservation and passivity — is carved out exactly by a condition on the
  resistance and the time constant.
-/

noncomputable section

namespace powerlib.Passive.RL

open Matrix LinearSystems TMIO
open powerlib.SpecialFunctions (Positive)

/-- The reciprocal of a positive real. -/
def reciprocal (x : Positive) : Positive := ⟨x.val⁻¹, inv_pos.mpr x.property⟩

@[tmio T, simp, powerlib_foundation] theorem reciprocal_involutive (x : Positive) :
    reciprocal (reciprocal x) = x := by
  apply Subtype.ext
  simp [reciprocal]

@[tmio T, simp, powerlib_foundation] theorem scale_cancel (x : ℝ) (y : Positive) :
    (x * (reciprocal y).val) * y.val = x := by
  dsimp [reciprocal]
  field_simp [ne_of_gt y.property]

/-- Impedance parameters `Z(s) = R + L s`: the RL branch `Passive.SeriesRLC` with a positive
inductance.
-/
@[ext] structure Impedance where
  /-- The branch. -/
  branch : Passive.SeriesRLC
  /-- A physical branch has a positive inductance. -/
  inductance_pos : 0 < branch.L
  /-- The branch has no series capacitor. -/
  branch_noCap : branch.S = 0

/-- The resistance `R` of the branch. -/
def Impedance.resistance (m : Impedance) : ℝ := m.branch.R

/-- The inductance `L` of the branch, positive. -/
def Impedance.inductance (m : Impedance) : Positive := ⟨m.branch.L, m.inductance_pos⟩

/-- The branch with resistance `R` and positive inductance `L`. -/
def Impedance.ofParams (R : ℝ) (L : Positive) : Impedance := ⟨⟨R, L.val, 0⟩, L.property, rfl⟩

@[tmio M, simp, powerlib_domain] theorem Impedance.resistance_ofParams (R : ℝ) (L : Positive) :
    (Impedance.ofParams R L).resistance = R := rfl

@[tmio M, simp, powerlib_domain] theorem Impedance.inductance_ofParams (R : ℝ) (L : Positive) :
    (Impedance.ofParams R L).inductance = L := rfl

/-- State-space parameters of `i' = -a i + b v`. -/
@[ext] structure StateSpace where
  decay : ℝ
  inputGain : Positive

/-- The Agda-generated conversion, from state-space to impedance parameters. -/
def toImpedance (m : StateSpace) : Impedance :=
  let y := generated.convert (fun a (b : Positive) => a * b.val) reciprocal (m.decay, m.inputGain)
  Impedance.ofParams y.1 y.2

/-- The same generated conversion, from impedance to state-space parameters. -/
def toStateSpace (m : Impedance) : StateSpace :=
  let y := generated.convert (fun a (b : Positive) => a * b.val) reciprocal
    (m.resistance, m.inductance)
  ⟨y.1, y.2⟩

@[tmio M, simp, powerlib_domain] theorem state_roundtrip (m : StateSpace) :
    toStateSpace (toImpedance m) = m := by
  apply StateSpace.ext
  · exact (by simpa [toStateSpace, toImpedance, generated.convert, reciprocal, Impedance.ofParams,
      Impedance.resistance, Impedance.inductance] using scale_cancel m.decay m.inputGain)
  · exact reciprocal_involutive m.inputGain

@[tmio M, simp, powerlib_domain] theorem impedance_roundtrip (m : Impedance) :
    toImpedance (toStateSpace m) = m := by
  apply Impedance.ext
  apply Passive.SeriesRLC.ext
  · exact (by simpa [toStateSpace, toImpedance, generated.convert, reciprocal, Impedance.ofParams,
      Impedance.resistance, Impedance.inductance] using scale_cancel m.resistance m.inductance)
  · exact congrArg Subtype.val (reciprocal_involutive m.inductance)
  · exact m.branch_noCap.symm

/-- The two representations are equivalent. -/
def modelEquiv : StateSpace ≃ Impedance where
  toFun := toImpedance
  invFun := toStateSpace
  left_inv := state_roundtrip
  right_inv := impedance_roundtrip

@[tmio M, simp, powerlib_domain] theorem toStateSpace_decay (m : Impedance) :
    (toStateSpace m).decay = m.resistance / m.inductance.val := by
  simp [toStateSpace, generated.convert, reciprocal, div_eq_mul_inv]

@[tmio M, simp, powerlib_domain] theorem toStateSpace_inputGain (m : Impedance) :
    (toStateSpace m).inputGain.val = (m.inductance.val)⁻¹ := by
  simp [toStateSpace, generated.convert, reciprocal]

/-! ## The plant map -/

/-- The plant `i' = -a i + b v`, `y = i`. -/
def StateSpace.plant (m : StateSpace) : Linear.Plant 1 1 :=
  ⟨!![-m.decay], !![m.inputGain.val], !![1], 0⟩

/-- The plant of the impedance representation, through the conversion. -/
def Impedance.plant (m : Impedance) : Linear.Plant 1 1 := (toStateSpace m).plant

/-- Both representations have the same plant. -/
@[tmio M, simp, powerlib_domain] theorem plant_toImpedance (m : StateSpace) :
    (toImpedance m).plant = m.plant := by
  simp [Impedance.plant]

/-- Engineering requirements on the RL parameters. -/
inductive Requirement
  | positiveResistance
  | nonnegativeResistance
  | negativeResistance
  | lossless
  | decayRateAtLeast (a : ℝ)
  | resistanceAtLeast (r : ℝ)
  | resistanceAtMost (r : ℝ)
  | inductanceAtLeast (l : ℝ)
  | inductanceAtMost (l : ℝ)

/-- Satisfaction of a requirement by a complete RL model. -/
def Meets (m : Impedance) : Requirement → Prop
  | .positiveResistance => 0 < m.resistance
  | .nonnegativeResistance => 0 ≤ m.resistance
  | .negativeResistance => m.resistance < 0
  | .lossless => m.resistance = 0
  | .decayRateAtLeast a => a ≤ m.resistance / m.inductance.val
  | .resistanceAtLeast r => r ≤ m.resistance
  | .resistanceAtMost r => m.resistance ≤ r
  | .inductanceAtLeast l => l ≤ m.inductance.val
  | .inductanceAtMost l => m.inductance.val ≤ l

/-- The translation of the sentences into requirements. -/
def translate : Sentence → Set Requirement
  | .flow .lyapunovStable => {.nonnegativeResistance}
  | .flow .unstable => {.negativeResistance}
  | .flow (.decay a) => {.decayRateAtLeast a}
  | .flow .conservative => {.lossless}
  | .flow _ => {.positiveResistance}
  | .passive => {.nonnegativeResistance}
  | .envelope _ => ∅

/-- The RL family: every branch read as the port system of its plant, the requirement language
and the translation table. -/
def family : Family Impedance Requirement 1 1 := ⟨fun m => m.plant.system, Meets, translate⟩

@[tmio M, powerlib_domain] theorem family_isLinear : family.IsLinear Impedance.plant := fun _ => rfl

/-- The RL state matrix `−R/L` is Hurwitz exactly when the resistance is positive (static). -/
@[tmio TM, powerlib_domain] theorem isHurwitz_plant_iff (m : Impedance) :
    IsHurwitz m.plant.A ↔ 0 < m.resistance := by
  simp only [Impedance.plant, StateSpace.plant, toStateSpace_decay]
  rw [Linear.isHurwitz_one_iff, neg_lt_zero]
  exact Passive.SeriesRLC.decay_pos_iff m.inductance_pos

/-- The RL plant is Hurwitz exactly when the resistance is positive. -/
@[tmio TM, simp high, powerlib_domain] theorem isHurwitz_iff (m : Impedance) :
    connection% (m ∈ family.den (.flow .globallyExponentiallyStable) ↔ 0 < m.resistance) := by
  unfold TMIO.Statement
  rw [(connection_proof% family_isLinear.mem_den_hurwitz (P := .globallyExponentiallyStable) (Or.inl trivial))]
  exact isHurwitz_plant_iff m

/-! ## Certificates -/

/-- Synthesis: the closed-form Lyapunov certificate `P = L / (2 R)` for a positive resistance. -/
def synthesize (m : Impedance) (hR : 0 < m.resistance) : Linear.Certificate m.plant.A where
  P := !![1 / (2 * (toStateSpace m).decay)]
  symmetric := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  positive x hx := by
    have ha : 0 < (toStateSpace m).decay := by
      rw [toStateSpace_decay]
      exact div_pos hR m.inductance.property
    have h0 : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      exact h
    have hc : 0 < 1 / (2 * (toStateSpace m).decay) := by positivity
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith [mul_pos hc (mul_self_pos.mpr h0)]
  lyapunov := by
    have hL : m.inductance.val ≠ 0 := m.inductance.property.ne'
    have hR' : m.resistance ≠ 0 := hR.ne'
    ext i j
    fin_cases i
    fin_cases j
    simp [Impedance.plant, StateSpace.plant, Matrix.mul_apply]
    field_simp
    ring

/-- The physical energy `L i² / 2` is a KYP certificate for a nonnegative resistance. -/
def kyp (m : Impedance) (hR : 0 ≤ m.resistance) : Linear.KYP m.plant where
  P := !![m.inductance.val]
  symmetric := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  nonneg x := by
    simp [dotProduct, Matrix.mulVec]
    nlinarith [mul_nonneg m.inductance.property.le (mul_self_nonneg (x 0))]
  dissipation x := by
    have hL := m.inductance.property
    simp [Impedance.plant, StateSpace.plant, dotProduct, Matrix.mulVec, Matrix.mul_apply]
    field_simp
    nlinarith [mul_self_nonneg (x 0)]
  output := by
    have hL := m.inductance.property
    ext i j
    fin_cases i
    fin_cases j
    simp [Impedance.plant, StateSpace.plant, Matrix.mul_apply]
    field_simp
  feedthrough u := by simp [Impedance.plant, StateSpace.plant]

/-! ## The frequency domain -/

/-- The transfer function from terminal voltage to branch current is the admittance
`1 / (R + L s)`, at every complex frequency (both sides vanish at the pole). -/
@[tmio M, powerlib_domain] theorem transfer_eq (m : Impedance) (s : ℂ) :
    Linear.transfer m.plant s = !![((m.resistance : ℂ) + m.inductance.val * s)⁻¹] := by
  have hL : (m.inductance.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.inductance.property.ne'
  ext i j
  fin_cases i
  fin_cases j
  simp [Linear.transfer, Linear.characteristicMatrix, Impedance.plant, StateSpace.plant,
    Ring.inverse_eq_inv', Matrix.mul_apply]
  rw [show (m.resistance : ℂ) + m.inductance.val * s =
      m.inductance.val * (s + m.resistance / m.inductance.val) by field_simp; ring, mul_inv]
  ring

/-- The branch has no hidden mode. -/
@[tmio M, powerlib_domain] theorem minimal (m : Impedance) : m.plant.Minimal := by
  have hL : (m.inductance.val : ℝ) ≠ 0 := m.inductance.property.ne'
  refine ⟨fun x => ⟨fun _ _ => x 0 / (toStateSpace m).inputGain.val, ?_⟩, fun x hx => ?_⟩
  · funext i
    fin_cases i
    simp [Impedance.plant, StateSpace.plant, dotProduct]
    field_simp
  · have h0 := congrFun (hx 0) 0
    funext i
    fin_cases i
    simpa [Impedance.plant, StateSpace.plant, Matrix.mulVec, dotProduct] using h0

/-! ## Requirements and the faithful family -/

@[tmio M, powerlib_domain] theorem plant_A (m : Impedance) :
    m.plant.A = !![-(m.resistance / m.inductance.val)] := by
  simp [Impedance.plant, StateSpace.plant, toStateSpace_decay]

/-- The storage `xᵀ P x = L x₀²` of the KYP certificate is twice the branch energy, hence positive on
every nonzero current (`Passive.SeriesRLC.inductorEnergy_pos`). -/
@[tmio M, powerlib_domain] theorem Impedance.energy_pos (m : Impedance) (hR : 0 ≤ m.resistance)
    (x : Fin 1 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ ((kyp m hR).P *ᵥ x) := by
  have h0 : x 0 ≠ 0 := by
    intro h
    apply hx
    funext i
    fin_cases i
    exact h
  have hE := Passive.SeriesRLC.inductorEnergy_pos m.inductance_pos h0
  simp only [Passive.SeriesRLC.inductorEnergy] at hE
  simp [kyp, dotProduct, Matrix.mulVec, Impedance.inductance]
  nlinarith

/-- A constant current `c` held by the terminal voltage `R c` draws the power `R c²`. -/
@[tmio M, powerlib_domain] theorem field_hold (m : Impedance) (c : ℝ) :
    m.plant.system.field (WithLp.toLp 2 ![c]) ![m.resistance * c] = 0 := by
  have hL := m.inductance.property.ne'
  ext i
  fin_cases i
  simp [Impedance.plant, StateSpace.plant, Linear.Plant.system, dotProduct, toStateSpace_decay]
  field_simp
  ring

@[tmio M, powerlib_domain] theorem supply_hold (m : Impedance) (c : ℝ) :
    m.plant.system.supply (WithLp.toLp 2 ![c]) ![m.resistance * c] = m.resistance * c ^ 2 := by
  simp [Port.System.supply, Impedance.plant, StateSpace.plant, Linear.Plant.system, dotProduct]
  ring

/-- The RL family is faithful: its translation chain is its semantics connection. Every sentence
is carved out exactly by its requirement — Lyapunov stability and passivity by a nonnegative
resistance, the attractive sentences and sampled contraction by a positive one, instability by a
negative one, conservation by a lossless branch, and decay at the rate `a` by a time constant
`L / R` with `a ≤ R / L`. -/
@[tmio TM, powerlib_domain] theorem chain_eq_semantics :
    connection% (family.chain = family.semantics) := by
  unfold powerlib.TMIO.Statement
  have hLS : ∀ m : Impedance,
      LyapunovStable (affineLinearVectorField m.plant.A 0) 0 ↔ 0 ≤ m.resistance := by
    intro m
    refine ⟨fun h => ?_, fun hR => (kyp m hR).lyapunovStable_of_pos (Impedance.energy_pos m hR)⟩
    by_contra hR
    refine Linear.unstable_of_eigenvalue 0 (μ := ((-(toStateSpace m).decay : ℝ) : ℂ))
      (v := fun _ => 1) (by simp [funext_iff]) ?_ ?_ h
    · funext i
      fin_cases i
      simp [Impedance.plant, StateSpace.plant, Matrix.mulVec, dotProduct]
    · simp only [Complex.ofReal_re, toStateSpace_decay, neg_pos]
      exact div_neg_of_neg_of_pos (not_le.mp hR) m.inductance.property
  have hhur : ∀ {P : Flow.Property}, P.Attractive ∨ P = .contractive → ∀ m : Impedance,
      P.holds (affineLinearVectorField m.plant.A 0) 0 ↔ 0 < m.resistance := by
    intro P hP m
    rw [← (connection_proof% family_isLinear.mem_den_flow), family_isLinear.den_hurwitz hP, Set.mem_ofPred_eq,
      isHurwitz_plant_iff]
  refine Family.chain_eq_semantics_iff.mpr fun s => ?_
  ext m
  rw [(connection_proof% Family.mem_den), (connection_proof% mem_realize)]
  change (∀ q ∈ translate s, Meets m q) ↔ s.holds (.continuous m.plant.system)
  rcases s with P | _ | E
  · rw [Sentence.holds_flow, Linear.Plant.system_zeroInput]
    cases P
    case lyapunovStable => simpa [translate, Meets, Flow.Property.holds] using (hLS m).symm
    case unstable =>
      simp only [translate, Set.mem_singleton_iff, forall_eq, Meets, Flow.Property.holds,
        Unstable, hLS, not_le]
    case decay a =>
      simp only [translate, Set.mem_singleton_iff, forall_eq, Meets, Flow.Property.holds]
      rw [plant_A, Linear.decay_scalar_iff]
    case conservative =>
      simp only [translate, Set.mem_singleton_iff, forall_eq, Meets, Flow.Property.holds]
      constructor
      · intro hR
        have hA : m.plant.A = 0 := by
          rw [plant_A, hR, zero_div, neg_zero]
          ext i j
          fin_cases i
          fin_cases j
          rfl
        refine Linear.conservative_of_quadratic (P := 1) (by simp) (fun v hv => ?_) (by simp [hA])
        have h0 : v 0 ≠ 0 := by
          intro h
          apply hv
          funext i
          fin_cases i
          exact h
        simpa [dotProduct] using mul_self_pos.mpr h0
      · intro h
        have hnn := (hLS m).mp h.lyapunovStable
        have hnh := family_isLinear.not_isHurwitz_of_mem_den_conservative one_pos
          (family_isLinear.mem_den_flow.mpr h)
        change m ∉ family.den (.flow .globallyExponentiallyStable) at hnh
        rw [family_isLinear.den_hurwitz (P := .globallyExponentiallyStable) (Or.inl trivial),
          Set.mem_ofPred_eq, isHurwitz_plant_iff] at hnh
        exact le_antisymm (not_lt.mp hnh) hnn
    case locallyAsymptoticallyStable =>
      simpa [translate, Meets] using
        (hhur (P := .locallyAsymptoticallyStable) (Or.inl trivial) m).symm
    case locallyExponentiallyStable =>
      simpa [translate, Meets] using
        (hhur (P := .locallyExponentiallyStable) (Or.inl trivial) m).symm
    case globallyAsymptoticallyStable =>
      simpa [translate, Meets] using
        (hhur (P := .globallyAsymptoticallyStable) (Or.inl trivial) m).symm
    case globallyExponentiallyStable =>
      simpa [translate, Meets] using
        (hhur (P := .globallyExponentiallyStable) (Or.inl trivial) m).symm
    case contractive =>
      simpa [translate, Meets] using (hhur (P := .contractive) (Or.inr rfl) m).symm
  · simp only [translate, Set.mem_singleton_iff, forall_eq, Meets, Sentence.holds_passive]
    constructor
    · intro hR
      exact ⟨_, (kyp m hR).passiveWith⟩
    · intro h
      by_contra hR
      exact m.plant.system.not_passive_of_equilibrium (field_hold m 1)
        (by rw [supply_hold]; linarith [not_le.mp hR]) h
  · exact iff_of_true (fun q hq => (Set.notMem_empty q hq).elim) trivial

end powerlib.Passive.RL
