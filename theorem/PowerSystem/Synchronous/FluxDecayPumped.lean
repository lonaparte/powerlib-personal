import theorem.PowerSystem.Synchronous.FluxDecayThirdOrder
import theorem.PowerSystem.Synchronous.FluxDecay
import theorem.Periodic.FloquetFamily
import theorem.Dynamics.Lyapunov
import theorem.Dynamics.Thresholds

/-! # The pumped flux-decay machine as a model family: its Floquet verdicts as sentences

The linearized one-axis (flux-decay) machine of Heffron–Phillips,
`Δδ̇ = ω₀Δω`, `2HΔω̇ = −K₁Δδ − K₂ΔE'_q − DΔω`, `T'_{d0}K₃ΔĖ'_q = −ΔE'_q − K₃K₄Δδ`
(`FluxDecayParametric.Params.stateMatrix`), with its synchronizing coefficient pumped,
`K₁(t) = K₁ + κ cos Ωt` (`Model.machine`; for `K₁ ≠ 0` the relative modulation
`FluxDecayParametric.Params.pumped`, `Model.machine_eq_pumped`), as a model family
(`FluxDecayPumped.family`): every machine is read through its Floquet semantics, the map of its
monodromy matrix `Φ(2π/Ω, 0)` with step length the pump period (`Periodic.floquetFamily`,
`theorem/Periodic/FloquetFamily.lean`), the stroboscopic reading of the switched and the sampled
families. Its requirements are Schur stability of the monodromy matrix and a Floquet multiplier
outside the unit circle; every translation is sound, and the attractive sentences are translated
exactly (`den_attractive`: they denote the Schur members); Lyapunov stability is not
(`not_exact_lyapunovStable`: multipliers on the unit circle). The state matrix is continuous and
`2π/Ω`-periodic, so a Schur monodromy matrix gives uniform exponential decay of the transition
matrix of the continuous-time machine (`transition_decay_of_schurStable`), and its average over a
period is the state matrix of the unpumped machine (`Model.average_stateMatrix`: the unpumped
machine is the averaged machine).

* The verdicts of the parametric families as sentences. The three distinguished limits of
  `FluxDecayParametric.Weak`, `FluxDecayParametric.Driven` and `FluxDecayConverse.Converse` at
  `ε` are members (`weakPumped`, `drivenPumped`, `conversePumped`: the unpumped machine
  `params ε`, pump amplitude `(2H/ω₀)ν²εη̂`, pump frequency `2ν`; `weakPumped_machine`, …: their
  machines are the families' machines `machine ε t`). With positive first-order damping
  (`D̂ > 0`, resp. `s' > 0`) the first-, second- and third-order verdicts decide the attractive
  sentences completely for all small `ε > 0` (`weak_mem_den_iff`, `driven_mem_den_iff`,
  `converse_mem_den_iff`): a member satisfies them exactly below the first-order threshold, or on
  it with `fieldMixed ≥ 0` (`Weak`), resp. with `d' < 0`, or `d' = 0` and
  `48κν²τ³ < 7s'(1 + 9ν²τ²)` (`Driven`, `Converse`; the point where this third-order quantity
  vanishes as well is excluded). On the other side it is unstable (`weak_mem_den_unstable`,
  `driven_mem_den_unstable`, `converse_mem_den_unstable`; strictly above the threshold for every
  damping).
* Pumped, unpumped and frozen (two families). Without pump (`κ = 0`) the monodromy matrix is the
  exact sampling `e^{(2π/Ω)A}` of the unpumped plant, so a machine satisfies every sentence exactly
  when its unpumped machine does in `Synchronous.FluxDecay.family` (`mem_den_iff_unpumped`, through
  `Periodic.floquetFamily_system_eq_sampled` and `LTI.sampled_reading`). At `ε = 0` the members
  have no pump and read as the frozen machines `Synchronous.FluxDecay.weakModel`, … at `ε = 0`
  (`weakPumped_zero_mem_den_iff`, …), on the stability boundary (`weakPumped_zero_not_mem_den`,
  …: the multipliers `−1, −1` of the undamped swing pair; the weak-coupling member is Lyapunov
  stable there, `weakModel_zero_mem_den_lyapunovStable`, `weakPumped_zero_mem_den_lyapunovStable`).
  For small `ε > 0` the frozen machines,
  uniformly in time, satisfy the attractive sentences of `Synchronous.FluxDecay.family` exactly
  when the first-order damping is positive (`weak_frozen_mem_den_iff`, `driven_frozen_mem_den_iff`,
  `converse_frozen_mem_den_iff`: the Routh quantity is `ε(c₁ + O(ε))` uniformly in `t`, with
  `c₁ = 2H(1 + ν²τ²)D̂`, resp. `8H²(1 + ν²τ²)s'`), as do the unpumped (averaged) machines
  (`Synchronous.FluxDecay.weakUnpumped_mem_den_iff`, …). So with positive first-order damping the
  pumped verdict agrees with the averaged and with every frozen verdict exactly on the stable side
  of the 2:1 threshold (`weak_agrees_iff`, `driven_agrees_iff`, `converse_agrees_iff`), and on its
  unstable side the small-signal verdicts are attractive while the pumped machine is unstable
  (`weak_tongue`, `driven_tongue`, `converse_tongue`): the small-signal analysis of the frozen or
  averaged machine misses exactly the closed tongue minus its stable boundary points.

Model boundary.
* One synchronous machine, the linearized one-axis model at an operating point in the state
  `(Δδ, Δω, ΔE'_q)` (rotor angle in rad, per-unit speed deviation, transient q-axis voltage), in
  this order; continuous time, linear, periodic: constant field voltage and mechanical torque (no
  AVR, exciter or PSS, no damper windings, no stator transients, no saturation, no network or
  multi-machine dynamics); `K₂, K₃, K₄, H, D, T'_{d0}, ω₀` constant, `K₁` pumped by a prescribed
  external cosine modulation of the operating point of amplitude `κ` and frequency `Ω > 0`
  (`Model`: `H, ω₀, K₃, T'_{d0} > 0`).
* The behaviour read is that of the stroboscopic map `x(kT) ↦ x((k + 1)T)`, `T = 2π/Ω`, from the
  pump phase `0`: discrete time, step length `T`, no ports; between the sampling instants only the
  uniform transition bound of `transition_decay_of_schurStable` is stated.
* The verdict theorems concern the distinguished limits of the data models (damping, detuning,
  depth and the weak couplings of order `ε`), for all sufficiently small `ε > 0`, with
  `H, ω₀, K₃, T'_{d0}, ν > 0`; the frozen machine at time `t` is the flux-decay machine with the
  pump frozen at its value at `t`, the unpumped (averaged) machine the one without pump. Not
  covered here: negative first-order damping, the doubly degenerate boundary points of `Driven`
  and `Converse` and zero first-order damping (all in
  `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean`), and the nonlinear pumped machine
  (at no load, pumped through the field voltage, in
  `theorem/PowerSystem/Synchronous/OneAxisFieldPumped.lean`).

Source: Agda scaffold `theorem/PowerSystem/Synchronous/FluxDecayPumped.agda` (the two families,
exact sampling without pump, the obligations Lean proves and the agreement and tongue it
derives); W. G. Heffron, R. A. Phillips, AIEE Trans. PAS-71 (1952); F. P. deMello, C. Concordia,
"Concepts of synchronous machine stability as affected by excitation control", IEEE Trans. PAS-88
(1969); P. Kundur, *Power System Stability and Control* (1994) §12.3; the parametric verdicts of
`theorem/PowerSystem/Synchronous/FluxDecayParametric.lean`,
`theorem/PowerSystem/Synchronous/FluxDecayConverse.lean`,
`theorem/PowerSystem/Synchronous/FluxDecayThirdOrder.lean`; the open item of
`theorem/PowerSystem/Synchronous/FluxDecay.lean` (its family reads every model as a linear plant,
so between its models only Hurwitz sentences are transferred).

Results.
* `Model`, `Model.machine`, `Model.stateMatrix`, `Model.period`, `Model.monodromy`,
  `Model.unpumped`; `Model.period_pos`, `Model.machine_eq_pumped`, `Model.stateMatrix_periodic`,
  `Model.continuous_stateMatrix`, `Model.stateMatrix_of_unpumped`, `Model.average_stateMatrix`
  (static evidence).
* `transition_decay_of_schurStable` — Floquet: a Schur monodromy matrix bounds the transition
  matrix by `K e^{−β(t − s)}`.
* `weakPumped`, `drivenPumped`, `conversePumped`; `weakPumped_machine`, `drivenPumped_machine`,
  `conversePumped_machine`.

Family and connection conclusions.
* `FluxDecayPumped.family : Family Model Spectral.Requirement 3 0` (`Periodic.floquetFamily`):
  `chain_le_semantics` (every translation is sound), `exact_attractive`, `den_attractive`,
  `mem_den_unstable`, `mem_den_iff_of_stateMatrix` (a member with a known periodic state
  matrix); `weakPumped_zero_mem_den_lyapunovStable` and `not_exact_lyapunovStable` (the boundary
  witness: the Lyapunov translation is sound, not exact).
* The parametric verdicts as sentences: `weak_mem_den_iff`, `weak_mem_den_unstable`,
  `driven_mem_den_iff`, `driven_mem_den_unstable`, `converse_mem_den_iff`,
  `converse_mem_den_unstable`.
* The frozen machines (`Synchronous.FluxDecay.family`): `weak_frozen_mem_den_iff`,
  `driven_frozen_mem_den_iff`, `converse_frozen_mem_den_iff`;
  `weakModel_zero_mem_den_lyapunovStable`.
* Two families: `mem_den_iff_unpumped` (exact, every sentence, without pump);
  `weakPumped_zero_mem_den_iff`, `drivenPumped_zero_mem_den_iff`, `conversePumped_zero_mem_den_iff`
  (at `ε = 0`) and `weakPumped_zero_not_mem_den`, `drivenPumped_zero_not_mem_den`,
  `conversePumped_zero_not_mem_den`; `weak_agrees_iff`, `driven_agrees_iff`, `converse_agrees_iff`
  (agreement is the stable side of the threshold); `weak_tongue`, `driven_tongue`,
  `converse_tongue` (the boundary witnesses: the small-signal verdict attractive, the pumped
  machine unstable).
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayPumped

open Matrix LinearSystems TMIO Filter Topology
open scoped Matrix.Norms.Operator
open powerlib.Synchronous.FluxDecayParametric (Params Weak Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecay (coeff2 coeff0 routhQuantity)
open powerlib.Synchronous.FluxDecayThirdOrder (drivenKappa)
open powerlib.Dynamics (exists_forall_of_eventually_nhdsGT_zero)

/-! ## The model -/

/-- A pumped flux-decay machine: the Heffron–Phillips data `p` with the sign conditions
`H, ω₀, K₃, T'_{d0} > 0`, and a pump of the synchronizing coefficient with amplitude `κ` and
frequency `Ω > 0`: `K₁(t) = K₁ + κ cos Ωt`. -/
structure Model where
  /-- The coefficients of the unpumped machine. -/
  p : Params
  /-- The pump amplitude of the synchronizing coefficient. -/
  κ : ℝ
  /-- The pump frequency. -/
  Ω : ℝ
  H_pos : 0 < p.H
  ω₀_pos : 0 < p.ω₀
  K₃_pos : 0 < p.K₃
  Td0_pos : 0 < p.Td0
  Ω_pos : 0 < Ω

namespace Model

variable (x : Model)

/-- The machine at time `t`: `K₁(t) = K₁ + κ cos Ωt`, every other coefficient constant. -/
def machine (t : ℝ) : Params := { x.p with K₁ := x.p.K₁ + x.κ * Real.cos (x.Ω * t) }

/-- The periodic state matrix `A(t)` in the state `(Δδ, Δω, ΔE'_q)`. -/
def stateMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (x.machine t).stateMatrix

/-- The pump period `2π/Ω`. -/
def period : ℝ := 2 * Real.pi / x.Ω

/-- The monodromy matrix `Φ(2π/Ω, 0)` of the periodic state matrix. -/
def monodromy : Matrix (Fin 3) (Fin 3) ℝ := Periodic.monodromy x.stateMatrix x.period 0

/-- The unpumped machine, a member of `Synchronous.FluxDecay.family`. -/
def unpumped : FluxDecay.Model := ⟨x.p, x.H_pos, x.ω₀_pos, x.K₃_pos, x.Td0_pos⟩

@[tmio M, powerlib_domain] theorem period_pos : 0 < x.period := by
  have := x.Ω_pos
  unfold period
  positivity

/-- With `K₁ ≠ 0` the pump is the relative modulation `K₁(1 + η cos Ωt)` of
`FluxDecayParametric.Params.pumped`, `η = κ/K₁`. -/
@[tmio M, powerlib_domain] theorem machine_eq_pumped (h : x.p.K₁ ≠ 0) (t : ℝ) :
    x.machine t = x.p.pumped (x.κ / x.p.K₁) x.Ω t := by
  simp only [machine, Params.pumped]
  congr 1
  field_simp

/-- The state matrix is `2π/Ω`-periodic. -/
@[tmio M, powerlib_domain] theorem stateMatrix_periodic :
    Function.Periodic x.stateMatrix x.period := by
  intro t
  have hΩ := x.Ω_pos.ne'
  have e : x.Ω * (t + x.period) = x.Ω * t + 2 * Real.pi := by
    unfold period
    field_simp
  simp only [stateMatrix, machine, e, Real.cos_add_two_pi]

/-- The state matrix is continuous in time. -/
@[tmio M, powerlib_domain] theorem continuous_stateMatrix : Continuous x.stateMatrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [stateMatrix, machine, Params.stateMatrix] <;> fun_prop

/-- Without pump the state matrix is constant, that of the unpumped machine. -/
@[tmio M, powerlib_domain] theorem stateMatrix_of_unpumped (h : x.κ = 0) :
    x.stateMatrix = fun _ => x.p.stateMatrix := by
  funext t
  simp only [stateMatrix, machine, h, zero_mul, add_zero]

/-- The pump enters the state matrix through one entry: `A(t) = A₀ + cos Ωt · E` with
`E = −(κ/(2H)) e₂e₁ᵀ`, `A₀` the state matrix of the unpumped machine. -/
@[tmio M, powerlib_domain] private theorem stateMatrix_eq (t : ℝ) :
    x.stateMatrix t = x.p.stateMatrix +
      Real.cos (x.Ω * t) • !![0, 0, 0; -(x.κ / (2 * x.p.H)), 0, 0; 0, 0, 0] := by
  have hH : 2 * x.p.H ≠ 0 := by have := x.H_pos; positivity
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [stateMatrix, machine, Params.stateMatrix]
  field_simp
  ring

/-- **The unpumped machine is the averaged machine.** The average of the periodic state matrix
over one pump period, `(Ω/2π)∫₀^{2π/Ω} A(t) dt`, is the state matrix of the unpumped machine: the
cosine pump averages out (the first-order average of `Averaging.fieldAverage`). -/
@[tmio M, powerlib_domain] theorem average_stateMatrix :
    x.period⁻¹ • intervalIntegral x.stateMatrix 0 x.period MeasureTheory.volume =
      x.p.stateMatrix := by
  have hΩ := x.Ω_pos.ne'
  have hT := x.period_pos.ne'
  set E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; -(x.κ / (2 * x.p.H)), 0, 0; 0, 0, 0]
  have h : x.stateMatrix = fun t => x.p.stateMatrix + Real.cos (x.Ω * t) • E :=
    funext x.stateMatrix_eq
  rw [h, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t => Real.cos (x.Ω * t) • E).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hΩ, integral_cos]
  have e : x.Ω * x.period = 2 * Real.pi := by unfold period; field_simp
  rw [e, mul_zero, Real.sin_two_pi, Real.sin_zero, sub_zero, sub_self, smul_zero, zero_smul,
    add_zero, smul_smul, inv_mul_cancel₀ hT, one_smul]

end Model

/-! ## The family -/

/-- The pumped flux-decay family (`Periodic.floquetFamily`): every machine read as the map of its
monodromy matrix with step length the pump period; `stable` a Schur stable monodromy matrix,
`unstable` a Floquet multiplier outside the unit circle. -/
def family : Family Model Spectral.Requirement 3 0 :=
  Periodic.floquetFamily Model.stateMatrix Model.period

/-- Every translation of the pumped family is sound (`Periodic.floquet_chain_le_semantics`). -/
@[tmio TM, powerlib_domain] theorem chain_le_semantics :
    connection% (∀ P, family.chain P ≤ family.semantics P) :=
  Periodic.floquet_chain_le_semantics

/-- The attractive sentences and sampled contraction are translated exactly, into a Schur stable
monodromy matrix (`Periodic.floquet_exact`). -/
@[tmio TM, powerlib_domain] theorem exact_attractive {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (family.Exact (.flow P)) :=
  Periodic.floquet_exact hP

/-- **The attractive sentences of the pumped family.** A pumped machine satisfies an attractive
sentence (or sampled contraction) exactly when every Floquet multiplier lies inside the unit
circle (`Periodic.floquet_den`). -/
@[tmio TM, powerlib_domain] theorem den_attractive {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (family.den (.flow P) = {x : Model | LTI.SchurStable x.monodromy}) :=
  (Periodic.floquet_den hP : (Periodic.floquetFamily Model.stateMatrix Model.period).den (.flow P) =
    {x | LTI.SchurStable (Periodic.monodromy (Model.stateMatrix x) (Model.period x) 0)})

/-- A Floquet multiplier outside the unit circle places a pumped machine in instability
(`Periodic.floquet_mem_den_unstable`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable (x : Model)
    (h : Periodic.FloquetUnstable x.stateMatrix x.period) :
    connection% (x ∈ family.den (.flow .unstable)) :=
  (Periodic.floquet_mem_den_unstable h :
    x ∈ (Periodic.floquetFamily Model.stateMatrix Model.period).den (.flow .unstable))

/-- A Schur stable monodromy matrix gives uniform exponential decay of the transition matrix of
the continuous-time pumped machine, `‖Φ(t, s)‖ ≤ K e^{-β(t - s)}` for all `s ≤ t`
(`Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one`): the stroboscopic reading loses
nothing between the instants `k 2π/Ω`. -/
@[tmio M, powerlib_domain] theorem transition_decay_of_schurStable (x : Model)
    (h : LTI.SchurStable x.monodromy) :
    ∃ K β : ℝ, 0 < β ∧ ∀ s t, s ≤ t →
      ‖Periodic.transition x.stateMatrix t s‖ ≤ K * Real.exp (-(β * (t - s))) :=
  Periodic.uniformlyExponentiallyStable_of_spectralRadius_lt_one x.continuous_stateMatrix
    x.stateMatrix_periodic x.period_pos ((LTI.schurStable_iff_spectralRadius_lt_one _).mp h)

/-! ## Members with a known periodic state matrix -/

/-- **A member with a known periodic state matrix.** A member whose periodic state matrix is `B`
with period `τ` satisfies an attractive sentence (or sampled contraction) exactly when the
monodromy of `B` over `τ` is Schur stable (`den_attractive` read at the member). -/
@[tmio TM, powerlib_domain] theorem mem_den_iff_of_stateMatrix {x : Model}
    {B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ} (hB : ∀ t, x.stateMatrix t = B t)
    (hτ : x.period = τ) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (x ∈ family.den (.flow P) ↔
      x ∈ {_y : Model | LTI.SchurStable (Periodic.monodromy B τ 0)}) := by
  show x ∈ family.den (.flow P) ↔ LTI.SchurStable (Periodic.monodromy B τ 0)
  rw [(connection_proof% den_attractive hP)]
  change LTI.SchurStable (Periodic.monodromy x.stateMatrix x.period 0) ↔ _
  rw [show x.stateMatrix = B from funext hB, hτ]

/-- A member whose periodic state matrix `B` has a Floquet multiplier outside the unit circle is
unstable. -/
@[tmio TM, powerlib_domain] private theorem mem_den_unstable_of_stateMatrix {x : Model}
    {B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ} (hB : ∀ t, x.stateMatrix t = B t)
    (hτ : x.period = τ) (h : Periodic.FloquetUnstable B τ) :
    x ∈ family.den (.flow .unstable) := by
  refine (connection_proof% mem_den_unstable x ?_)
  rw [show x.stateMatrix = B from funext hB, hτ]
  exact h

/-- Such a member satisfies no attractive sentence. -/
@[tmio TM, powerlib_domain] private theorem not_mem_den_of_stateMatrix {x : Model}
    {B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ} (hB : ∀ t, x.stateMatrix t = B t)
    (hτ : x.period = τ) (h : Periodic.FloquetUnstable B τ) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    x ∉ family.den (.flow P) := by
  rw [(connection_proof% mem_den_iff_of_stateMatrix hB hτ hP)]
  exact Periodic.not_schurStable_of_floquetUnstable h

/-- Eventual stability on a static condition and eventual instability off it give, for all small
`ε > 0`, membership exactly on the condition. -/
@[tmio T, powerlib_foundation] private theorem exists_iff_of_eventually {Q : ℝ → Prop}
    {C : Prop} (hs : C → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) (hu : ¬ C → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Q ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → (Q ε ↔ C) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Q ε ↔ C) := by
    by_cases hC : C
    · filter_upwards [hs hC] with ε hε using iff_of_true hε hC
    · filter_upwards [hu hC] with ε hε using iff_of_false hε hC
  obtain ⟨ε₀, hε₀, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  exact ⟨ε₀, hε₀, fun ε hε hlt => h ⟨hε, hlt⟩⟩

/-- A uniform sign: `a + ε(u + vε + w cos ωt)` has the sign of `a ≠ 0` for all small `ε > 0`,
uniformly in `t`. -/
@[tmio T, powerlib_foundation] private theorem uniform_sign {a : ℝ} (ha : a ≠ 0) (u v w ω : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ,
      (0 < a + ε * (u + v * ε + w * Real.cos (ω * t)) ↔ 0 < a) := by
  set B := |u| + |v| + |w| with hB
  have hB0 : 0 ≤ B := by positivity
  have ha' : 0 < |a| := abs_pos.mpr ha
  refine ⟨min 1 (|a| / (B + 1)), lt_min one_pos (div_pos ha' (by linarith)),
    fun ε hε hlt t => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hε2 : ε < |a| / (B + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hg : |u + v * ε + w * Real.cos (ω * t)| ≤ B := by
    have hc := Real.abs_cos_le_one (ω * t)
    have h1 : |v * ε| ≤ |v| := by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg v]
    have h2 : |w * Real.cos (ω * t)| ≤ |w| := by
      rw [abs_mul]
      nlinarith [abs_nonneg w]
    calc |u + v * ε + w * Real.cos (ω * t)|
        ≤ |u| + |v * ε| + |w * Real.cos (ω * t)| := abs_add_three _ _ _
      _ ≤ |u| + |v| + |w| := by linarith
  have hsmall : |ε * (u + v * ε + w * Real.cos (ω * t))| < |a| := by
    rw [abs_mul, abs_of_pos hε]
    have : ε * (B + 1) < |a| := by rwa [lt_div_iff₀ (by linarith)] at hε2
    nlinarith [abs_nonneg (u + v * ε + w * Real.cos (ω * t))]
  have h1 := neg_abs_le (ε * (u + v * ε + w * Real.cos (ω * t)))
  have h2 := le_abs_self (ε * (u + v * ε + w * Real.cos (ω * t)))
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [abs_of_neg hneg] at hsmall
    exact iff_of_false (by linarith) (by linarith)
  · rw [abs_of_pos hpos] at hsmall
    exact iff_of_true (by linarith) hpos

/-! ## The unpumped machine: exact sampling -/

/-- **Without pump, the pumped family reads through the flux-decay family.** A machine without
pump (`κ = 0`) satisfies a sentence exactly when its unpumped machine does in
`Synchronous.FluxDecay.family`, for every sentence: its monodromy matrix is `e^{(2π/Ω)A}`, the exact
sampling of the linear flow of `A` with the pump period
(`Periodic.floquetFamily_system_eq_sampled`, `LTI.sampled_reading`). -/
@[tmio TM, powerlib_domain] theorem mem_den_iff_unpumped (x : Model) (h : x.κ = 0)
    (s : Sentence) :
    connection% (x ∈ family.den s ↔ x.unpumped ∈ FluxDecay.family.den s) := by
  unfold powerlib.TMIO.Statement
  have hsys : family.system x =
      LTI.sampledFamily.system ⟨⟨x.p.stateMatrix⟩, x.period, x.period_pos⟩ :=
    Periodic.floquetFamily_system_eq_sampled Model.stateMatrix Model.period
      (x.stateMatrix_of_unpumped h) x.period_pos
  have hr := LTI.sampled_reading (n := 3) s
  have hy : (⟨⟨x.p.stateMatrix⟩, x.period, x.period_pos⟩ : LTI.Sampled 3) ∈
      LTI.sampledFamily.den s ↔
      (⟨x.p.stateMatrix⟩ : LTI.ContinuousModel 3) ∈ LTI.continuousFamily.den s := by
    rw [show LTI.sampledFamily.den s = _ from hr]
    rfl
  rw [(connection_proof% Family.mem_den), (connection_proof% Family.mem_den)] at hy ⊢
  rw [hsys]
  exact hy

/-! ## The weak-coupling family -/

/-- The weak-coupling machine of `FluxDecayParametric.Weak` at `ε` as a pumped machine: the
unpumped machine `Weak.params ε`, pump amplitude `(2H/ω₀)ν²εη̂`, pump frequency `2ν`. -/
def weakPumped (f : Weak) (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0)
    (hν : 0 < f.ν) (ε : ℝ) : Model :=
  ⟨f.params ε, 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh), 2 * f.ν, hH, hω, hK, hT, by positivity⟩

/-- The pumped member at `ε` is the machine `Weak.machine ε t` of the family. -/
@[tmio M, powerlib_domain] theorem weakPumped_machine (f : Weak) (hH : 0 < f.H) (hω : 0 < f.ω₀)
    (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (ε t : ℝ) :
    (weakPumped f hH hω hK hT hν ε).machine t = f.machine ε t := by
  simp only [Model.machine, weakPumped, Weak.machine, Weak.params, Weak.K1t]
  congr 1
  ring

/-- **The weak-coupling machines at 2:1, decided.** For `D̂ > 0` and all small `ε > 0` the pumped
weak-coupling machine satisfies an attractive sentence exactly when it lies strictly below the
first-order threshold, `H²η̂²ν² < D̂² + 16H²d̂²ν²`, or on it with `fieldMixed ≥ 0`: the first order
(`FluxDecayParametric.Weak.firstOrder_stable`, `FluxDecayParametric.Weak.firstOrder_unstable`), the
second order on the boundary (`FluxDecayParametric.Weak.secondOrder_boundary`) and the third order
on `fieldMixed = 0` (`FluxDecayThirdOrder.weak_thirdOrder_boundary`), read as sentences. -/
@[tmio TM, powerlib_domain] theorem weak_mem_den_iff (f : Weak) (hH : 0 < f.H) (hω : 0 < f.ω₀)
    (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : 0 < f.Dh) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (weakPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 < f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 ∨
          (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
            0 ≤ f.fieldMixed)))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hB : ∀ ε t, (weakPumped f hH hω hK hT hν ε).stateMatrix t = (f.machine ε t).stateMatrix :=
    fun ε t => congrArg Params.stateMatrix (weakPumped_machine f hH hω hK hT hν ε t)
  refine exists_iff_of_eventually (fun hC => ?_) (fun hC => ?_)
  · have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0) := by
      rcases hC with h | ⟨hb, hm⟩
      · exact f.firstOrder_stable hH hω.ne' hν hτ hD h
      · rcases hm.lt_or_eq with hm | hm
        · exact (f.secondOrder_boundary hH hω.ne' hν hτ hD hb).1 hm
        · exact (FluxDecayThirdOrder.weak_thirdOrder_boundary f hH hω.ne' hν hτ hD hb
            hm.symm).2.2
    filter_upwards [hs] with ε hε
    exact (connection_proof% mem_den_iff_of_stateMatrix (hB ε) rfl hP).mpr hε
  · have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
      push Not at hC
      obtain ⟨h1, h2⟩ := hC
      rcases h1.lt_or_eq with h | h
      · exact f.firstOrder_unstable hH hω.ne' hν hτ h
      · exact (f.secondOrder_boundary hH hω.ne' hν hτ hD h).2 (h2 h)
    filter_upwards [hu] with ε hε
    exact not_mem_den_of_stateMatrix (hB ε) rfl hε hP

/-- **Parametric instability of the weak-coupling machines.** Strictly above the first-order
threshold, `D̂² + 16H²d̂²ν² < H²η̂²ν²` (any damping), or on it with `D̂ > 0` and `fieldMixed < 0`,
the pumped weak-coupling machine is unstable for all small `ε > 0`. -/
@[tmio TM, powerlib_domain] theorem weak_mem_den_unstable (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (h : f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 < f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∨
      (0 < f.Dh ∧ f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
        f.fieldMixed < 0)) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      weakPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
    rcases h with h | ⟨hD, hb, hm⟩
    · exact f.firstOrder_unstable hH hω.ne' hν hτ h
    · exact (f.secondOrder_boundary hH hω.ne' hν hτ hD hb).2 hm
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hu] with ε hε
  exact mem_den_unstable_of_stateMatrix
    (fun t => congrArg Params.stateMatrix (weakPumped_machine f hH hω hK hT hν ε t)) rfl hε

/-- **At `ε = 0` the pumped and the frozen machine agree.** The weak-coupling member at `ε = 0`
has no pump; it satisfies a sentence exactly when the frozen machine
`Synchronous.FluxDecay.weakModel` at `ε = 0` (at any time `t`) does in
`Synchronous.FluxDecay.family` (`mem_den_iff_unpumped`). -/
@[tmio TM, powerlib_domain] theorem weakPumped_zero_mem_den_iff (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (t : ℝ) (s : Sentence) :
    connection% (weakPumped f hH hω hK hT hν 0 ∈ family.den s ↔
      FluxDecay.weakModel f hH hω hK hT 0 t ∈ FluxDecay.family.den s) := by
  unfold powerlib.TMIO.Statement
  have hm : f.machine 0 t = f.params 0 := by simp [Weak.machine, Weak.params, Weak.K1t]
  have e : (weakPumped f hH hω hK hT hν 0).unpumped = FluxDecay.weakModel f hH hω hK hT 0 t := by
    simp only [Model.unpumped, weakPumped, FluxDecay.weakModel, hm]
  rw [← e]
  have hκ : (weakPumped f hH hω hK hT hν 0).κ = 0 :=
    show 2 * f.H / f.ω₀ * f.ν ^ 2 * (0 * f.ηh) = 0 by ring
  exact (connection_proof% mem_den_iff_unpumped _ hκ s)

/-- At `ε = 0` the weak-coupling member satisfies no attractive sentence: the critical machine
`A₀c` has the undamped swing pair `±jν` (`Synchronous.FluxDecay.weakModel_zero_not_mem_den`), its
multipliers `e^{±jνπ/ν} = −1` lie on the unit circle. -/
@[tmio TM, powerlib_domain] theorem weakPumped_zero_not_mem_den (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (weakPumped f hH hω hK hT hν 0 ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% weakPumped_zero_mem_den_iff f hH hω hK hT hν 0 (.flow P))]
  exact (connection_proof% FluxDecay.weakModel_zero_not_mem_den f hH hω hK hT 0 hP)

/-- At `ε = 0` the frozen weak-coupling machine is Lyapunov stable: the critical machine `A₀c`
rotates the swing pair and damps the field, so `ν²Δδ² + ω₀²Δω² + ΔE'_q²` does not increase
(`Dynamics.lyapunovStable_of_inner_nonpos`). -/
@[tmio TM, powerlib_domain] theorem weakModel_zero_mem_den_lyapunovStable (f : Weak)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : f.ν ≠ 0) (t : ℝ) :
    connection% (FluxDecay.weakModel f hH hω hK hT 0 t ∈
      FluxDecay.family.den (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% FluxDecay.family_isLinear.mem_den_flow),
    FluxDecay.weakModel_zero_plant f hH hω hK hT t]
  change LyapunovStable (affineLinearVectorField f.critMatrix 0) 0
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  set T : Dynamics.State 3 →L[ℝ] Dynamics.State 3 :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![f.ν, f.ω₀, 1]) with hT'
  have hTi : ∀ (v : Dynamics.State 3) (i : Fin 3), T v i = ![f.ν, f.ω₀, 1] i * v i := by
    intro v i
    rw [hT', Dynamics.toEuclideanCLM_apply3]
    fin_cases i <;> simp
  refine Dynamics.lyapunovStable_of_inner_nonpos (by norm_num) T (fun u v huv => ?_) fun v => ?_
  · have h0 := hTi u 0
    have h1 := hTi u 1
    have h2 := hTi u 2
    rw [huv, hTi v 0] at h0
    rw [huv, hTi v 1] at h1
    rw [huv, hTi v 2] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_mul] at h0 h1 h2
    exact Dynamics.state3_ext (mul_left_cancel₀ hν h0).symm (mul_left_cancel₀ hω.ne' h1).symm
      h2.symm
  · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hTi,
      affineLinearVectorField, sub_zero, Dynamics.toEuclideanCLM_apply3, Weak.critMatrix]
    simp
    have e : f.ν * v 0 * (f.ν * (f.ω₀ * v 1)) + f.ω₀ * v 1 * (f.ω₀ * (-(f.ν ^ 2 / f.ω₀) * v 0)) +
        v 2 * (-1 / (f.K₃ * f.Td0) * v 2) = -(v 2 ^ 2 / (f.K₃ * f.Td0)) := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (v 2)) hτ.le]

/-- At `ε = 0` the weak-coupling member is Lyapunov stable (`weakPumped_zero_mem_den_iff`,
`weakModel_zero_mem_den_lyapunovStable`), though it satisfies no attractive sentence. -/
@[tmio TM, powerlib_domain] theorem weakPumped_zero_mem_den_lyapunovStable (f : Weak)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) :
    connection% (weakPumped f hH hω hK hT hν 0 ∈ family.den (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  exact (connection_proof% weakPumped_zero_mem_den_iff f hH hω hK hT hν 0 _).mpr
    (connection_proof% weakModel_zero_mem_den_lyapunovStable f hH hω hK hT hν.ne' 0)

/-- **Lyapunov stability is not translated exactly.** Its translation, a Schur stable monodromy
matrix, misses the members with multipliers on the unit circle: the weak-coupling member at
`ε = 0` (`H = ω₀ = ν = K₃ = T'_{d0} = 1`) is Lyapunov stable with the multipliers `−1, −1`
(`Spectral.not_exact_of_witness`). -/
@[tmio TM, powerlib_domain] theorem not_exact_lyapunovStable :
    connection% (¬ family.Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  have h1 : (0 : ℝ) < 1 := one_pos
  let f : Weak := ⟨1, 1, 1, 1, 1, 0, 0, 0, 0, 0⟩
  have hn : weakPumped f h1 h1 h1 h1 h1 0 ∉ family.den (.flow .locallyExponentiallyStable) :=
    weakPumped_zero_not_mem_den f h1 h1 h1 h1 h1 (P := .locallyExponentiallyStable)
      (Or.inl trivial)
  rw [(connection_proof% den_attractive (P := .locallyExponentiallyStable) (Or.inl trivial))]
    at hn
  exact Spectral.not_exact_of_witness (q := .stable)
    (weakPumped_zero_mem_den_lyapunovStable f h1 h1 h1 h1 h1) rfl hn

@[tmio M, powerlib_domain] private theorem weak_coeff2 (f : Weak) (ε t : ℝ) :
    coeff2 (f.machine ε t) =
      2 * f.H + ε * (f.Dh * (f.K₃ * f.Td0) + 0 * ε + 0 * Real.cos (2 * f.ν * t)) := by
  simp only [coeff2, Weak.machine, Weak.params]
  ring

@[tmio M, powerlib_domain] private theorem weak_coeff0 (f : Weak) (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    coeff0 (f.machine ε t) = 2 * f.H * f.ν ^ 2 + ε * (-(4 * f.H * f.ν ^ 2 * f.dh) +
      -(f.ω₀ * f.K2h * f.K₃ * f.K4h) * ε + 2 * f.H * f.ν ^ 2 * f.ηh * Real.cos (2 * f.ν * t)) := by
  simp only [coeff0, Weak.machine, Weak.params, Weak.K1t]
  field_simp
  ring

@[tmio M, powerlib_domain] private theorem weak_routh (f : Weak) (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (2 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2) * f.Dh +
      ε * (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
        2 * f.H * f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0) + 0 * ε +
        2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  rw [FluxDecay.routhQuantity_eq]
  simp only [Weak.machine, Weak.params, Weak.K1t]
  field_simp
  ring

/-- **The frozen weak-coupling machines.** For all small `ε > 0`, uniformly in time, the frozen
machine `Synchronous.FluxDecay.weakModel` at `(ε, t)` (the pump frozen at its value at `t`)
satisfies an attractive sentence of `Synchronous.FluxDecay.family` exactly when `D̂ > 0`: its
Routh quantity is `ε(2H(1 + ν²τ²)D̂ + O(ε))` with a remainder bounded in `t`; the frozen pump
changes the synchronizing coefficient only. -/
@[tmio TM, powerlib_domain] theorem weak_frozen_mem_den_iff (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : f.ν ≠ 0) (hD : f.Dh ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ,
      (FluxDecay.weakModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P) ↔ 0 < f.Dh)) := by
  unfold powerlib.TMIO.Statement
  have hm : 0 < 2 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2) := by positivity
  obtain ⟨e2, he2, h2⟩ := uniform_sign (a := 2 * f.H) (by positivity) (f.Dh * (f.K₃ * f.Td0)) 0
    0 (2 * f.ν)
  obtain ⟨e0, he0, h0⟩ := uniform_sign (a := 2 * f.H * f.ν ^ 2) (by positivity)
    (-(4 * f.H * f.ν ^ 2 * f.dh)) (-(f.ω₀ * f.K2h * f.K₃ * f.K4h)) (2 * f.H * f.ν ^ 2 * f.ηh)
    (2 * f.ν)
  obtain ⟨eR, heR, hR⟩ := uniform_sign (a := 2 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2) * f.Dh)
    (mul_ne_zero hm.ne' hD)
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
      2 * f.H * f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0)) 0
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh) (2 * f.ν)
  refine ⟨min e2 (min e0 eR), lt_min he2 (lt_min he0 heR), fun ε hε hlt t => ?_⟩
  have l2 : ε < e2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l0 : ε < e0 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have lR : ε < eR := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  rw [(connection_proof% FluxDecay.family_isLinear.mem_den_hurwitz hP)]
  change IsHurwitz (f.machine ε t).stateMatrix ↔ _
  rw [FluxDecay.isHurwitz_stateMatrix_iff _ hH hK hT, weak_coeff2, weak_coeff0 f hω.ne',
    weak_routh f hω.ne', mul_pos_iff_of_pos_left hε, h2 ε hε l2 t, h0 ε hε l0 t, hR ε hε lR t,
    mul_pos_iff_of_pos_left hm]
  have : 0 < 2 * f.H * f.ν ^ 2 := by positivity
  exact ⟨fun h => h.2.2, fun h => ⟨by positivity, this, h⟩⟩

/-- **Agreement of the pumped, the unpumped and the frozen machine is the parametric threshold.**
For `D̂ > 0` and all small `ε > 0`: the pumped weak-coupling machine satisfies an attractive
sentence exactly as its unpumped (averaged) machine `Synchronous.FluxDecay.weakUnpumped` and its
frozen machines `Synchronous.FluxDecay.weakModel` at every time do — all of which satisfy it —
exactly when it lies below the first-order threshold or on it with `fieldMixed ≥ 0`. The
small-signal verdicts of the frozen and the averaged machine miss exactly the closed tongue
`D̂² + 16H²d̂²ν² ≤ H²η̂²ν²` minus its stable boundary points. -/
@[tmio TM, powerlib_domain] theorem weak_agrees_iff (f : Weak) (hH : 0 < f.H) (hω : 0 < f.ω₀)
    (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : 0 < f.Dh) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ((weakPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.weakUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P)) ↔
        (f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 < f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 ∨
          (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
            0 ≤ f.fieldMixed))) ∧
      ∀ t : ℝ, ((weakPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.weakModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) ↔
        (f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 < f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 ∨
          (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
            0 ≤ f.fieldMixed)))) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := weak_mem_den_iff f hH hω hK hT hν hD hP
  obtain ⟨e2, he2, h2⟩ := FluxDecay.weakUnpumped_mem_den_iff f hH hω hK hT hν.ne' hD.ne' hP
  obtain ⟨e3, he3, h3⟩ := weak_frozen_mem_den_iff f hH hω hK hT hν.ne' hD.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, fun t => ?_⟩
  · rw [h1 ε hε l1, iff_true_intro ((h2 ε hε l2).mpr hD), iff_true]
  · rw [h1 ε hε l1, iff_true_intro ((h3 ε hε l3 t).mpr hD), iff_true]

/-- **The parametric tongue: the small-signal verdict misses the instability.** For `D̂ > 0`
strictly above the first-order threshold, or on it with `fieldMixed < 0`, for all small `ε > 0`
the pumped weak-coupling machine is unstable while its unpumped (averaged) machine and its frozen
machines at every time satisfy every attractive sentence. -/
@[tmio TM, powerlib_domain] theorem weak_tongue (f : Weak) (hH : 0 < f.H) (hω : 0 < f.ω₀)
    (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : 0 < f.Dh)
    (h : f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 < f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∨
      (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
        f.fieldMixed < 0))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      weakPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.weakUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P) ∧
        ∀ t : ℝ, FluxDecay.weakModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := weak_mem_den_unstable f hH hω hK hT hν
    (h.imp id fun h => ⟨hD, h.1, h.2⟩)
  obtain ⟨e2, he2, h2⟩ := FluxDecay.weakUnpumped_mem_den_iff f hH hω hK hT hν.ne' hD.ne' hP
  obtain ⟨e3, he3, h3⟩ := weak_frozen_mem_den_iff f hH hω hK hT hν.ne' hD.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨h1 ε hε l1, (h2 ε hε l2).mpr hD, fun t => (h3 ε hε l3 t).mpr hD⟩

/-! ## The driven-field family -/

/-- The driven-field machine of `FluxDecayParametric.Driven` at `ε` as a pumped machine: the
unpumped machine `Driven.params ε`, pump amplitude `(2H/ω₀)ν²εη̂`, pump frequency `2ν`. -/
def drivenPumped (f : Driven) (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃)
    (hT : 0 < f.Td0) (hν : 0 < f.ν) (ε : ℝ) : Model :=
  ⟨f.params ε, 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh), 2 * f.ν, hH, hω, hK, hT,
    by positivity⟩

/-- The pumped member at `ε` is the machine `Driven.machine ε t` of the family. -/
@[tmio M, powerlib_domain] theorem drivenPumped_machine (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (ε t : ℝ) :
    (drivenPumped f hH hω hK hT hν ε).machine t = f.machine ε t := by
  simp only [Model.machine, drivenPumped, Driven.machine, Driven.params]
  congr 1
  ring

/-- **The driven-field machines at 2:1, decided.** For `s' > 0` and all small `ε > 0` the
pumped driven-field machine satisfies an attractive sentence exactly when it lies strictly
below the first-order threshold, `(η̂ν)²/16 < s'² + d'²`, or on it with `d' < 0`, or on it with
`d' = 0` and `48κν²τ³ < 7s'(1 + 9ν²τ²)` (`κ = FluxDecayThirdOrder.drivenKappa`): the first order
(`FluxDecayParametric.Driven.firstOrder_stable`,
`FluxDecayParametric.Driven.firstOrder_unstable`), the second order on the boundary
(`FluxDecayParametric.Driven.secondOrder_boundary`) and the third order on `d' = 0`
(`FluxDecayThirdOrder.driven_thirdOrder_boundary`), read as sentences; the point where the
third-order quantity vanishes as well is excluded. -/
@[tmio TM, powerlib_domain] theorem driven_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hnd : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 ≠
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))))))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hB : ∀ ε t,
      (drivenPumped f hH hω hK hT hν ε).stateMatrix t = (f.machine ε t).stateMatrix :=
    fun ε t => congrArg Params.stateMatrix (drivenPumped_machine f hH hω hK hT hν ε t)
  refine exists_iff_of_eventually (fun hC => ?_) (fun hC => ?_)
  · have hst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0) := by
      rcases hC with h | ⟨hb, hd | ⟨hd, hk⟩⟩
      · exact f.firstOrder_stable hH hω.ne' hν hτ hs h
      · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs hb).1 hd
      · exact (FluxDecayThirdOrder.driven_thirdOrder_boundary f hH hω.ne' hν hτ hs hb hd).2.1
          hk
    filter_upwards [hst] with ε hε
    exact (connection_proof% mem_den_iff_of_stateMatrix (hB ε) rfl hP).mpr hε
  · have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
      rcases lt_trichotomy (f.sD ^ 2 + f.dD ^ 2) ((f.ηh * f.ν) ^ 2 / 16) with h | h | h
      · exact f.firstOrder_unstable hH hω.ne' hν hτ h
      · rcases lt_trichotomy f.dD 0 with hd | hd | hd
        · exact absurd (Or.inr ⟨h, Or.inl hd⟩) hC
        · rcases lt_or_gt_of_ne (hnd h hd) with hk | hk
          · exact absurd (Or.inr ⟨h, Or.inr ⟨hd, hk⟩⟩) hC
          · exact (FluxDecayThirdOrder.driven_thirdOrder_boundary f hH hω.ne' hν hτ hs h hd).2.2
              hk
        · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs h).2 hd
      · exact absurd (Or.inl h) hC
    filter_upwards [hu] with ε hε
    exact not_mem_den_of_stateMatrix (hB ε) rfl hε hP

/-- **Parametric instability of the driven-field machines.** Strictly above the first-order
threshold, `s'² + d'² < (η̂ν)²/16`, or on it with `s' > 0` and `d' > 0`, or with `s' > 0`,
`d' = 0` and `7s'(1 + 9ν²τ²) < 48κν²τ³`, the pumped driven-field machine is unstable for all
small `ε > 0`. -/
@[tmio TM, powerlib_domain] theorem driven_mem_den_unstable (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (h : f.sD ^ 2 + f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 ∨
      (0 < f.sD ∧ f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (0 < f.dD ∨ (f.dD = 0 ∧
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) <
          48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3)))) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
    rcases h with h | ⟨hs, hb, hd | ⟨hd, hk⟩⟩
    · exact f.firstOrder_unstable hH hω.ne' hν hτ h
    · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs hb).2 hd
    · exact (FluxDecayThirdOrder.driven_thirdOrder_boundary f hH hω.ne' hν hτ hs hb hd).2.2
        hk
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hu] with ε hε
  exact mem_den_unstable_of_stateMatrix
    (fun t => congrArg Params.stateMatrix (drivenPumped_machine f hH hω hK hT hν ε t)) rfl hε

/-- **At `ε = 0` the pumped and the frozen machine agree.** The driven-field member at `ε = 0`
has no pump; it satisfies a sentence exactly when the frozen machine
`Synchronous.FluxDecay.drivenModel` at `ε = 0` (at any time `t`) does in
`Synchronous.FluxDecay.family` (`mem_den_iff_unpumped`). -/
@[tmio TM, powerlib_domain] theorem drivenPumped_zero_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (t : ℝ)
    (s : Sentence) :
    connection% (drivenPumped f hH hω hK hT hν 0 ∈ family.den s ↔
      FluxDecay.drivenModel f hH hω hK hT 0 t ∈ FluxDecay.family.den s) := by
  unfold powerlib.TMIO.Statement
  have hm : f.machine 0 t = f.params 0 := by simp [Driven.machine, Driven.params]
  have e : (drivenPumped f hH hω hK hT hν 0).unpumped =
      FluxDecay.drivenModel f hH hω hK hT 0 t := by
    simp only [Model.unpumped, drivenPumped, FluxDecay.drivenModel, hm]
  rw [← e]
  have hκ : (drivenPumped f hH hω hK hT hν 0).κ = 0 :=
    show 2 * f.H / f.ω₀ * f.ν ^ 2 * (0 * f.ηh) = 0 by ring
  exact (connection_proof% mem_den_iff_unpumped _ hκ s)

/-- At `ε = 0` the driven-field member satisfies no attractive sentence
(`Synchronous.FluxDecay.drivenModel_zero_not_mem_den`): its multipliers `−1, −1` lie on the unit
circle. -/
@[tmio TM, powerlib_domain] theorem drivenPumped_zero_not_mem_den (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (drivenPumped f hH hω hK hT hν 0 ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% drivenPumped_zero_mem_den_iff f hH hω hK hT hν 0 (.flow P))]
  exact (connection_proof% FluxDecay.drivenModel_zero_not_mem_den f hH hω hK hT 0 hP)

@[tmio M, powerlib_domain] private theorem driven_coeff2 (f : Driven) (ε t : ℝ) :
    coeff2 (f.machine ε t) =
      2 * f.H + ε * (f.Dh * (f.K₃ * f.Td0) + 0 * ε + 0 * Real.cos (2 * f.ν * t)) := by
  simp only [coeff2, Driven.machine, Driven.params]
  ring

@[tmio M, powerlib_domain] private theorem driven_coeff0 (f : Driven) (hω : f.ω₀ ≠ 0)
    (ε t : ℝ) :
    coeff0 (f.machine ε t) = 2 * f.H * f.ν ^ 2 + ε * (-(4 * f.H * f.ν ^ 2 * f.dh) -
      f.ω₀ * f.K2h * f.K₃ * f.K₄ + 0 * ε + 2 * f.H * f.ν ^ 2 * f.ηh * Real.cos (2 * f.ν * t)) := by
  simp only [coeff0, Driven.machine, Driven.params]
  field_simp
  ring

@[tmio M, powerlib_domain] private theorem driven_routh (f : Driven) (hω : f.ω₀ ≠ 0)
    (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (8 * f.H ^ 2 * f.mden * f.sD +
      ε * (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
        0 * ε +
          2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  rw [FluxDecay.routhQuantity_eq]
  simp only [Driven.machine, Driven.params, Driven.sD, Driven.mden, Driven.tau]
  field_simp
  ring

/-- **The frozen driven-field machines.** For all small `ε > 0`, uniformly in time, the frozen
machine `Synchronous.FluxDecay.drivenModel` at `(ε, t)` satisfies an attractive sentence of
`Synchronous.FluxDecay.family` exactly when the first-order damping `s'`
(`FluxDecayParametric.Driven.sD`) is positive: its Routh quantity is `ε(8H²(1 + ν²τ²)s' + O(ε))`
with a remainder bounded in `t`. -/
@[tmio TM, powerlib_domain] theorem driven_frozen_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : f.ν ≠ 0) (hs : f.sD ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ,
      (FluxDecay.drivenModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P) ↔
        0 < f.sD)) := by
  unfold powerlib.TMIO.Statement
  have hm : 0 < 8 * f.H ^ 2 * f.mden := by
    have : 0 < f.mden := by unfold Driven.mden; positivity
    positivity
  obtain ⟨e2, he2, h2⟩ := uniform_sign (a := 2 * f.H) (by positivity)
    (f.Dh * (f.K₃ * f.Td0)) 0 0 (2 * f.ν)
  obtain ⟨e0, he0, h0⟩ := uniform_sign (a := 2 * f.H * f.ν ^ 2) (by positivity)
    (-(4 * f.H * f.ν ^ 2 * f.dh) - f.ω₀ * f.K2h * f.K₃ * f.K₄) 0 (2 * f.H * f.ν ^ 2 * f.ηh)
    (2 * f.ν)
  obtain ⟨eR, heR, hR⟩ := uniform_sign (a := 8 * f.H ^ 2 * f.mden * f.sD)
    (mul_ne_zero hm.ne' hs)
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh) 0
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh) (2 * f.ν)
  refine ⟨min e2 (min e0 eR), lt_min he2 (lt_min he0 heR), fun ε hε hlt t => ?_⟩
  have l2 : ε < e2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l0 : ε < e0 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have lR : ε < eR := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  rw [(connection_proof% FluxDecay.family_isLinear.mem_den_hurwitz hP)]
  change IsHurwitz (f.machine ε t).stateMatrix ↔ _
  rw [FluxDecay.isHurwitz_stateMatrix_iff _ hH hK hT, driven_coeff2, driven_coeff0 f hω.ne',
    driven_routh f hω.ne', mul_pos_iff_of_pos_left hε, h2 ε hε l2 t, h0 ε hε l0 t,
    hR ε hε lR t, mul_pos_iff_of_pos_left hm]
  have : 0 < 2 * f.H * f.ν ^ 2 := by positivity
  exact ⟨fun h => h.2.2, fun h => ⟨by positivity, this, h⟩⟩

/-- **Agreement of the pumped, the unpumped and the frozen machine is the parametric threshold.**
For `s' > 0`, away from the doubly degenerate point, and all small `ε > 0`: the pumped
driven-field machine satisfies an attractive sentence exactly as its unpumped (averaged) machine
`Synchronous.FluxDecay.drivenUnpumped` and its frozen machines
`Synchronous.FluxDecay.drivenModel` at every time do — all of which satisfy it — exactly on the
stable side of the threshold of `driven_mem_den_iff`. -/
@[tmio TM, powerlib_domain] theorem driven_agrees_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hnd : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 ≠
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ((drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.drivenUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P)) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)))))) ∧
      ∀ t : ℝ, ((drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.drivenModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))))))) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := driven_mem_den_iff f hH hω hK hT hν hs hnd hP
  obtain ⟨e2, he2, h2⟩ :=
    FluxDecay.drivenUnpumped_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  obtain ⟨e3, he3, h3⟩ := driven_frozen_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, fun t => ?_⟩
  · rw [h1 ε hε l1, iff_true_intro ((h2 ε hε l2).mpr hs), iff_true]
  · rw [h1 ε hε l1, iff_true_intro ((h3 ε hε l3 t).mpr hs), iff_true]

/-- **The parametric tongue of the driven-field machines.** For `s' > 0` strictly above the
first-order threshold, or on it with `d' > 0`, or with `d' = 0` and
`7s'(1 + 9ν²τ²) < 48κν²τ³`, for all small `ε > 0` the pumped machine is unstable while its
unpumped (averaged) machine and its frozen machines at every time satisfy every attractive
sentence. -/
@[tmio TM, powerlib_domain] theorem driven_tongue (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (h : f.sD ^ 2 + f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 ∨
      (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (0 < f.dD ∨ (f.dD = 0 ∧
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) < 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3))))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.drivenUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P) ∧
        ∀ t : ℝ,
          FluxDecay.drivenModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := driven_mem_den_unstable f hH hω hK hT hν
    (h.imp id fun h => ⟨hs, h.1, h.2⟩)
  obtain ⟨e2, he2, h2⟩ :=
    FluxDecay.drivenUnpumped_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  obtain ⟨e3, he3, h3⟩ := driven_frozen_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨h1 ε hε l1, (h2 ε hε l2).mpr hs, fun t => (h3 ε hε l3 t).mpr hs⟩

/-! ## The converse family -/

/-- The converse machine of `FluxDecayConverse.Converse` at `ε` as a pumped machine: the
unpumped machine `Converse.params ε`, pump amplitude `(2H/ω₀)ν²εη̂`, pump frequency `2ν`. -/
def conversePumped (f : Converse) (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃)
    (hT : 0 < f.Td0) (hν : 0 < f.ν) (ε : ℝ) : Model :=
  ⟨f.params ε, 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh), 2 * f.ν, hH, hω, hK, hT,
    by positivity⟩

/-- The pumped member at `ε` is the machine `Converse.machine ε t` of the family. -/
@[tmio M, powerlib_domain] theorem conversePumped_machine (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (ε t : ℝ) :
    (conversePumped f hH hω hK hT hν ε).machine t = f.machine ε t := by
  simp only [Model.machine, conversePumped, Converse.machine, Converse.params]
  congr 1
  ring

/-- **The converse machines at 2:1, decided.** For `s' > 0` and all small `ε > 0` the
pumped converse machine satisfies an attractive sentence exactly when it lies strictly
below the first-order threshold, `(η̂ν)²/16 < s'² + d'²`, or on it with `d' < 0`, or on it with
`d' = 0` and `48κν²τ³ < 7s'(1 + 9ν²τ²)` (`κ = FluxDecayConverse.Converse.coupK`): the first order
(`FluxDecayConverse.Converse.firstOrder_stable`,
`FluxDecayConverse.Converse.firstOrder_unstable`), the second order on the boundary
(`FluxDecayConverse.Converse.secondOrder_boundary`) and the third order on `d' = 0`
(`FluxDecayThirdOrder.converse_thirdOrder_boundary`), read as sentences; the point where the
third-order quantity vanishes as well is excluded. -/
@[tmio TM, powerlib_domain] theorem converse_mem_den_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hnd : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 ≠
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))))))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hB : ∀ ε t,
      (conversePumped f hH hω hK hT hν ε).stateMatrix t = (f.machine ε t).stateMatrix :=
    fun ε t => congrArg Params.stateMatrix (conversePumped_machine f hH hω hK hT hν ε t)
  refine exists_iff_of_eventually (fun hC => ?_) (fun hC => ?_)
  · have hst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0) := by
      rcases hC with h | ⟨hb, hd | ⟨hd, hk⟩⟩
      · exact f.firstOrder_stable hH hω.ne' hν hτ hs h
      · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs hb).1 hd
      · exact (FluxDecayThirdOrder.converse_thirdOrder_boundary f hH hω.ne' hν hτ hs hb hd).2.1
          hk
    filter_upwards [hst] with ε hε
    exact (connection_proof% mem_den_iff_of_stateMatrix (hB ε) rfl hP).mpr hε
  · have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
      rcases lt_trichotomy (f.sD ^ 2 + f.dD ^ 2) ((f.ηh * f.ν) ^ 2 / 16) with h | h | h
      · exact f.firstOrder_unstable hH hω.ne' hν hτ h
      · rcases lt_trichotomy f.dD 0 with hd | hd | hd
        · exact absurd (Or.inr ⟨h, Or.inl hd⟩) hC
        · rcases lt_or_gt_of_ne (hnd h hd) with hk | hk
          · exact absurd (Or.inr ⟨h, Or.inr ⟨hd, hk⟩⟩) hC
          · exact (FluxDecayThirdOrder.converse_thirdOrder_boundary f hH hω.ne' hν hτ hs h hd).2.2
              hk
        · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs h).2 hd
      · exact absurd (Or.inl h) hC
    filter_upwards [hu] with ε hε
    exact not_mem_den_of_stateMatrix (hB ε) rfl hε hP

/-- **Parametric instability of the converse machines.** Strictly above the first-order
threshold, `s'² + d'² < (η̂ν)²/16`, or on it with `s' > 0` and `d' > 0`, or with `s' > 0`,
`d' = 0` and `7s'(1 + 9ν²τ²) < 48κν²τ³`, the pumped converse machine is unstable for all
small `ε > 0`. -/
@[tmio TM, powerlib_domain] theorem converse_mem_den_unstable (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (h : f.sD ^ 2 + f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 ∨
      (0 < f.sD ∧ f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (0 < f.dD ∨ (f.dD = 0 ∧
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) <
          48 * f.coupK * f.ν ^ 2 * f.tau ^ 3)))) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
    rcases h with h | ⟨hs, hb, hd | ⟨hd, hk⟩⟩
    · exact f.firstOrder_unstable hH hω.ne' hν hτ h
    · exact (f.secondOrder_boundary hH hω.ne' hν hτ hs hb).2 hd
    · exact (FluxDecayThirdOrder.converse_thirdOrder_boundary f hH hω.ne' hν hτ hs hb hd).2.2
        hk
  refine exists_forall_of_eventually_nhdsGT_zero ?_
  filter_upwards [hu] with ε hε
  exact mem_den_unstable_of_stateMatrix
    (fun t => congrArg Params.stateMatrix (conversePumped_machine f hH hω hK hT hν ε t)) rfl hε

/-- **At `ε = 0` the pumped and the frozen machine agree.** The converse member at `ε = 0`
has no pump; it satisfies a sentence exactly when the frozen machine
`Synchronous.FluxDecay.converseModel` at `ε = 0` (at any time `t`) does in
`Synchronous.FluxDecay.family` (`mem_den_iff_unpumped`). -/
@[tmio TM, powerlib_domain] theorem conversePumped_zero_mem_den_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (t : ℝ)
    (s : Sentence) :
    connection% (conversePumped f hH hω hK hT hν 0 ∈ family.den s ↔
      FluxDecay.converseModel f hH hω hK hT 0 t ∈ FluxDecay.family.den s) := by
  unfold powerlib.TMIO.Statement
  have hm : f.machine 0 t = f.params 0 := by simp [Converse.machine, Converse.params]
  have e : (conversePumped f hH hω hK hT hν 0).unpumped =
      FluxDecay.converseModel f hH hω hK hT 0 t := by
    simp only [Model.unpumped, conversePumped, FluxDecay.converseModel, hm]
  rw [← e]
  have hκ : (conversePumped f hH hω hK hT hν 0).κ = 0 :=
    show 2 * f.H / f.ω₀ * f.ν ^ 2 * (0 * f.ηh) = 0 by ring
  exact (connection_proof% mem_den_iff_unpumped _ hκ s)

/-- At `ε = 0` the converse member satisfies no attractive sentence
(`Synchronous.FluxDecay.converseModel_zero_not_mem_den`): its multipliers `−1, −1` lie on the unit
circle. -/
@[tmio TM, powerlib_domain] theorem conversePumped_zero_not_mem_den (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (conversePumped f hH hω hK hT hν 0 ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% conversePumped_zero_mem_den_iff f hH hω hK hT hν 0 (.flow P))]
  exact (connection_proof% FluxDecay.converseModel_zero_not_mem_den f hH hω hK hT 0 hP)

@[tmio M, powerlib_domain] private theorem converse_coeff2 (f : Converse) (ε t : ℝ) :
    coeff2 (f.machine ε t) =
      2 * f.H + ε * (f.Dh * (f.K₃ * f.Td0) + 0 * ε + 0 * Real.cos (2 * f.ν * t)) := by
  simp only [coeff2, Converse.machine, Converse.params]
  ring

@[tmio M, powerlib_domain] private theorem converse_coeff0 (f : Converse) (hω : f.ω₀ ≠ 0)
    (ε t : ℝ) :
    coeff0 (f.machine ε t) = 2 * f.H * f.ν ^ 2 + ε * (-(4 * f.H * f.ν ^ 2 * f.dh) -
      f.ω₀ * f.K₂ * f.K₃ * f.K4h + 0 * ε + 2 * f.H * f.ν ^ 2 * f.ηh * Real.cos (2 * f.ν * t)) := by
  simp only [coeff0, Converse.machine, Converse.params]
  field_simp
  ring

@[tmio M, powerlib_domain] private theorem converse_routh (f : Converse) (hω : f.ω₀ ≠ 0)
    (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (8 * f.H ^ 2 * f.mden * f.sD +
      ε * (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
        0 * ε +
          2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  rw [FluxDecay.routhQuantity_eq]
  simp only [Converse.machine, Converse.params, Converse.sD, Converse.mden, Converse.tau]
  field_simp
  ring

/-- **The frozen converse machines.** For all small `ε > 0`, uniformly in time, the frozen
machine `Synchronous.FluxDecay.converseModel` at `(ε, t)` satisfies an attractive sentence of
`Synchronous.FluxDecay.family` exactly when the first-order damping `s'`
(`FluxDecayConverse.Converse.sD`) is positive: its Routh quantity is `ε(8H²(1 + ν²τ²)s' + O(ε))`
with a remainder bounded in `t`. -/
@[tmio TM, powerlib_domain] theorem converse_frozen_mem_den_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : f.ν ≠ 0) (hs : f.sD ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ t : ℝ,
      (FluxDecay.converseModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P) ↔
        0 < f.sD)) := by
  unfold powerlib.TMIO.Statement
  have hm : 0 < 8 * f.H ^ 2 * f.mden := by
    have : 0 < f.mden := by unfold Converse.mden; positivity
    positivity
  obtain ⟨e2, he2, h2⟩ := uniform_sign (a := 2 * f.H) (by positivity)
    (f.Dh * (f.K₃ * f.Td0)) 0 0 (2 * f.ν)
  obtain ⟨e0, he0, h0⟩ := uniform_sign (a := 2 * f.H * f.ν ^ 2) (by positivity)
    (-(4 * f.H * f.ν ^ 2 * f.dh) - f.ω₀ * f.K₂ * f.K₃ * f.K4h) 0 (2 * f.H * f.ν ^ 2 * f.ηh)
    (2 * f.ν)
  obtain ⟨eR, heR, hR⟩ := uniform_sign (a := 8 * f.H ^ 2 * f.mden * f.sD)
    (mul_ne_zero hm.ne' hs)
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh) 0
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh) (2 * f.ν)
  refine ⟨min e2 (min e0 eR), lt_min he2 (lt_min he0 heR), fun ε hε hlt t => ?_⟩
  have l2 : ε < e2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l0 : ε < e0 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have lR : ε < eR := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  rw [(connection_proof% FluxDecay.family_isLinear.mem_den_hurwitz hP)]
  change IsHurwitz (f.machine ε t).stateMatrix ↔ _
  rw [FluxDecay.isHurwitz_stateMatrix_iff _ hH hK hT, converse_coeff2, converse_coeff0 f hω.ne',
    converse_routh f hω.ne', mul_pos_iff_of_pos_left hε, h2 ε hε l2 t, h0 ε hε l0 t,
    hR ε hε lR t, mul_pos_iff_of_pos_left hm]
  have : 0 < 2 * f.H * f.ν ^ 2 := by positivity
  exact ⟨fun h => h.2.2, fun h => ⟨by positivity, this, h⟩⟩

/-- **Agreement of the pumped, the unpumped and the frozen machine is the parametric threshold.**
For `s' > 0`, away from the doubly degenerate point, and all small `ε > 0`: the pumped
converse machine satisfies an attractive sentence exactly as its unpumped (averaged) machine
`Synchronous.FluxDecay.converseUnpumped` and its frozen machines
`Synchronous.FluxDecay.converseModel` at every time do — all of which satisfy it — exactly on the
stable side of the threshold of `converse_mem_den_iff`. -/
@[tmio TM, powerlib_domain] theorem converse_agrees_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hnd : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 ≠
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ((conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.converseUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P)) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)))))) ∧
      ∀ t : ℝ, ((conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
          FluxDecay.converseModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))))))) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := converse_mem_den_iff f hH hω hK hT hν hs hnd hP
  obtain ⟨e2, he2, h2⟩ :=
    FluxDecay.converseUnpumped_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  obtain ⟨e3, he3, h3⟩ := converse_frozen_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, fun t => ?_⟩
  · rw [h1 ε hε l1, iff_true_intro ((h2 ε hε l2).mpr hs), iff_true]
  · rw [h1 ε hε l1, iff_true_intro ((h3 ε hε l3 t).mpr hs), iff_true]

/-- **The parametric tongue of the converse machines.** For `s' > 0` strictly above the
first-order threshold, or on it with `d' > 0`, or with `d' = 0` and
`7s'(1 + 9ν²τ²) < 48κν²τ³`, for all small `ε > 0` the pumped machine is unstable while its
unpumped (averaged) machine and its frozen machines at every time satisfy every attractive
sentence. -/
@[tmio TM, powerlib_domain] theorem converse_tongue (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (h : f.sD ^ 2 + f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 ∨
      (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (0 < f.dD ∨ (f.dD = 0 ∧
        7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) < 48 * f.coupK * f.ν ^ 2 * f.tau ^ 3))))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.converseUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow P) ∧
        ∀ t : ℝ,
          FluxDecay.converseModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨e1, he1, h1⟩ := converse_mem_den_unstable f hH hω hK hT hν
    (h.imp id fun h => ⟨hs, h.1, h.2⟩)
  obtain ⟨e2, he2, h2⟩ :=
    FluxDecay.converseUnpumped_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  obtain ⟨e3, he3, h3⟩ := converse_frozen_mem_den_iff f hH hω hK hT hν.ne' hs.ne' hP
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ?_⟩
  have l1 : ε < e1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have l2 : ε < e2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨h1 ε hε l1, (h2 ε hε l2).mpr hs, fun t => (h3 ε hε l3 t).mpr hs⟩

end powerlib.Synchronous.FluxDecayPumped
