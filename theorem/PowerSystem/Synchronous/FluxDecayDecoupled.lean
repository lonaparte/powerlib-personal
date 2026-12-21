import theorem.PowerSystem.Synchronous.FluxDecayPumpedCases
import theorem.Periodic.InvariantSubsystem

/-! # The undamped pumped flux-decay machine with a one-way field coupling is never attractive

`theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` decides the pumped machines at zero
first-order damping by the second-order damping `Re a₂` of the modal core
(`Re a₂ = −ω₀K₃K̂₂K̂₄τ/(4Hm)` for `Weak` at `D̂ = 0`, `Re a₂ = −2κντ³d'/m` for `Driven` and
`Converse` at `s' = 0`) and leaves `Re a₂ = 0` open. This file decides the case where `Re a₂`
vanishes because one of the two field couplings vanishes, exactly and for every `ε`.

* The machine (`decoupled_multiplier`, `decoupled_not_mem_den`): for every pumped machine of
  `Synchronous.FluxDecayPumped.Model` (`K₁(t) = K₁ + κ cos Ωt`, any pump depth and frequency)
  with `D = 0` and `K₂K₄ = 0`, the swing coordinates `(Δδ, Δω)` form a subsystem
  `ẏ = S(t) y`, `S(t) = [[0, ω₀], [−K₁(t)/(2H), 0]]`: an invariant subspace for `K₄ = 0` (the
  angle does not demagnetize the field, `swing_invariant`) and a quotient for `K₂ = 0` (the flux
  exerts no torque, `swing_quotient`). Its trace vanishes, so `det Φ_S(T, 0) = 1` (Liouville) and
  the monodromy of the machine has a Floquet multiplier `|μ| ≥ 1`
  (`Periodic.not_schurStable_of_trace_zero_subsystem`): the machine satisfies no attractive
  sentence of `Synchronous.FluxDecayPumped.family`. The field multiplier `e^{−T/τ}` never helps
  the swing pair.
* The three data models, every `ε` (`weak_decoupled_not_mem_den`,
  `driven_decoupled_not_mem_den`, `converse_decoupled_not_mem_den`): `D̂ = 0`, `K̂₂K̂₄ = 0`
  (`Weak`); `D̂ = 0`, `K₄K̂₂ = 0` (`Driven`); `D̂ = 0`, `K₂K̂₄ = 0` (`Converse`). For `Driven`
  and `Converse` these are exactly zero first-order damping with a vanishing flux-decay gain
  (`driven_sD_kappa_eq_zero_iff`, `converse_sD_coupK_eq_zero_iff`: `s' = 0 ∧ κ = 0`), i.e. the
  part `κ = 0` of `Re a₂ = −2κντ³d'/m = 0`; for `Weak` at `D̂ = 0`, `Re a₂ = 0` is exactly
  `K̂₂K̂₄ = 0`.

Model boundary.
* One synchronous machine, the linearized one-axis model of Heffron–Phillips at an operating
  point in the state `(Δδ, Δω, ΔE'_q)`, in this order; continuous time, linear, periodic; constant
  field voltage and mechanical torque (no AVR, exciter, PSS, damper windings, stator transients,
  saturation, network or multi-machine dynamics); `K₁` pumped as `K₁ + κ cos Ωt`
  (`Synchronous.FluxDecayPumped.Model`, `H, ω₀, K₃, T'_{d0}, Ω > 0`), read stroboscopically over
  the pump period (discrete time, no ports).
* Zero damping `D = 0` and a one-way field coupling `K₂K₄ = 0`; every `K₁`, pump depth and
  frequency; for the data models every `ε`. Only the attractive sentences are decided here:
  whether the machine is Lyapunov stable (the swing multipliers on the unit circle and
  semisimple) or unstable (a swing multiplier outside, inside the tongue) depends on
  `|tr Φ_S(T, 0)|`. On the centre's edge `d'² = (η̂ν)²/16` at `s' = 0`, `κ = 0` it is decided in
  `theorem/PowerSystem/Synchronous/FluxDecayCentreEdge.lean` (`d' < 0` Lyapunov stable, `d' > 0`
  unstable); inside the centre and below it, it is not stated.
* `Re a₂ = 0` with both couplings nonzero (`Driven`, `Converse`: `κ ≠ 0`, `d' = 0`): with
  `η̂ν ≠ 0` it lies below the centre and is first-order unstable
  (`FluxDecayParametric.Driven.firstOrder_unstable`); with `η̂ = 0` it is the degenerate point of
  the centre's edge, Lyapunov stable and not attractive
  (`theorem/PowerSystem/Synchronous/FluxDecayCentreEdge.lean`, which also decides the rest of
  the centre's edge `d'² = (η̂ν)²/16` at `s' = 0` for `κ ≠ 0`).

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Model
boundary: "zero first-order damping with `Re a₂ = 0` (`K̂₂K̂₄ = 0`, resp. `κd' = 0`)");
`Periodic.not_schurStable_of_trace_zero_subsystem`, `Synchronous.FluxDecayPumped.den_attractive`,
`FluxDecayPumpedCases.weak_zeroDamping_data`, `FluxDecayPumpedCases.driven_zeroDamping_data`,
`FluxDecayPumpedCases.converse_zeroDamping_data`; W. G. Heffron, R. A. Phillips, AIEE Trans.
PAS-71 (1952); F. P. deMello, C. Concordia, IEEE Trans. PAS-88 (1969); P. Kundur, *Power System
Stability and Control* (1994) §12.3.

Results.
* `swingMatrix`, `swingEmbed`, `swingProj`, `swingProj_mul_swingEmbed` — the swing subsystem.
* `swing_invariant`, `swing_quotient` — the swing coordinates as an invariant subspace
  (`K₄ = 0`) or a quotient (`K₂ = 0`) at `D = 0`.
* `decoupled_multiplier` — a Floquet multiplier `|μ| ≥ 1` (`|μ| = 1` if non-real), no Schur
  stability.
* `driven_sD_kappa_eq_zero_iff`, `converse_sD_coupK_eq_zero_iff` — `s' = 0 ∧ κ = 0` in the
  model data.

Corrections.
None: an extension (the `Re a₂ = 0` part of zero first-order damping with a vanishing coupling).

Family and connection conclusions.
* `decoupled_not_mem_den`, `weak_decoupled_not_mem_den`, `driven_decoupled_not_mem_den`,
  `converse_decoupled_not_mem_den`: these machines satisfy no attractive sentence (nor sampled
  contraction) of `Synchronous.FluxDecayPumped.family`.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayDecoupled

open Matrix TMIO
open powerlib.Synchronous.FluxDecayParametric (Params Weak Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecayPumped (family Model weakPumped drivenPumped conversePumped)
open powerlib.Synchronous.FluxDecayThirdOrder (drivenKappa)

/-! ## The swing subsystem -/

/-- The swing matrix `S(t) = [[0, ω₀], [−K₁(t)/(2H), 0]]` of an undamped pumped machine. -/
def swingMatrix (x : Model) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, x.p.ω₀; -((x.p.K₁ + x.κ * Real.cos (x.Ω * t)) / (2 * x.p.H)), 0]

/-- The embedding `(Δδ, Δω) ↦ (Δδ, Δω, 0)`. -/
def swingEmbed : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- The projection `(Δδ, Δω, ΔE'_q) ↦ (Δδ, Δω)`. -/
def swingProj : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]

@[tmio M, powerlib_domain] theorem swingProj_mul_swingEmbed : swingProj * swingEmbed = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swingProj, swingEmbed, Matrix.mul_apply, Fin.sum_univ_three]

/-- **The swing coordinates as an invariant subspace.** With `D = 0` and `K₄ = 0` the plane
`ΔE'_q = 0` is invariant and the machine acts there as the swing matrix: `A(t) E = E S(t)`. -/
@[tmio M, powerlib_domain] theorem swing_invariant (x : Model) (hD : x.p.D = 0)
    (hK : x.p.K₄ = 0) (t : ℝ) :
    x.stateMatrix t * swingEmbed = swingEmbed * swingMatrix x t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Model.stateMatrix, Model.machine, Params.pumped, Params.stateMatrix, swingEmbed,
      swingMatrix, Matrix.mul_apply, Fin.sum_univ_three, hD, hK]
  ring

/-- **The swing coordinates as a quotient.** With `D = 0` and `K₂ = 0` the coordinates
`(Δδ, Δω)` evolve on their own: `R A(t) = S(t) R`. -/
@[tmio M, powerlib_domain] theorem swing_quotient (x : Model) (hD : x.p.D = 0)
    (hK : x.p.K₂ = 0) (t : ℝ) :
    swingProj * x.stateMatrix t = swingMatrix x t * swingProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Model.stateMatrix, Model.machine, Params.pumped, Params.stateMatrix, swingProj,
      swingMatrix, Matrix.mul_apply, Fin.sum_univ_three, hD, hK]
  ring

/-- **The undamped machine with a one-way field coupling has a multiplier on or outside the unit
circle.** For `D = 0` and `K₂K₄ = 0` the swing subsystem has trace zero, so its monodromy has
determinant one, and one of its multipliers, a multiplier of the machine, has `|μ| ≥ 1`, with
`|μ| = 1` if it is non-real: the monodromy is not Schur stable
(`Periodic.not_schurStable_of_trace_zero_subsystem`). -/
@[tmio M, powerlib_domain] theorem decoupled_multiplier (x : Model) (hD : x.p.D = 0)
    (hK : x.p.K₂ * x.p.K₄ = 0) :
    (∃ μ ∈ spectrum ℂ (x.monodromy.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ ∧ (μ.im ≠ 0 → ‖μ‖ = 1)) ∧
      ¬ LTI.SchurStable x.monodromy := by
  have hSc : Continuous (swingMatrix x) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [swingMatrix] <;> fun_prop
  have hSP : Function.Periodic (swingMatrix x) x.period := by
    intro t
    have hΩ := x.Ω_pos.ne'
    have e : x.Ω * (t + x.period) = x.Ω * t + 2 * Real.pi := by
      unfold Model.period
      field_simp
    simp only [swingMatrix, e, Real.cos_add_two_pi]
  have htr : ∀ t, (swingMatrix x t).trace = 0 := fun t => by
    simp [swingMatrix, Matrix.trace_fin_two]
  have hsub : ((∀ t, x.stateMatrix t * swingEmbed = swingEmbed * swingMatrix x t) ∧
      swingProj * swingEmbed = 1) ∨
      ((∀ t, swingProj * x.stateMatrix t = swingMatrix x t * swingProj) ∧
        swingProj * swingEmbed = 1) := by
    rcases mul_eq_zero.1 hK with h2 | h4
    · exact Or.inr ⟨swing_quotient x hD h2, swingProj_mul_swingEmbed⟩
    · exact Or.inl ⟨swing_invariant x hD h4, swingProj_mul_swingEmbed⟩
  exact Periodic.not_schurStable_of_trace_zero_subsystem x.continuous_stateMatrix hSc
    x.period_pos x.stateMatrix_periodic hSP htr hsub

/-- **The undamped machine with a one-way field coupling satisfies no attractive sentence.** For
every pumped flux-decay machine with `D = 0` and `K₂K₄ = 0` (any `K₁`, pump depth and
frequency), no attractive sentence and no sampled contraction holds
(`decoupled_multiplier`, `Synchronous.FluxDecayPumped.den_attractive`). -/
@[tmio TM, powerlib_domain] theorem decoupled_not_mem_den (x : Model) (hD : x.p.D = 0)
    (hK : x.p.K₂ * x.p.K₄ = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (x ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% FluxDecayPumped.den_attractive hP)]
  exact (decoupled_multiplier x hD hK).2

/-! ## The data models -/

/-- **The weak-coupling machines with zero damping and a one-way coupling.** For `D̂ = 0` and
`K̂₂K̂₄ = 0` (zero first-order damping with `Re a₂ = −ω₀K₃K̂₂K̂₄τ/(4Hm) = 0`,
`FluxDecayPumpedCases.weak_zeroDamping_data`) the pumped machine satisfies no attractive sentence,
for every `ε`. -/
@[tmio TM, powerlib_domain] theorem weak_decoupled_not_mem_den (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh = 0)
    (h24 : f.K2h * f.K4h = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive)
    (ε : ℝ) :
    connection% (weakPumped f hH hω hK hT hν ε ∉ family.den (.flow P)) :=
  decoupled_not_mem_den (weakPumped f hH hω hK hT hν ε)
    (by simp [weakPumped, Weak.params, hD])
    (by
      show ε * f.K2h * (ε * f.K4h) = 0
      rw [show ε * f.K2h * (ε * f.K4h) = ε ^ 2 * (f.K2h * f.K4h) by ring, h24, mul_zero])
    hP

/-- **Zero first-order damping with a vanishing flux-decay gain (driven field).** With
`H, ω₀, K₃ > 0`: `s' = 0` and `κ = 0` exactly when `D̂ = 0` and `K₄K̂₂ = 0`. -/
@[tmio M, powerlib_domain] theorem driven_sD_kappa_eq_zero_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) :
    (f.sD = 0 ∧ drivenKappa f = 0) ↔ (f.Dh = 0 ∧ f.K₄ * f.K2h = 0) := by
  have hm := f.mden_pos
  have hκ : drivenKappa f = 0 ↔ f.K₄ * f.K2h = 0 := by
    rw [FluxDecayThirdOrder.drivenKappa]
    constructor
    · intro h
      have h' : f.ω₀ * f.K₃ * (f.K₄ * f.K2h) = 0 := by
        have := (div_eq_zero_iff.1 h).resolve_right (by positivity)
        linear_combination this
      exact (mul_eq_zero.1 h').resolve_left (by positivity)
    · intro h
      rw [show f.ω₀ * f.K₃ * f.K₄ * f.K2h = f.ω₀ * f.K₃ * (f.K₄ * f.K2h) by ring, h, mul_zero,
        zero_div]
  have hs : f.sD = f.Dh / (4 * f.H) + drivenKappa f * f.tau := by
    rw [Driven.sD, FluxDecayThirdOrder.drivenKappa]
    field_simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, hκ.1 h2⟩
    rw [hs, h2, zero_mul, add_zero] at h1
    exact (div_eq_zero_iff.1 h1).resolve_right (by positivity)
  · rintro ⟨h1, h2⟩
    have h2' := hκ.2 h2
    exact ⟨by rw [hs, h2', h1]; simp, h2'⟩

/-- **The driven-field machines with zero damping and a vanishing flux-decay gain.** For
`D̂ = 0` and `K₄K̂₂ = 0` (`s' = 0`, `κ = 0`, `driven_sD_kappa_eq_zero_iff`; then
`Re a₂ = −2κντ³d'/m = 0`, `FluxDecayPumpedCases.driven_zeroDamping_data`) the pumped machine
satisfies no attractive sentence, for every `ε`. -/
@[tmio TM, powerlib_domain] theorem driven_decoupled_not_mem_den (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh = 0)
    (h24 : f.K₄ * f.K2h = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive)
    (ε : ℝ) :
    connection% (drivenPumped f hH hω hK hT hν ε ∉ family.den (.flow P)) :=
  decoupled_not_mem_den (drivenPumped f hH hω hK hT hν ε)
    (by simp [drivenPumped, Driven.params, hD])
    (by
      show ε * f.K2h * f.K₄ = 0
      rw [show ε * f.K2h * f.K₄ = ε * (f.K₄ * f.K2h) by ring, h24, mul_zero])
    hP

/-- **Zero first-order damping with a vanishing flux-decay gain (converse).** With
`H, ω₀, K₃ > 0`: `s' = 0` and `κ = 0` (`κ = FluxDecayConverse.Converse.coupK`) exactly
when `D̂ = 0` and `K₂K̂₄ = 0`. -/
@[tmio M, powerlib_domain] theorem converse_sD_coupK_eq_zero_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) :
    (f.sD = 0 ∧ f.coupK = 0) ↔ (f.Dh = 0 ∧ f.K₂ * f.K4h = 0) := by
  have hm := f.mden_pos
  have hκ : f.coupK = 0 ↔ f.K₂ * f.K4h = 0 := by
    rw [Converse.coupK]
    constructor
    · intro h
      have h' : f.ω₀ * f.K₃ * (f.K₂ * f.K4h) = 0 := by
        have := (div_eq_zero_iff.1 h).resolve_right (by positivity)
        linear_combination this
      exact (mul_eq_zero.1 h').resolve_left (by positivity)
    · intro h
      rw [show f.ω₀ * f.K₂ * f.K₃ * f.K4h = f.ω₀ * f.K₃ * (f.K₂ * f.K4h) by ring, h, mul_zero,
        zero_div]
  have hs : f.sD = f.Dh / (4 * f.H) + f.coupK * f.tau := by
    rw [Converse.sD, Converse.coupK]
    field_simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, hκ.1 h2⟩
    rw [hs, h2, zero_mul, add_zero] at h1
    exact (div_eq_zero_iff.1 h1).resolve_right (by positivity)
  · rintro ⟨h1, h2⟩
    have h2' := hκ.2 h2
    exact ⟨by rw [hs, h2', h1]; simp, h2'⟩

/-- **The converse machines with zero damping and a vanishing flux-decay gain.** For `D̂ = 0` and
`K₂K̂₄ = 0` (`s' = 0`, `κ = 0`, `converse_sD_coupK_eq_zero_iff`; then `Re a₂ = 0`,
`FluxDecayPumpedCases.converse_zeroDamping_data`) the pumped machine satisfies no attractive
sentence, for every `ε`. -/
@[tmio TM, powerlib_domain] theorem converse_decoupled_not_mem_den (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh = 0)
    (h24 : f.K₂ * f.K4h = 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive)
    (ε : ℝ) :
    connection% (conversePumped f hH hω hK hT hν ε ∉ family.den (.flow P)) :=
  decoupled_not_mem_den (conversePumped f hH hω hK hT hν ε)
    (by simp [conversePumped, Converse.params, hD])
    (by
      show f.K₂ * (ε * f.K4h) = 0
      rw [show f.K₂ * (ε * f.K4h) = ε * (f.K₂ * f.K4h) by ring, h24, mul_zero])
    hP

end powerlib.Synchronous.FluxDecayDecoupled
