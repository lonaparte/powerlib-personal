import theorem.PowerSystem.Synchronous.FluxDecayPumpedCases
import theorem.ParametricResonance.ThreeStateFifthOrder
import theorem.ParametricResonance.ForcedOrbitCriticalMultipliers

/-! # The pumped flux-decay machine at its doubly degenerate points: unstable at fifth order

`theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` reduces the pumped driven-field and
converse machines at their doubly degenerate points (`d' = 0`, `48κν²τ³ = 7s'(1 + 9ν²τ²)`, on
the first-order boundary `s'² + d'² = (η̂ν)²/16`, `s' > 0`) to the first nonvanishing coefficient
`κₖ`, `k ≥ 3`, of the critical exponent of the modal core
(`FluxDecayPumpedCases.driven_doublyDegenerate_mem_den_iff`), and leaves its sign open. This file
decides it.

* The driven-field machine (`driven_doublyDegenerate_kappa_four`): its modal core is the
  same-row core `fullB 0 0 2ν [−1/τ] (srA (η̂ν) ρ) (srB s' b ρ)` of
  `ThreeStateFifthOrder.sr_fifth_order` (`b = ω₀K̂₂/(2Hν)`, `ρ = K₃K₄ντ/m`), and the doubly
  degenerate condition is `7s'(l² + 9ν²) = 24bρν²` (`l = −1/τ`, `bρ = 2κτ`): `κ₃ = 0` (on the
  first-order boundary the fourth-order quantity is a multiple of the third-order one,
  `ThreeStateFifthOrder.sr_harmK3`) and
  `κ₄ = 5π s'⁵(5 + 13ν²τ²)/(4608ν⁵(1 + 25ν²τ²)) > 0`.
* The verdict (`driven_doublyDegenerate_unstable`): for all small `ε > 0` the pumped
  driven-field machine is unstable and satisfies no attractive sentence: the conditional verdict
  of `FluxDecayPumpedCases.driven_doublyDegenerate_mem_den_iff` at `k = 4`, now unconditional.
* The converse machine (`converse_doublyDegenerate_unstable`): rescaling the flux `E' = εE` maps
  the converse machine (`K₂` fixed, `K₄ = εK̂₄`) to the driven-field machine with `K̂₂ = K₂`,
  `K₄ = K̂₄` (`K₂/μ`, `μK₄` under `E' = μE`, `μ = 1/ε`): the state matrices are similar by the
  constant `diag(1, 1, ε)` for every `ε ≠ 0`, the monodromy matrices are similar, and the doubly
  degenerate points correspond (the same `s'`, `d'`, `κ`). The converse machine at its doubly
  degenerate points is therefore unstable for all small `ε > 0` as well. The coefficients
  `FluxDecayPumpedCases.converseKappaCoeff` of its own modal core are not evaluated here
  (numerically, exact rational evaluation of the harmonic recursion at sampled points: `κ₀ … κ₃ = 0`
  and the same `κ₄`, a research note).

Model boundary.
* One synchronous machine, the linearized one-axis model of Heffron–Phillips at an operating
  point in the state `(Δδ, Δω, ΔE'_q)`, in this order; continuous time, linear, periodic; constant
  field voltage and mechanical torque (no AVR, exciter, PSS, damper windings, stator transients,
  saturation, network or multi-machine dynamics); `K₁` pumped as `K₁ + κ cos Ωt`
  (`Synchronous.FluxDecayPumped.Model`, `H, ω₀, K₃, T'_{d0}, Ω > 0`), read stroboscopically over
  the pump period (discrete time, no ports).
* The distinguished limits `FluxDecayParametric.Driven` and `FluxDecayConverse.Converse` at `ε`,
  pump frequency `2ν`, at the doubly degenerate points (`d' = 0`, `48κν²τ³ = 7s'(1 + 9ν²τ²)`,
  `s'² + d'² = (η̂ν)²/16`, `s' > 0`, `H, ω₀, K₃, T'_{d0}, ν > 0`); verdicts for all sufficiently
  small `ε > 0`.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Model
boundary: "the sign of the first nonvanishing `κₖ` at the doubly degenerate points (no closed
form of `κ₃` or beyond)"); `ThreeStateFifthOrder.sr_fifth_order`,
`FluxDecayPumpedCases.driven_doublyDegenerate_kappa`,
`FluxDecayPumpedCases.driven_doublyDegenerate_mem_den_iff`,
`FluxDecayPumpedCases.driven_boundary_all_orders`, `BlockAveraging.transition_conj`,
`ForcedOrbitCritical.spectrum_conj_eq`, `Synchronous.FluxDecayPumped.mem_den_unstable`,
`Synchronous.FluxDecayPumped.den_attractive`; W. G. Heffron, R. A. Phillips, AIEE Trans. PAS-71
(1952); P. Kundur, *Power System Stability and Control* (1994) §12.3.

Results.
* `driven_doublyDegenerate_kappa_four` — `κ₃ = 0` and `κ₄ > 0` in closed form.

Family and connection conclusions.
* `driven_doublyDegenerate_unstable`, `converse_doublyDegenerate_unstable`: at the doubly
  degenerate points the pumped machines are unstable and satisfy no attractive sentence.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayDoublyDegenerate

open Matrix TMIO Filter Topology Complex
open powerlib.Synchronous.FluxDecayParametric (Params Weak Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecayPumped (family drivenPumped conversePumped)
open powerlib.Synchronous.FluxDecayThirdOrder (drivenKappa)
open powerlib.Synchronous.FluxDecayPumpedCases (drivenKappaCoeff)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.BlockAveraging (modalP modalQ)
open powerlib.ParametricResonance.ThreeStateThirdOrder (srA srB)

/-! ## The driven-field machine -/

section DrivenSec

variable (f : Driven)

/-- The modal core of the driven-field machine at its doubly degenerate points is the same-row
core on its doubly degenerate set. -/
@[tmio M, powerlib_domain] private theorem driven_dd_data (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) :
    (∀ k, drivenKappaCoeff f k = BlockAllOrders.frameKappa (BlockAveraging.FzcB 0 0 (2 * f.ν)
      (2 * Real.pi / (2 * f.ν)) !![f.fieldPole] (srA (f.ηh * f.ν) f.coupRho)
      (srB f.sD f.coupB f.coupRho)) (2 * Real.pi / (2 * f.ν))
        (BlockAveraging.expS !![f.fieldPole] (2 * Real.pi / (2 * f.ν))) k) ∧
    (f.ηh * f.ν) ^ 2 = 16 * f.sD ^ 2 ∧
    7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) = 24 * f.coupB * f.coupRho * f.ν ^ 2 ∧
    f.fieldPole < 0 := by
  have hH0 : f.H ≠ 0 := hH.ne'
  have hν0 : f.ν ≠ 0 := hν.ne'
  have htau : f.tau ≠ 0 := hτ.ne'
  have hm : 0 < f.mden := by unfold Driven.mden; positivity
  have hmB : modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec =
      srB f.sD f.coupB f.coupRho := by
    rw [f.modalB_eq hν0 hω hH0, hd, srB]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hmA : (modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ) = srA (f.ηh * f.ν) f.coupRho := by
    rw [f.modalA_eq hν0 hω]; rfl
  have e : 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) - 24 * f.coupB * f.coupRho * f.ν ^ 2 =
      (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) - 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3) /
        f.tau ^ 2 := by
    simp only [Driven.fieldPole, Driven.coupB, Driven.coupRho, drivenKappa]
    rw [show f.K₃ * f.Td0 = f.tau from rfl]
    field_simp
    ring
  refine ⟨fun k => by rw [drivenKappaCoeff, hmA, hmB], by rw [hd] at hb; linarith, ?_, ?_⟩
  · have : (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) - 48 * drivenKappa f * f.ν ^ 2 *
        f.tau ^ 3) / f.tau ^ 2 = 0 := by rw [hk, sub_self, zero_div]
    linarith
  · rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ

/-- **The doubly degenerate points of the driven-field family: `κ₃ = 0` and `κ₄ > 0`.** On the
first-order boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`, where
`κ₀ = κ₁ = κ₂ = 0` (`FluxDecayPumpedCases.driven_doublyDegenerate_kappa`), the next coefficients
of the critical exponent of the modal core are `κ₃ = 0` and
`κ₄ = 5π s'⁵(5 + 13ν²τ²)/(4608ν⁵(1 + 25ν²τ²)) > 0` (`ThreeStateFifthOrder.sr_fifth_order` with
`l = −1/τ`). -/
@[tmio M, powerlib_domain] theorem driven_doublyDegenerate_kappa_four (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) :
    drivenKappaCoeff f 3 = 0 ∧
    drivenKappaCoeff f 4 = 5 * Real.pi * f.sD ^ 5 * (5 + 13 * f.ν ^ 2 * f.tau ^ 2) /
      (4608 * f.ν ^ 5 * (1 + 25 * f.ν ^ 2 * f.tau ^ 2)) ∧
    0 < drivenKappaCoeff f 4 := by
  obtain ⟨hκ, h1, h2, hl⟩ := driven_dd_data f hH hω hν hτ hb hd hk
  obtain ⟨k0, k4, kpos, -⟩ := ThreeStateFifthOrder.sr_fifth_order hν hl hs h1 h2
  have htau : f.tau ≠ 0 := hτ.ne'
  have hν0 : f.ν ≠ 0 := hν.ne'
  refine ⟨by rw [hκ]; exact k0 3 (by norm_num), ?_, by rw [hκ, k4]; exact kpos⟩
  rw [hκ, k4, Driven.fieldPole, show f.K₃ * f.Td0 = f.tau from rfl]
  have h25 : 0 < 1 + 25 * f.ν ^ 2 * f.tau ^ 2 := by positivity
  field_simp

/-- **The driven-field machines at the doubly degenerate point: unstable.** On the first-order
boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`, for all small `ε > 0` the
pumped machine satisfies no attractive sentence and is unstable: the first nonvanishing
coefficient is `κ₄ > 0` (`driven_doublyDegenerate_kappa_four`,
`FluxDecayPumpedCases.driven_doublyDegenerate_mem_den_iff` at `k = 4`). -/
@[tmio TM, powerlib_domain] theorem driven_doublyDegenerate_unstable (f : Driven)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∉ family.den (.flow P) ∧
        drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨k3, -, k4⟩ :=
    driven_doublyDegenerate_kappa_four f hH hω.ne' hν (mul_pos hK hT) hs hb hd hk
  have h := FluxDecayPumpedCases.driven_doublyDegenerate_mem_den_iff f hH hω hK hT hν hs hb hd hk
    (k := 4) (fun j h3 h4 => by interval_cases j; exact k3) k4.ne' hP
  unfold powerlib.TMIO.Statement at h
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, fun ε h0 h1 =>
    ⟨fun hm => absurd ((h ε h0 h1).1.mp hm) (not_lt.2 k4.le), (h ε h0 h1).2 k4⟩⟩

end DrivenSec

/-! ## The converse machine is the driven-field machine with a rescaled flux -/

section ConverseSec

variable (f : Converse)

/-- The driven-field machine with `K̂₂ = K₂` and `K₄ = K̂₄` of a converse machine. -/
private def toDriven : Driven :=
  ⟨f.H, f.ω₀, f.ν, f.K₃, f.K4h, f.Td0, f.Dh, f.K₂, f.dh, f.ηh⟩

@[tmio M, powerlib_domain] private theorem toDriven_data :
    (toDriven f).sD = f.sD ∧ (toDriven f).dD = f.dD ∧ drivenKappa (toDriven f) = f.coupK ∧
      (toDriven f).tau = f.tau ∧ (toDriven f).ηh = f.ηh ∧ (toDriven f).ν = f.ν ∧
      (toDriven f).H = f.H ∧ (toDriven f).ω₀ = f.ω₀ ∧ (toDriven f).K₃ = f.K₃ ∧
      (toDriven f).Td0 = f.Td0 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Driven.sD, Converse.sD, toDriven, Driven.tau, Converse.tau, Driven.mden,
      Converse.mden]
    ring
  · simp only [Driven.dD, Converse.dD, toDriven, Driven.tau, Converse.tau, Driven.mden,
      Converse.mden]
    ring
  · simp only [drivenKappa, Converse.coupK, toDriven, Driven.tau, Converse.tau, Driven.mden,
      Converse.mden]
    ring

/-- The flux rescaling: `A_conv(ε, t) = diag(1, 1, ε) A_driv(ε, t) diag(1, 1, 1/ε)`. -/
@[tmio M, powerlib_domain] private theorem converse_stateMatrix_conj {ε : ℝ} (hε : ε ≠ 0)
    (t : ℝ) :
    (f.machine ε t).stateMatrix = !![1, 0, 0; 0, 1, 0; 0, 0, ε] *
      ((toDriven f).machine ε t).stateMatrix * !![1, 0, 0; 0, 1, 0; 0, 0, 1 / ε] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.stateMatrix, Converse.machine, Converse.params, Driven.machine, Driven.params,
      toDriven, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

/-- Similar periodic state matrices have similar monodromy matrices: Floquet instability of the
driven-field machine is Floquet instability of the converse machine. -/
@[tmio M, powerlib_domain] private theorem converse_floquetUnstable (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) {ε : ℝ} (hε : 0 < ε)
    (h : Periodic.FloquetUnstable (fun t => ((toDriven f).machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν))) :
    Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) := by
  have hτ : 0 < (toDriven f).K₃ * (toDriven f).Td0 := mul_pos hK hT
  obtain ⟨hQP, hPQ, -⟩ := (toDriven f).modal hν.ne' hω.ne' hτ
  set P := modalP (toDriven f).rightVec Weak.fieldVec
  set Q := modalQ (toDriven f).leftVec (toDriven f).fieldLeft
  set D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => ((toDriven f).machine ε t).stateMatrix
  set F := fun t => Q * D t * P with hF
  have hDc : Continuous D := by
    have h := FluxDecayPumped.Model.continuous_stateMatrix
      (drivenPumped (toDriven f) hH hω hK hT hν ε)
    refine h.congr fun t => ?_
    exact congrArg Params.stateMatrix
      (FluxDecayPumped.drivenPumped_machine (toDriven f) hH hω hK hT hν ε t)
  have hFc : Continuous F := (continuous_const.matrix_mul hDc).matrix_mul continuous_const
  have hDF : ∀ t, D t = P * F t * Q := fun t => by
    simp only [hF, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
    rw [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  set S : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, ε]
  set Si : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1 / ε]
  have hSSi : S * Si = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Si, Matrix.mul_apply, Fin.sum_univ_three,
      hε.ne']
  have hSiS : Si * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Si, Matrix.mul_apply, Fin.sum_univ_three,
      hε.ne']
  have hCF : ∀ t, (f.machine ε t).stateMatrix = (S * P) * F t * (Q * Si) := fun t => by
    rw [converse_stateMatrix_conj f hε.ne' t]
    change S * D t * Si = _
    rw [hDF t]
    simp only [Matrix.mul_assoc]
  have hT0 : (0 : ℝ) ≤ 2 * Real.pi / (2 * f.ν) := by positivity
  have hP1 : (S * P) * (Q * Si) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ, Matrix.one_mul, hSSi]
  have hQ1 : (Q * Si) * (S * P) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Si, hSiS, Matrix.one_mul, hQP]
  have hmC : Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0
      = (S * P) * Periodic.transition F (2 * Real.pi / (2 * f.ν)) 0 * (Q * Si) := by
    rw [Periodic.monodromy, zero_add, funext hCF]
    exact BlockAveraging.transition_conj hFc hP1 hQ1 hT0
  have hmD : Periodic.monodromy D (2 * Real.pi / (2 * f.ν)) 0
      = P * Periodic.transition F (2 * Real.pi / (2 * f.ν)) 0 * Q := by
    rw [Periodic.monodromy, zero_add, funext hDF]
    exact BlockAveraging.transition_conj hFc hPQ hQP hT0
  obtain ⟨ρ, hρ, h1⟩ := h
  refine ⟨ρ, ?_, h1⟩
  change ρ ∈ spectrum ℂ ((Periodic.monodromy D (2 * Real.pi / (2 * f.ν)) 0).map
    (algebraMap ℝ ℂ)) at hρ
  rw [hmD, ForcedOrbitCritical.spectrum_conj_eq hPQ hQP] at hρ
  rw [hmC, ForcedOrbitCritical.spectrum_conj_eq hP1 hQ1]
  exact hρ

/-- **The converse machines at the doubly degenerate point: unstable.** On the first-order
boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)` (`κ = coupK`), for all small
`ε > 0` the pumped converse machine satisfies no attractive sentence and is unstable: under the
flux rescaling `E' = εE` it is the driven-field machine with `K̂₂ = K₂`, `K₄ = K̂₄` at its doubly
degenerate point (similar monodromy matrices), whose first nonvanishing coefficient is `κ₄ > 0`
(`driven_doublyDegenerate_kappa_four`, `FluxDecayPumpedCases.driven_boundary_all_orders`). -/
@[tmio TM, powerlib_domain] theorem converse_doublyDegenerate_unstable (f : Converse)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∉ family.den (.flow P) ∧
        conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨esD, edD, eκ, eτ, eη, eν, eH, eω, eK, eT⟩ := toDriven_data f
  have hτ : 0 < (toDriven f).K₃ * (toDriven f).Td0 := mul_pos hK hT
  have hν' : 0 < (toDriven f).ν := hν
  obtain ⟨k3, -, k4⟩ := driven_doublyDegenerate_kappa_four (toDriven f) hH hω.ne' hν' hτ
    (by rw [esD]; exact hs) (by rw [esD, edD, eη, eν]; exact hb) (by rw [edD]; exact hd)
    (by rw [eκ, eν, eτ, esD]; exact hk)
  obtain ⟨k0, k1, k2⟩ := FluxDecayPumpedCases.driven_doublyDegenerate_kappa (toDriven f) hH
    hω.ne' hν' hτ (by rw [esD]; exact hs) (by rw [esD, edD, eη, eν]; exact hb)
    (by rw [edD]; exact hd) (by rw [eκ, eν, eτ, esD]; exact hk)
  obtain ⟨hverd, -⟩ := FluxDecayPumpedCases.driven_boundary_all_orders (toDriven f) hH hω.ne'
    hν' hτ (by rw [esD]; exact hs) (by rw [esD, edD, eη, eν]; exact hb)
  have hk4 : ∀ j < 4, drivenKappaCoeff (toDriven f) j = 0 := fun j hj => by
    interval_cases j
    exacts [k0, k1, k2, k3]
  obtain ⟨e, he, hun⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 ((hverd 4 hk4).2 k4)
  refine ⟨e, he, fun ε h0 h1 => ?_⟩
  have hu := converse_floquetUnstable f hH hω hK hT hν h0 (hun ⟨h0, h1⟩)
  have hB : ∀ t, (conversePumped f hH hω hK hT hν ε).stateMatrix t =
      (f.machine ε t).stateMatrix := fun t =>
    congrArg Params.stateMatrix (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)
  have hu' : Periodic.FloquetUnstable (conversePumped f hH hω hK hT hν ε).stateMatrix
      (conversePumped f hH hω hK hT hν ε).period := by
    rw [show (conversePumped f hH hω hK hT hν ε).stateMatrix =
      fun t => (f.machine ε t).stateMatrix from funext hB]
    exact hu
  refine ⟨fun hm => ?_, (connection_proof% FluxDecayPumped.mem_den_unstable _ hu')⟩
  rw [(connection_proof% FluxDecayPumped.den_attractive hP)] at hm
  exact Periodic.not_schurStable_of_floquetUnstable hu' hm

end ConverseSec

end powerlib.Synchronous.FluxDecayDoublyDegenerate
