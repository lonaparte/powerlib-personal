import theorem.ParametricResonance.ThreeStateThirdOrder
import theorem.PowerSystem.Synchronous.FluxDecayConverse

/-! # The flux-decay machine at 2:1 on its degenerate boundaries: the third order

`theorem/PowerSystem/Synchronous/FluxDecayParametric.lean` and
`theorem/PowerSystem/Synchronous/FluxDecayConverse.lean` decide the linearized one-axis
(flux-decay) machine with the synchronizing coefficient pumped at `2ν` on its first-order boundary
at second order: by the sign of `fieldMixed` (`Weak`) and by the sign of `−d'` (`Driven`,
`Converse`). The cases `fieldMixed = 0` and `d' = 0` were left to the next order. This file
decides them through `BlockThirdOrderClosedForm.physical_transfer` and the three-state cores of
`theorem/ParametricResonance/ThreeStateThirdOrder.lean`: the modal core of each family is one of
those cores (`weak_modalA`, `weak_modalB`; the modal matrices of `Driven.modalB_eq`,
`Converse.modalB_eq` at `d' = 0`).

* Weak field coupling (`weak_thirdOrder_boundary`). On the double boundary
  `D̂² + 16H²d̂²ν² = H²η̂²ν²`, `D̂ > 0`, `fieldMixed = 0`: `D̂τ + 4Hd̂ ≠ 0` (`τ = K₃T'_{d0}`) and
  `thirdK = η̂²(16H²d̂²ν² + 3D̂²)/(2048H²) + η̂⁶H²τ²ν⁴/(4096(4Hd̂ + D̂τ)²) > 0`: the machine is
  Schur stable for all small `ε > 0`, whatever the field couplings.
* Driven field (`driven_thirdOrder_boundary`) and the converse limit
  (`converse_thirdOrder_boundary`). On `s'² + d'² = (η̂ν)²/16`, `s' > 0`, `d' = 0`:
  `thirdK = s'³(7s'(1 + 9ν²τ²) − 48κν²τ³)/(16ν²(1 + 9ν²τ²))`, `κ = ω₀K₃K₄K̂₂/(4Hm)`
  (`drivenKappa`), resp. `κ = ω₀K₂K₃K̂₄/(4Hm)` (`Converse.coupK`), `m = 1 + ν²τ²`; the sign of
  `7s'(1 + 9ν²τ²) − 48κν²τ³` decides (Schur stable / Floquet unstable). With
  `s' = D̂/(4H) + κτ` the decisive quantity is `7(1 + 9ν²τ²)D̂/(4H) + κτ(7 + 15ν²τ²)`.

Model boundary.
* One synchronous machine, the linearized one-axis model of Heffron–Phillips at an operating
  point in the state `(Δδ, Δω, ΔE'_q)`, constant field voltage (no AVR, exciter, PSS, damper
  windings, network or saturation), `K₁` pumped as `K₁(1 + η cos 2νt)`
  (`FluxDecayParametric.Params`); the families `FluxDecayParametric.Weak`,
  `FluxDecayParametric.Driven`, `FluxDecayConverse.Converse` with `H > 0`, `ν > 0`, `ω₀ ≠ 0`,
  `K₃T'_{d0} > 0`; Floquet statements for `(machine ε t).stateMatrix`, period `2π/(2ν)`, for all
  sufficiently small `ε > 0`.
* The degenerate boundaries `fieldMixed = 0` (`Weak`) and `d' = 0` (`Driven`, `Converse`) on the
  first-order boundary with positive first-order damping. Not covered here: points where the
  third-order quantity vanishes as well (`7s'(1 + 9ν²τ²) = 48κν²τ³`), decided by the first
  nonvanishing higher coefficient in `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean`
  (`driven_doublyDegenerate_mem_den_iff`, `converse_doublyDegenerate_mem_den_iff`); the location
  of the multipliers themselves.
* The machine is a data model (as `ParametricSwing`'s `Params`); its third-order verdicts are
  read as sentences of the pumped family `Synchronous.FluxDecayPumped.family` in
  `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` (`weak_mem_den_iff`,
  `driven_mem_den_iff`, `converse_mem_den_iff`). No connection between families or
  representations is stated here, so no scaffold is involved.

Source: W. G. Heffron, R. A. Phillips, AIEE Trans. PAS-71 (1952); F. P. deMello, C. Concordia,
IEEE Trans. PAS-88 (1969); P. Kundur, *Power System Stability and Control* (1994) §12.3 (the
coefficients `K₁ … K₄`, the flux-decay block `K₃/(1 + sK₃T'_{d0})`); the open items of
`theorem/PowerSystem/Synchronous/FluxDecayParametric.lean` (Model boundary: "`fieldMixed = 0`,
`d′ = 0` (next order)") and `theorem/PowerSystem/Synchronous/FluxDecayConverse.lean` ("`d′ = 0`
on the boundary (next order)"); `BlockThirdOrderClosedForm.physical_transfer`,
`ThreeStateThirdOrder.wk_third_order`, `ThreeStateThirdOrder.sr_third_order`,
`ThreeStateThirdOrder.cv_third_order`.

Results.
* `weak_modalB`, `weak_modalA`, `weak_thirdOrder_boundary` — the weakly coupled family on
  `fieldMixed = 0`: always stable.
* `drivenKappa`, `driven_thirdOrder_boundary` — the driven-field family on `d' = 0`.
* `converse_thirdOrder_boundary` — the converse family on `d' = 0`.

Corrections and sharpenings.
* On `fieldMixed = 0` the weakly coupled machine is stable: the third-order quantity is a sum of
  two positive terms; the boundary point `fieldMixed = 0` belongs to the stable side.
* On `d' = 0` the field mode, absent from the second-order verdict, decides at third order
  through `κ` and the third-harmonic factor `1 + 9ν²τ² = τ²|λ₃ − 3jν|²`: with a positive
  flux-decay damping torque and nonnegative mechanical damping (`κ > 0`, `D̂ ≥ 0`) the point is
  stable; it is unstable when a negative mechanical damping is compensated at first order by a
  large flux-decay damping torque (`48κν²τ³ > 7s'(1 + 9ν²τ²)`). Both limits (`Driven`,
  `Converse`) obey the same law with `K₄K̂₂ ↔ K₂K̂₄`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers) of the selected machine
model.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayThirdOrder

open Complex Matrix Filter Topology
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open powerlib.ParametricResonance
open powerlib.ParametricResonance.BlockAveraging (physJ modalP modalQ)
open powerlib.ParametricResonance.BlockThirdOrderClosedForm (coreData thirdK physical_transfer)
open powerlib.ParametricResonance.ThreeStateThirdOrder
open powerlib.Synchronous.FluxDecayParametric
open powerlib.Synchronous.FluxDecayConverse

/-! ## The weakly coupled family on `fieldMixed = 0` -/

section WeakSec

variable (f : Weak)

@[tmio M, powerlib_domain] private theorem weak_pole_neg (hτ : 0 < f.K₃ * f.Td0) :
    f.fieldPole < 0 := by
  rw [Weak.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ

/-- The modal constant part of the weakly coupled family is the core `wkB` with
`d = d̂ν`, `y = −D̂/(2H)`, `b = ω₀K̂₂/(2Hν)`, `g = −K̂₄/T'_{d0}`. -/
@[tmio M, powerlib_domain] theorem weak_modalB :
    f.modalB = wkB (f.dh * f.ν) (-(f.Dh / (2 * f.H))) (f.ω₀ * f.K2h / (2 * f.H * f.ν))
      (-(f.K4h / f.Td0)) := by
  rw [Weak.modalB, wkB]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- The modal modulation of the weakly coupled family is the core `wkA` with `a = η̂ν`. -/
@[tmio M, powerlib_domain] theorem weak_modalA : f.modalA = wkA (f.ηh * f.ν) := rfl

set_option maxHeartbeats 4000000 in
/-- **The weakly coupled flux-decay machine on `fieldMixed = 0` is stable at third order.** On
the first-order boundary `D̂² + 16H²d̂²ν² = H²η̂²ν²` with `D̂ > 0` where the second-order quantity
vanishes, `fieldMixed = 0`: `D̂τ + 4Hd̂ ≠ 0` (`τ = K₃T'_{d0}`), the third-order quantity of the
modal core is
`thirdK = η̂²(16H²d̂²ν² + 3D̂²)/(2048H²) + η̂⁶H²τ²ν⁴/(4096(4Hd̂ + D̂τ)²) > 0`, and every Floquet
multiplier of the family lies inside the unit circle for all small `ε > 0`. -/
@[tmio M, powerlib_domain] theorem weak_thirdOrder_boundary (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hD : 0 < f.Dh)
    (hb : f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2)
    (hf : f.fieldMixed = 0) :
    f.Dh * (f.K₃ * f.Td0) + 4 * f.H * f.dh ≠ 0 ∧
      thirdK (coreData (2 * f.ν) !![f.fieldPole] f.modalA f.modalB) =
        f.ηh ^ 2 * (16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 + 3 * f.Dh ^ 2) / (2048 * f.H ^ 2) +
          f.ηh ^ 6 * f.H ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ν ^ 4 /
            (4096 * (4 * f.H * f.dh + f.Dh * (f.K₃ * f.Td0)) ^ 2) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))
          0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hH0 : f.H ≠ 0 := hH.ne'
  have hν0 : f.ν ≠ 0 := hν.ne'
  have hK3 : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT0 : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hl := weak_pole_neg f hτ
  have hy : -(f.Dh / (2 * f.H)) < 0 := by
    have : 0 < f.Dh / (2 * f.H) := by positivity
    linarith
  have h1 : (f.ηh * f.ν) ^ 2 = 4 * (-(f.Dh / (2 * f.H))) ^ 2 + 16 * (f.dh * f.ν) ^ 2 := by
    field_simp
    linear_combination (-4 : ℝ) * hb
  have h2 : (f.ηh * f.ν) ^ 2 * (f.dh * f.ν) * (f.fieldPole ^ 2 + f.ν ^ 2) =
      16 * (f.ω₀ * f.K2h / (2 * f.H * f.ν)) * (-(f.K4h / f.Td0)) * f.ν *
        (2 * (f.dh * f.ν) * f.fieldPole + f.ν * (-(f.Dh / (2 * f.H)))) := by
    have e : (f.ηh * f.ν) ^ 2 * (f.dh * f.ν) * (f.fieldPole ^ 2 + f.ν ^ 2) -
        16 * (f.ω₀ * f.K2h / (2 * f.H * f.ν)) * (-(f.K4h / f.Td0)) * f.ν *
          (2 * (f.dh * f.ν) * f.fieldPole + f.ν * (-(f.Dh / (2 * f.H)))) =
        -(32 * f.ν * ((f.K₃ * f.Td0) ^ 2 * f.ν ^ 2 + 1) / (f.K₃ * f.Td0) ^ 2) * f.fieldMixed := by
      simp only [Weak.fieldMixed, Weak.fieldPole]
      field_simp
      ring
    rw [hf, mul_zero] at e
    linarith
  obtain ⟨hw, hKe, hst⟩ := wk_third_order hν hl hy h1 h2
  have hw' : f.Dh * (f.K₃ * f.Td0) + 4 * f.H * f.dh ≠ 0 := by
    intro h
    apply hw
    simp only [Weak.fieldPole]
    field_simp
    linear_combination (-(f.ν) : ℝ) * h
  refine ⟨hw', ?_, ?_⟩
  · rw [weak_modalA, weak_modalB, hKe]
    have hη : f.ηh ^ 2 = (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2) / (f.H ^ 2 * f.ν ^ 2) := by
      field_simp; linear_combination -hb
    have h4 : 4 * f.H * f.dh + f.Dh * (f.K₃ * f.Td0) ≠ 0 := by
      intro h; apply hw'; linear_combination h
    have e2 : 2 * (f.dh * f.ν) * f.fieldPole + f.ν * -(f.Dh / (2 * f.H)) =
        -(f.ν * (4 * f.H * f.dh + f.Dh * (f.K₃ * f.Td0))) / (2 * f.H * (f.K₃ * f.Td0)) := by
      simp only [Weak.fieldPole]; field_simp; ring
    have e3 : f.dh * f.ν * f.fieldPole + f.ν * -(f.Dh / (2 * f.H)) / 2 =
        -(f.ν * (4 * f.H * f.dh + f.Dh * (f.K₃ * f.Td0))) / (4 * f.H * (f.K₃ * f.Td0)) := by
      simp only [Weak.fieldPole]; field_simp; ring
    have h5 : 4 * f.dh * f.H + f.Dh * f.K₃ * f.Td0 ≠ 0 := by
      intro h; apply h4; linear_combination h
    rw [e2, e3, show f.ηh ^ 6 = (f.ηh ^ 2) ^ 3 by ring, hη]
    field_simp
    ring
  · obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν0 hω
    have hA0 : modalQ f.leftVec Weak.fieldVec * f.critMatrix * modalP f.rightVec Weak.fieldVec =
        fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
      rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
    have ht := (physical_transfer (by linarith : (0 : ℝ) < 2 * f.ν) hPQ hQP !![f.fieldPole] hA0
      f.shiftMatrix f.pumpMatrix).1
    rw [f.modalA_eq hν0 hω, f.modalB_eq hν0 hω, weak_modalA, weak_modalB] at ht
    filter_upwards [ht hst] with ε hε
    rw [show (fun t => (f.machine ε t).stateMatrix) =
        physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
      funext fun t => f.machine_stateMatrix hH0 hω ε t]
    exact hε

end WeakSec

/-! ## The driven-field family on `d' = 0` -/

section DrivenSec

variable (f : Driven)

/-- The flux-decay gain `κ = ω₀K₃K₄K̂₂/(4Hm)` of the driven-field family
(`s' = D̂/(4H) + κτ`, `d' = d̂ν + κ/ν`; `b ρ = 2κτ` for the modal couplings). -/
def drivenKappa : ℝ := f.ω₀ * f.K₃ * f.K₄ * f.K2h / (4 * f.H * f.mden)

@[tmio M, powerlib_domain] private theorem driven_pole_neg (hτ : 0 < f.K₃ * f.Td0) :
    f.fieldPole < 0 := by
  rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ

@[tmio M, powerlib_domain] private theorem driven_mden_pos : 0 < f.mden := by
  rw [Driven.mden]; positivity

set_option maxHeartbeats 4000000 in
/-- **The driven-field machine on `d' = 0`, decided at third order.** On the first-order
boundary `s'² + d'² = (η̂ν)²/16` with `s' > 0` and `d' = 0` (where the second-order verdict, the
sign of `−d'`, is silent; `s' = sD`, `d' = dD`, `τ = K₃T'_{d0}`, `κ = drivenKappa`): the modal core
is the same-row core `ThreeStateThirdOrder.srA`, `srB` and
`thirdK = s'³(7s'(1 + 9ν²τ²) − 48κν²τ³)/(16ν²(1 + 9ν²τ²))`; `48κν²τ³ < 7s'(1 + 9ν²τ²)` puts every
Floquet multiplier inside the unit circle and `48κν²τ³ > 7s'(1 + 9ν²τ²)` gives Floquet
instability, for all small `ε > 0`. The field enters through the third-harmonic factor
`1 + 9ν²τ² = τ²|λ₃ − 3jν|²`. -/
@[tmio M, powerlib_domain] theorem driven_thirdOrder_boundary (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0) :
    thirdK (coreData (2 * f.ν) !![f.fieldPole] (srA (f.ηh * f.ν) f.coupRho)
        (srB f.sD f.coupB f.coupRho)) =
      f.sD ^ 3 * (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) -
        48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3) / (16 * f.ν ^ 2 * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) ∧
      (48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 < 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))
            0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) < 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν))) := by
  have hH0 : f.H ≠ 0 := hH.ne'
  have hν0 : f.ν ≠ 0 := hν.ne'
  have hK3 : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT0 : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hm := driven_mden_pos f
  have hl := driven_pole_neg f hτ
  have h1 : (f.ηh * f.ν) ^ 2 = 16 * f.sD ^ 2 := by rw [hd] at hb; linarith
  obtain ⟨hKe, hst, hun⟩ := sr_third_order (b := f.coupB) (ρ := f.coupRho) hν hl hs h1
  have htau : f.tau ≠ 0 := hτ.ne'
  have e : 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) - 24 * f.coupB * f.coupRho * f.ν ^ 2 =
      (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) - 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3) /
        f.tau ^ 2 := by
    simp only [Driven.fieldPole, Driven.coupB, Driven.coupRho, drivenKappa]
    rw [show f.K₃ * f.Td0 = f.tau from rfl]
    field_simp
    ring
  have hden : f.fieldPole ^ 2 + 9 * f.ν ^ 2 = (1 + 9 * f.ν ^ 2 * f.tau ^ 2) / f.tau ^ 2 := by
    simp only [Driven.fieldPole]
    rw [show f.K₃ * f.Td0 = f.tau from rfl]
    field_simp
  have hKe' : thirdK (coreData (2 * f.ν) !![f.fieldPole] (srA (f.ηh * f.ν) f.coupRho)
      (srB f.sD f.coupB f.coupRho)) =
      f.sD ^ 3 * (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) -
        48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3) /
          (16 * f.ν ^ 2 * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) := by
    rw [hKe, e, hden]
    have h9 : 0 < 1 + 9 * f.ν ^ 2 * f.tau ^ 2 := by positivity
    field_simp
  have hmB : modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec =
      srB f.sD f.coupB f.coupRho := by
    rw [f.modalB_eq hν0 hω hH0, hd, srB]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hmA : (modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ) = srA (f.ηh * f.ν) f.coupRho := by
    rw [f.modalA_eq hν0 hω]; rfl
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν0 hω hτ
  have hA0 : modalQ f.leftVec f.fieldLeft * f.critMatrix * modalP f.rightVec Weak.fieldVec =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨t1, t2⟩ := physical_transfer (by linarith : (0 : ℝ) < 2 * f.ν) hPQ hQP !![f.fieldPole]
    hA0 f.shiftMatrix f.pumpMatrix
  rw [hmA, hmB] at t1 t2
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH0 hω ε t
  refine ⟨hKe', fun hp => ?_, fun hn => ?_⟩
  · have hp' : 24 * f.coupB * f.coupRho * f.ν ^ 2 < 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) := by
      have : 0 < 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) -
          24 * f.coupB * f.coupRho * f.ν ^ 2 := by
        rw [e]; exact div_pos (by linarith) (by positivity)
      linarith
    filter_upwards [t1 (hst hp')] with ε hε
    rw [hfun]; exact hε
  · have hn' : 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) < 24 * f.coupB * f.coupRho * f.ν ^ 2 := by
      have : 7 * f.sD * (f.fieldPole ^ 2 + 9 * f.ν ^ 2) -
          24 * f.coupB * f.coupRho * f.ν ^ 2 < 0 := by
        rw [e]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    filter_upwards [t2 (hun hn')] with ε hε
    rw [hfun]; exact hε

end DrivenSec

/-! ## The converse family on `d' = 0` -/

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
/-- `cvK` under the parametrization of the converse family (abstract form): with
`m = 1 + ν²τ²`, `κ = W k₄/(4m)` and `a² = 16s²`,
`cvK = s³(7s(1 + 9ν²τ²) − 48κν²τ³)/(16ν²(1 + 9ν²τ²))`. -/
@[tmio T, powerlib_foundation] private theorem cvK_converse (s W k4 τ ν a : ℝ) (hτ : 0 < τ)
    (hν : 0 < ν) (h1 : a ^ 2 = 16 * s ^ 2) :
    cvK a (-(W * τ ^ 2 / (2 * (1 + ν ^ 2 * τ ^ 2))))
      (-(2 * (W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2))) * τ))
      (-(2 * (s - W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2)) * τ)))
      (W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2)) * W * τ ^ 3 / (1 + ν ^ 2 * τ ^ 2))
      (W * τ * (s - W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2)) * τ) / (ν * (1 + ν ^ 2 * τ ^ 2)))
      (-(k4 / τ)) (2 * (W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2))) * τ) (-1 / τ) ν =
      s ^ 3 * (7 * s * (1 + 9 * ν ^ 2 * τ ^ 2) -
        48 * (W * k4 / (4 * (1 + ν ^ 2 * τ ^ 2))) * ν ^ 2 * τ ^ 3) /
        (16 * ν ^ 2 * (1 + 9 * ν ^ 2 * τ ^ 2)) := by
  have hm : 0 < 1 + ν ^ 2 * τ ^ 2 := by positivity
  have h9 : 0 < 1 + 9 * ν ^ 2 * τ ^ 2 := by positivity
  have h4 : a ^ 4 = 256 * s ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, h1]; ring
  rw [cvK, h4, h1]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  field_simp
  ring

section ConverseSec

variable (f : Converse)

@[tmio M, powerlib_domain] private theorem converse_pole_neg (hτ : 0 < f.K₃ * f.Td0) :
    f.fieldPole < 0 := by
  rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ

@[tmio M, powerlib_domain] private theorem converse_mden_pos : 0 < f.mden := by
  rw [Converse.mden]; positivity

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The converse machine on `d' = 0`, decided at third order.** On the first-order boundary
`s'² + d'² = (η̂ν)²/16` with `s' > 0` and `d' = 0` (`s' = sD`, `d' = dD`, `τ = K₃T'_{d0}`,
`κ = coupK = ω₀K₂K₃K̂₄/(4Hm)`): the modal core is `ThreeStateThirdOrder.cvA`, `cvB` (the pump also
reaches the pair through the field mode's angle component `v₀ = fieldAngle`), the second-order
quantity vanishes identically there, and
`thirdK = s'³(7s'(1 + 9ν²τ²) − 48κν²τ³)/(16ν²(1 + 9ν²τ²))` — the same law as for the driven-field
family with `K₄K̂₂` replaced by `K₂K̂₄`: `48κν²τ³ < 7s'(1 + 9ν²τ²)` puts every Floquet multiplier
inside the unit circle and `48κν²τ³ > 7s'(1 + 9ν²τ²)` gives Floquet instability, for all small
`ε > 0`. -/
@[tmio M, powerlib_domain] theorem converse_thirdOrder_boundary (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0) :
    thirdK (coreData (2 * f.ν) !![f.fieldPole] (cvA (f.ηh * f.ν) f.fieldAngle)
        (cvB (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
          (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
          (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
          (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau))) =
      f.sD ^ 3 * (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) -
        48 * f.coupK * f.ν ^ 2 * f.tau ^ 3) / (16 * f.ν ^ 2 * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) ∧
      (48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 < 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))
            0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) < 48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν))) := by
  have hH0 : f.H ≠ 0 := hH.ne'
  have hν0 : f.ν ≠ 0 := hν.ne'
  have hK3 : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT0 : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hm := converse_mden_pos f
  have hl := converse_pole_neg f hτ
  have htau : 0 < f.tau := hτ
  -- the converse parameters in abstract form
  set W := f.ω₀ * f.K₂ / f.H with hW
  set k4 := f.K₃ * f.K4h with hk4
  have hκ : f.coupK = W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2)) := by
    simp only [Converse.coupK, Converse.mden, hW, hk4]; field_simp
  have hsD : f.Dh / (4 * f.H) = f.sD - f.coupK * f.tau := by
    simp only [Converse.sD, Converse.coupK]; ring
  have h1 : (f.ηh * f.ν) ^ 2 = 16 * f.sD ^ 2 := by rw [hd] at hb; linarith
  have hxy : -(2 * f.coupK * f.tau) + -(f.Dh / (2 * f.H)) = -(2 * f.sD) := by
    have : f.Dh / (2 * f.H) = 2 * (f.Dh / (4 * f.H)) := by field_simp; ring
    rw [this, hsD]; ring
  have hc : f.fieldAngle = -(W * f.tau ^ 2 / (2 * (1 + f.ν ^ 2 * f.tau ^ 2))) := by
    simp only [Converse.fieldAngle, Converse.mden, hW]; field_simp
  have hy : -(f.Dh / (2 * f.H)) =
      -(2 * (f.sD - W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2)) * f.tau)) := by
    rw [← hκ, ← hsD]; field_simp; ring
  have hb0 : f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden) =
      W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2)) * W * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2) := by
    rw [← hκ]; simp only [Converse.mden, hW]; field_simp
  have hb1 : f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden) =
      W * f.tau * (f.sD - W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2)) * f.tau) /
        (f.ν * (1 + f.ν ^ 2 * f.tau ^ 2)) := by
    rw [← hκ]; simp only [Converse.mden, hW]; field_simp
  have hg : -(f.K4h / f.Td0) = -(k4 / f.tau) := by
    simp only [hk4, Converse.tau]; field_simp
  have hl' : f.fieldPole = -1 / f.tau := rfl
  have hx : -(2 * f.coupK * f.tau) = -(2 * (W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2))) * f.tau) := by
    rw [hκ]
  have he : 2 * f.coupK * f.tau = 2 * (W * k4 / (4 * (1 + f.ν ^ 2 * f.tau ^ 2))) * f.tau := by
    rw [hκ]
  -- the second-order quantity vanishes
  have h2 : -(f.K4h / f.Td0) * (4 * (-(2 * f.coupK * f.tau) + -(f.Dh / (2 * f.H))) *
      (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden) * f.fieldPole -
        f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden) * f.ν) -
      (f.ηh * f.ν) ^ 2 * f.fieldAngle * f.fieldPole) = 0 := by
    rw [hxy, h1, hl', hc]
    simp only [Converse.mden, hW]
    field_simp
    ring
  obtain ⟨hK, hst, hun⟩ := cv_third_order (e := 2 * f.coupK * f.tau) hν hl
    (by rw [hxy]; linarith) (by rw [hxy, h1]; ring) h2
  have hKv : cvK (f.ηh * f.ν) f.fieldAngle (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
      (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
      (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
      (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau) f.fieldPole f.ν =
      f.sD ^ 3 * (7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) -
        48 * f.coupK * f.ν ^ 2 * f.tau ^ 3) / (16 * f.ν ^ 2 * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) := by
    rw [hc, hx, hy, hb0, hb1, hg, he, hl', cvK_converse f.sD W k4 f.tau f.ν (f.ηh * f.ν) htau hν h1,
      ← hκ]
  have hmB : modalQ f.leftVec FluxDecayParametric.Weak.fieldVec * f.shiftMatrix *
      modalP f.rightVec f.fieldRight =
      cvB (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
        (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
        (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
        (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau) := by
    rw [f.modalB_eq hν0 hω hH0 hτ, hd, cvB]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hmA : (modalQ f.leftVec FluxDecayParametric.Weak.fieldVec).map (algebraMap ℝ ℂ) *
      f.pumpMatrix * (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ) =
      cvA (f.ηh * f.ν) f.fieldAngle := by
    rw [f.modalA_eq hν0 hω]; rfl
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν0 hω hH0 hτ
  have hA0 : modalQ f.leftVec FluxDecayParametric.Weak.fieldVec * f.critMatrix *
      modalP f.rightVec f.fieldRight =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨t1, t2⟩ := physical_transfer (by linarith : (0 : ℝ) < 2 * f.ν) hPQ hQP !![f.fieldPole]
    hA0 f.shiftMatrix f.pumpMatrix
  rw [hmA, hmB] at t1 t2
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH0 hω ε t
  have h9 : 0 < 16 * f.ν ^ 2 * (1 + 9 * f.ν ^ 2 * f.tau ^ 2) := by positivity
  refine ⟨hK.trans hKv, fun hp => ?_, fun hn => ?_⟩
  · have hp' : 0 < cvK (f.ηh * f.ν) f.fieldAngle (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
        (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
        (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
        (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau) f.fieldPole f.ν := by
      rw [hKv]
      exact div_pos (mul_pos (pow_pos hs 3) (by linarith)) h9
    filter_upwards [t1 (hst hp')] with ε hε
    rw [hfun]; exact hε
  · have hn' : cvK (f.ηh * f.ν) f.fieldAngle (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
        (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
        (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
        (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau) f.fieldPole f.ν < 0 := by
      rw [hKv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hs 3) (by linarith)) h9
    filter_upwards [t2 (hun hn')] with ε hε
    rw [hfun]; exact hε

end ConverseSec

end powerlib.Synchronous.FluxDecayThirdOrder
