import theorem.PowerSystem.Synchronous.OneAxisFieldPumped
import theorem.ParametricResonance.PolynomialFieldJets
import theorem.ParametricResonance.ThreeStateThirdOrderGeneral
import theorem.ParametricResonance.TwoStateThirdOrder

/-! # The nonlinear no-load one-axis machine at its parametric threshold

`Synchronous.OneAxisFieldPumped` decides the forced orbit of the no-load one-axis machine pumped
through its field voltage off the threshold `(ω₀VV̂)² = Θ`. This file decides the threshold itself
(`D̂ > 0`), through `ForcedOrbitSecond.smooth_orbit_boundary` for `d̂ ≠ 0` and through
`ForcedOrbitThird.smooth_orbit_boundary_third` at `d̂ = 0`.

* The second-order data vanish. The first-order displacement `k(t) = (Re{z e^{2jνt}}, V̂ cos 2νt)`
  has no angle and no speed component (`z = (0, 0, z_E)`), and along `x₀ + s k` the field and its
  Jacobian are affine in `s`: at `δ = 0` the torque vanishes, the field EMF is affine in `E'_q`
  and the field voltage enters additively, and `K₁` is affine in `E'_q` while `K₂ = K₄ = 0`.
  So `D²F(q₀)[k, k] = 0` and `D²(∂ₓF)(q₀)[k, k] = 0` (`PolynomialField.fderiv_of_affine_line`);
  with `A₀' z = 0` the second-order forcing `h₂` vanishes (`smH2_point`), `y₂ = 0` and the
  second-order part of the variational matrix is `A₂ = 0` (`smB2_point`). Likewise
  `D³F(q₀)[k, k, k] = 0` and `D³(∂ₓF)(q₀)[k, k, k] = 0`: the third-order forcing vanishes, `y₃ = 0`
  and `A₃ = 0` (`smH3_point`, `smB3_point`).
* The modulation in modal coordinates is the pumped synchronizing torque alone:
  `Q A₁ P = [[0, 0], [a, 0]] ⊕ 0` with `a = ω₀Vz_E/(2Hν(X'_d + X_e))` (`modal_smA1`), and at no
  load `Q A₀' P` has no coupling between the swing pair and the field pole
  (`FluxDecayParametric.Weak.modalB_eq` with `K̂₂ = K̂₄ = 0`). The field pole drops out
  (`BlockCoreClosedForm.couplingP`, `couplingN` vanish) and the decisive quantity is that of a
  damped, detuned Mathieu pair with the complex pump `a`
  (`BlockCoreClosedForm.critMixed`, `BlockCoreClosedForm.mixedDet_effSecond`):
  `Δ = T d̂(D̂²/(16H²) + d̂²ν² − 3|a|²/32)`, `T = π/ν`, and on the threshold
  `|a|² = (D̂² + 16H²d̂²ν²)/H²`, so
  `Δ = −π d̂ (D̂² + 16H²d̂²ν²)/(32H²ν)` (`orbitMixed_threshold`).
* At `d̂ = 0`, where `Δ = 0`, all corrections vanish and the third-order quantity is that of the
  pumped pair core alone (`TwoStateThird.physThird_eq_thirdK`,
  `ThreeStateThirdOrderGeneral.pair_core_third`): `Δ₃ = T² thirdK = 7π²D̂⁴/(4096H⁴ν⁴) > 0`
  (`physThird_threshold`).
* Verdict (`orbit_at_threshold`): at `(ω₀VV̂)² = Θ`, `D̂ > 0`, for all small `ε > 0` the forced
  orbit exists; it is locally exponentially stable for `d̂ ≤ 0` (swing frequency at or above half
  the pump frequency) and unstable for `d̂ > 0`, as for Mathieu's equation on its first-order
  boundary.

Model boundary.
* The instance of `Synchronous.OneAxisFieldPumped` (`NoLoad`): no load, field voltage
  `E_fd0 + εV̂ cos 2νt`, damping `εD̂`, detuning `εd̂` through `A₀' = Weak.shiftMatrix`;
  `H, ω₀, T'_{d0}, V, ν > 0`, `X'_d + X_e`, `X_q + X_e`, `X_d + X_e > 0`; statements for all
  sufficiently small `ε > 0`, solutions near the forced orbit (deviation coordinates).
* At the threshold with `D̂ > 0`. Not covered: `D̂ ≤ 0` on the threshold, a loaded machine
  (`K₂`, `K₄ ≠ 0`: the field pole couples to the swing pair and the field is no longer affine
  along `k`).

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldPumped.lean` (Model
boundary: "the threshold itself"); `ForcedOrbitSecond.smooth_orbit_boundary`,
`ForcedOrbitThird.smooth_orbit_boundary_third`, `ForcedOrbitThird.smH3`, `ForcedOrbitThird.smB3`,
`ForcedOrbitSecond.smH2`, `ForcedOrbitSecond.smB2`, `BlockCoreClosedForm.mixedDet_effSecond`,
`BlockCoreClosedForm.critMixed`, `FluxDecayParametric.Weak.modalB_eq`,
`FluxDecayParametric.Weak.modalA_eq`, `FluxDecayParametric.Weak.secondOrder_boundary` (the same
Mathieu verdict `−d̂` for the linear weak-coupling family without field couplings); Nayfeh–Mook,
*Nonlinear Oscillations*, Ch. 5.

Results.
* `smH2_point`, `smB2_point`, `smH3_point`, `smB3_point` — the second- and third-order data of
  the no-load machine vanish.
* `modal_smA1` — the modulation in modal coordinates.
* `orbitMixed_threshold` — the decisive second-order quantity on the threshold.
* `physThird_threshold` — the decisive third-order quantity at `d̂ = 0` on the threshold.
* `orbit_at_threshold` — the nonlinear forced orbit at the threshold.

Corrections.
None: an extension (the threshold `(ω₀VV̂)² = Θ` left open by `OneAxisFieldPumped`).

Family and connection conclusions.
None: static evidence on the nonlinear driven machine (forced orbit, local exponential stability
and instability), as in `Synchronous.OneAxisFieldPumped`.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

open Complex Matrix Filter Topology Set
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX jacX smDx smM1 smA1 harm matX_mulVec)
open powerlib.ParametricResonance.ForcedOrbitSecond (smK smH2 smB2 orbitMixed)
open powerlib.ParametricResonance.ForcedOrbitThird (smH3 smB3)
open powerlib.ParametricResonance.RemainderThird (physThird)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight modalP modalQ expS shiftRe
  shiftIm)
open powerlib.ParametricResonance.BlockCoreClosedForm (blockMixed critMixed couplingP couplingN
  antiShift fundSkew projC upPlus upMinus lowMinus lowThree)
open Transform (complexSymm)
open powerlib.Synchronous.FluxDecayParametric (Weak Limit)

namespace NoLoad

variable (m : NoLoad)

/-- Along a displacement `k` with no angle and no speed component the field is affine:
`F(x₀ + s k) = s (0, 0, (k_w − k_E (X_d + X_e)/(X'_d + X_e))/T'_{d0})`. -/
@[tmio M, powerlib_domain] private theorem field_line (ha : m.Xd' + m.Xe ≠ 0)
    (k : (Fin 3 → ℝ) × ℝ) (h0 : k.1 0 = 0) (h1 : k.1 1 = 0) (s : ℝ) :
    m.field (m.point + s • k) =
      0 + s • ![0, 0, (k.2 - k.1 2 * ((m.Xd + m.Xe) / (m.Xd' + m.Xe))) / m.Td0] := by
  rw [m.field_apply]
  funext i
  fin_cases i <;>
    simp [point, h0, h1, OneAxis.Machine.torque, OneAxis.Machine.currentQ,
      OneAxis.Machine.fieldEMF, OneAxis.Machine.currentD, Efd0, machine]
  field_simp
  ring

/-- Along such a displacement the Jacobian is affine: only `K₁` varies, through `E'_q`. -/
@[tmio M, powerlib_domain] private theorem matX_line (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (k : (Fin 3 → ℝ) × ℝ)
    (h0 : k.1 0 = 0) (s : ℝ) :
    matX m.field (m.point + s • k) = matX m.field m.point +
      s • !![0, 0, 0; -(m.V / (2 * m.H * (m.Xd' + m.Xe)) * k.1 2), 0, 0; 0, 0, 0] := by
  rw [(m.machine 0).matX_inputField ha hq hH hT, (m.machine 0).matX_inputField ha hq hH hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [point, h0, FluxDecayParametric.Params.stateMatrix, OneAxis.Machine.linParams,
      OneAxis.Machine.K₁, OneAxis.Machine.K₂, OneAxis.Machine.K₄, machine]
  field_simp
  ring

/-- The first-order displacement `k(t)` of the instance has no angle and no speed component. -/
@[tmio M, powerlib_domain] private theorem smK_zero (ω t : ℝ) :
    (smK m.z m.Vh ω t).1 0 = 0 ∧ (smK m.z m.Vh ω t).1 1 = 0 := by
  simp [smK, harm, z]

/-- Along `k(t)` the field has no second and no third derivative at `q₀`. -/
@[tmio M, powerlib_domain] private theorem field_jets (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (ω t : ℝ) :
    fderiv ℝ (fderiv ℝ m.field) m.point (smK m.z m.Vh ω t) (smK m.z m.Vh ω t) = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ m.field)) m.point (smK m.z m.Vh ω t) (smK m.z m.Vh ω t)
        (smK m.z m.Vh ω t) = 0 := by
  obtain ⟨h0, h1⟩ := m.smK_zero ω t
  have h := (PolynomialField.fderiv_of_affine_line ((m.machine 0).contDiff_inputField ha hq)
    (m.field_line ha _ h0 h1) 0).2
  rw [zero_smul, add_zero] at h
  exact h

/-- Along `k(t)` the Jacobian is affine: `∂ₓF(x₀ + s k) = ∂ₓF(x₀) + s L` (only `K₁` varies). -/
@[tmio M, powerlib_domain] private theorem jacX_affine (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω t : ℝ) :
    ContDiff ℝ 3 (jacX m.field) ∧ ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), ∀ s : ℝ,
      jacX m.field (m.point + s • smK m.z m.Vh ω t) = jacX m.field m.point + s • L := by
  obtain ⟨h0, -⟩ := m.smK_zero ω t
  set k := smK m.z m.Vh ω t with hk
  set M1 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 0, 0; -(m.V / (2 * m.H * (m.Xd' + m.Xe)) * k.1 2), 0, 0; 0, 0, 0] with hM1
  refine ⟨(((m.machine 0).contDiff_inputField ha hq (n := 4)).fderiv_right (m := 3)
    (by norm_num)).clm_comp contDiff_const, LinearMap.toContinuousLinearMap (Matrix.toLin' M1),
    fun s => ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have e : ∀ q, jacX m.field q v = matX m.field q *ᵥ v := fun q => by
    rw [matX_mulVec]; rfl
  rw [_root_.add_apply, _root_.smul_apply, e, e,
    m.matX_line ha hq hH hT k h0 s, Matrix.add_mulVec, Matrix.smul_mulVec]
  rfl

/-- **The second-order forcing vanishes**: `D²F(q₀)[k, k] = 0` (the field is affine along `k`)
and `A₀' z = 0` (the damping and the detuning act on the speed equation through `δ` and `ω`,
which `z` does not move), so `h₂ = 0` and the second-order response is `y₂ = 0`. -/
@[tmio M, powerlib_domain] theorem smH2_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (ω t : ℝ) : smH2 m.field m.point m.Vh ω m.weak.shiftMatrix m.z t = 0 := by
  rw [smH2, (m.field_jets ha hq ω t).1, smul_zero, zero_add]
  funext i
  fin_cases i <;>
    simp [Weak.shiftMatrix, weak, z, harm, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **The second-order part of the Jacobian vanishes**: `D²(∂ₓF)(q₀)[k, k] = 0` (the Jacobian is
affine along `k`), so `A₂ = D_x(∂ₓF)(q₀)[y₂] + ½ D²(∂ₓF)(q₀)[k, k] = 0` for `y₂ = 0`. -/
@[tmio M, powerlib_domain] theorem smB2_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω t : ℝ) : smB2 m.field m.point m.Vh ω m.z t = 0 := by
  obtain ⟨hJ, L, hl⟩ := m.jacX_affine ha hq hH hT ω t
  have h := (PolynomialField.fderiv_of_affine_line hJ hl 0).2.1
  rw [zero_smul, add_zero] at h
  rw [smB2, h]
  simp

/-- **The third-order forcing vanishes** for `y₂ = 0`: `D³F(q₀)[k, k, k] = 0`, so
`h₃ = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, (y₂, 0)] + A₀' y₂ = 0` and the third-order response is
`y₃ = 0`. -/
@[tmio M, powerlib_domain] theorem smH3_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (ω t : ℝ) : smH3 m.field m.point m.Vh ω m.weak.shiftMatrix m.z (fun _ => 0) t = 0 := by
  rw [smH3, (m.field_jets ha hq ω t).2]
  simp only [smul_zero, Prod.mk_zero_zero, map_zero, Matrix.mulVec_zero, add_zero]

/-- **The third-order part of the Jacobian vanishes** for `y₂ = 0`: `D³(∂ₓF)(q₀)[k, k, k] = 0`,
so `A₃ = D_x(∂ₓF)(q₀)[y₃] + ⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, (y₂, 0)] = 0` for
`y₂ = y₃ = 0`. -/
@[tmio M, powerlib_domain] theorem smB3_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω t : ℝ) :
    smB3 m.field m.point m.Vh ω m.z (fun _ => 0) t = 0 := by
  obtain ⟨hJ, L, hl⟩ := m.jacX_affine ha hq hH hT ω t
  have h := (PolynomialField.fderiv_of_affine_line hJ hl 0).2.2
  rw [zero_smul, add_zero] at h
  rw [smB3, h]
  simp only [smul_zero, zero_add, Prod.mk_zero_zero, map_zero, ContinuousLinearMap.toLinearMap_zero]

/-- **The modulation in modal coordinates**: the pumped synchronizing torque acts on the swing pair
alone, `Q A₁ P = [[0, 0], [a, 0]] ⊕ 0` with `a = ω₀Vz_E/(2Hν(X'_d + X_e))` (no modulated coupling
to the field pole at no load). -/
@[tmio M, powerlib_domain] theorem modal_smA1 (hω : m.ω₀ ≠ 0) (hν : m.ν ≠ 0)
    (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) :
    (modalQ m.weak.leftVec Limit.fieldVec).map (algebraMap ℝ ℂ) *
        smA1 m.field m.point m.Vh m.z * (modalP m.weak.rightVec Limit.fieldVec).map
          (algebraMap ℝ ℂ) =
      fromBlocks !![0, 0; ((m.ω₀ * m.V / (2 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * m.zE, 0]
        0 0 0 := by
  have hν' : (m.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (m.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  have hH' : (m.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have ha' : ((m.Xd' + m.Xe : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast at ha'
  rw [m.smA1_point ha hq hH hT]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modalQ, modalP, BlockAveraging.basisQ, BlockAveraging.basisP, BlockAveraging.critQ,
      BlockAveraging.critP, Limit.fieldVec, Limit.leftVec, Limit.rightVec, weak, z,
      Matrix.mul_apply, Fin.sum_univ_three, -Complex.ofReal_div, -Complex.ofReal_mul]
  field_simp
  push_cast
  field_simp

/-- **The pump on the threshold**: `|a|² = 16 |g/2|² = 16 |λ₁|² = 16((D̂/(4H))² + (d̂ν)²)` for
`a = ω₀Vz_E/(2Hν(X'_d + X_e))` (`modal_smA1`, `norm_pump_sq`, `shift_norm_sq`). -/
@[tmio M, powerlib_domain] private theorem norm_pump_threshold (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hthr : (m.ω₀ * m.V * m.Vh) ^ 2 = m.threshold) :
    ‖((m.ω₀ * m.V / (2 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * m.zE‖ ^ 2 =
      16 * ((m.Dh / (4 * m.H)) ^ 2 + (m.dh * m.ν) ^ 2) := by
  obtain ⟨-, -, -, -, -, hL, hR⟩ := m.instance_data hH hω hT hV ha hq hd hν
  set P := modalP m.weak.rightVec Limit.fieldVec with hP
  set Q := modalQ m.weak.leftVec Limit.fieldVec with hQ
  have hAm := m.modal_smA1 hω.ne' hν.ne' ha.ne' hq.ne' hH.ne' hT.ne'
  generalize ((m.ω₀ * m.V / (2 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * m.zE = a at hAm ⊢
  have hpu := BlockAveraging.pump_conj P Q (smA1 m.field m.point m.Vh m.z)
  -- the boundary: `|g/2|² = |λ₁|² = (D̂/(4H))² + (d̂ν)²`
  have hg : ‖physLeft Q ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ star (physRight P)) / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 + (m.dh * m.ν) ^ 2 := by
    rw [hL, hR, m.norm_pump_sq hω.ne' hν.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne', hthr,
      ← m.shift_norm_sq hH hω hd hν, m.weak.shift_eq hν.ne' hω.ne' hH.ne',
      SpecialFunctions.norm_neg_ofReal_sub_ofReal_mul_I_sq]
    simp [weak]
  have hpa : physLeft Q ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ star (physRight P)) = a * I / 2 := by
    rw [← hpu, hAm, TwoToOne.pump_left_right]
    simp
    ring
  rw [← hg, hpa, norm_div, norm_div, norm_mul, Complex.norm_I]
  norm_num
  ring

/-- **The decisive second-order quantity on the threshold.** With `y₂ = 0` and `A₂ = 0`
(`smH2_point`, `smB2_point`): on `(ω₀VV̂)² = Θ`,
`Δ = orbitMixed P Q [λ₃] 2ν A₀' A₁ A₂ = −π d̂ (D̂² + 16H²d̂²ν²)/(32H²ν)`. The field pole does not
enter: at no load neither the constant part nor the modulation couples it to the swing pair, and
`Δ` is the quantity of the damped, detuned Mathieu pair with the complex pump `a`,
`T d̂(D̂²/(16H²) + d̂²ν² − 3|a|²/32)` with `|a|²/16 = |g/2|² = |λ₁|²` on the threshold. -/
@[tmio M, powerlib_domain] theorem orbitMixed_threshold (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hthr : (m.ω₀ * m.V * m.Vh) ^ 2 = m.threshold) :
    orbitMixed (modalP m.weak.rightVec Limit.fieldVec) (modalQ m.weak.leftVec Limit.fieldVec)
        !![m.weak.fieldPole] (2 * m.ν) m.weak.shiftMatrix (smA1 m.field m.point m.Vh m.z)
        (fun t => smDx m.field m.point 0 + smB2 m.field m.point m.Vh (2 * m.ν) m.z t) =
      -(Real.pi * m.dh * (m.Dh ^ 2 + 16 * m.H ^ 2 * m.dh ^ 2 * m.ν ^ 2) /
        (32 * m.H ^ 2 * m.ν)) := by
  obtain ⟨-, -, -, -, hsr, hL, hR⟩ := m.instance_data hH hω hT hV ha hq hd hν
  set P := modalP m.weak.rightVec Limit.fieldVec with hP
  set Q := modalQ m.weak.leftVec Limit.fieldVec with hQ
  have hω2 : 0 < 2 * m.ν := by linarith
  have hA2 : (fun t => smDx m.field m.point 0 + smB2 m.field m.point m.Vh (2 * m.ν) m.z t) =
      fun _ => 0 := by
    funext t
    rw [map_zero, m.smB2_point ha.ne' hq.ne' hH.ne' hT.ne', add_zero]
  have hcrit : RemainderSecond.critIntegral (2 * m.ν) (2 * Real.pi / (2 * m.ν))
      (fun _ => Q * (0 : Matrix (Fin 3) (Fin 3) ℝ) * P) = 0 := by
    have h0 : (0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ).toBlocks₁₁ = 0 := by
      ext i j; rfl
    simp [RemainderSecond.critIntegral, h0]
  have hAm := m.modal_smA1 hω.ne' hν.ne' ha.ne' hq.ne' hH.ne' hT.ne'
  have hna := m.norm_pump_threshold hH hω hT hV ha hq hd hν hthr
  generalize ((m.ω₀ * m.V / (2 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * m.zE = a at hAm hna
  have hB := m.weak.modalB_eq hν.ne' hω.ne'
  have hsh := BlockAveraging.shift_conj P Q m.weak.shiftMatrix
  have hpu := BlockAveraging.pump_conj P Q (smA1 m.field m.point m.Vh m.z)
  have e1 : -(physLeft Q ⬝ᵥ (m.weak.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re =
      0 - shiftRe (Q * m.weak.shiftMatrix * P) := by rw [hsh]; simp
  have e2 : -(physLeft Q ⬝ᵥ (m.weak.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im =
      0 - shiftIm (Q * m.weak.shiftMatrix * P) := by rw [hsh]; simp
  set Am : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ := fromBlocks !![0, 0; a, 0] 0 0 0 with hAm'
  have hsr' : shiftRe m.weak.modalB = -(m.Dh / (4 * m.H)) := by
    simp [shiftRe, Weak.modalB, weak]; ring
  have hsi' : shiftIm m.weak.modalB = -(m.dh * m.ν) := by
    simp [shiftIm, Weak.modalB, weak]; ring
  have hpump : Element.pump Am.toBlocks₁₁ TwoToOne.left TwoToOne.right = a * I / 2 := by
    rw [TwoToOne.pump_left_right]; simp [hAm']; ring
  have hB12 : m.weak.modalB.toBlocks₁₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Weak.modalB, weak]
  have hA12 : Am.toBlocks₁₂ = 0 := toBlocks_fromBlocks₁₂ _ _ _ _
  have hcP : couplingP !![m.weak.fieldPole] Am m.weak.modalB (2 * m.ν) = 0 := by
    simp [couplingP, upPlus, upMinus, hB12, hA12]
  have hcN : couplingN !![m.weak.fieldPole] Am m.weak.modalB (2 * m.ν) = 0 := by
    simp [couplingN, upPlus, hB12, hA12]
  have hcm : critMixed (0 - shiftIm m.weak.modalB) (2 * m.ν) Am.toBlocks₁₁
      m.weak.modalB.toBlocks₁₁ =
        m.dh * ((m.Dh / (4 * m.H)) ^ 2 + (m.dh * m.ν) ^ 2 - 3 * ‖a‖ ^ 2 / 32) := by
    rw [critMixed, SecondOrder.antiPump_eq, hpump, hsi']
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp [fundSkew, antiShift, Weak.modalB, weak, hAm', Complex.mul_re, Complex.mul_im]
    field_simp
    ring
  rw [hA2, orbitMixed, hcrit, add_zero, e1, e2, ← hpu,
    BlockCoreClosedForm.mixedDet_effSecond 0 0 hω2 _ _ _ hsr, hB, hAm, blockMixed, hcP, hcN, hcm,
    hsr', hsi', hpump]
  simp [projC, antiShift]
  rw [show (‖a‖ / 2 / 2) ^ 2 = ‖a‖ ^ 2 / 16 by ring, hna]
  field_simp
  ring

/-- **The decisive third-order quantity on the threshold at zero detuning.** With
`y₂ = y₃ = 0` and `A₂ = A₃ = 0` (`smH3_point`, `smB3_point`), at `d̂ = 0` on `(ω₀VV̂)² = Θ`,
where `Δ = 0` (`orbitMixed_threshold`):
`Δ₃ = physThird P Q [λ₃] 2ν A₀' A₁ A₂ A₃ = T² thirdK = 7π²D̂⁴/(4096H⁴ν⁴)`, the quantity of the
damped Mathieu pair with the complex pump `a`, `|a|² = 16σ²`, `σ = D̂/(4H)`:
`thirdK = 7σ⁴/(16ν²)` (`TwoStateThird.physThird_eq_thirdK`,
`ThreeStateThirdOrderGeneral.pair_core_third`). -/
@[tmio M, powerlib_domain] theorem physThird_threshold (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hdh : m.dh = 0)
    (hthr : (m.ω₀ * m.V * m.Vh) ^ 2 = m.threshold) :
    physThird (modalP m.weak.rightVec Limit.fieldVec) (modalQ m.weak.leftVec Limit.fieldVec)
        !![m.weak.fieldPole] (2 * m.ν) m.weak.shiftMatrix (smA1 m.field m.point m.Vh m.z)
        (fun t => smDx m.field m.point 0 + smB2 m.field m.point m.Vh (2 * m.ν) m.z t)
        (fun t => smDx m.field m.point 0 +
          smB3 m.field m.point m.Vh (2 * m.ν) m.z (fun _ => 0) t) =
      7 * Real.pi ^ 2 * m.Dh ^ 4 / (4096 * m.H ^ 4 * m.ν ^ 4) := by
  obtain ⟨-, -, -, -, hsr, -, -⟩ := m.instance_data hH hω hT hV ha hq hd hν
  set P := modalP m.weak.rightVec Limit.fieldVec with hP
  set Q := modalQ m.weak.leftVec Limit.fieldVec with hQ
  have hω2 : 0 < 2 * m.ν := by linarith
  have hA2 : (fun t => smDx m.field m.point 0 + smB2 m.field m.point m.Vh (2 * m.ν) m.z t) =
      fun _ => 0 := by
    funext t
    rw [map_zero, m.smB2_point ha.ne' hq.ne' hH.ne' hT.ne', add_zero]
  have hA3 : (fun t => smDx m.field m.point 0 +
      smB3 m.field m.point m.Vh (2 * m.ν) m.z (fun _ => 0) t) = fun _ => 0 := by
    funext t
    rw [map_zero, m.smB3_point ha.ne' hq.ne' hH.ne' hT.ne', add_zero]
  have hAm := m.modal_smA1 hω.ne' hν.ne' ha.ne' hq.ne' hH.ne' hT.ne'
  have hna := m.norm_pump_threshold hH hω hT hV ha hq hd hν hthr
  generalize ((m.ω₀ * m.V / (2 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * m.zE = a at hAm hna
  obtain ⟨x, y⟩ := a
  have hxy : x ^ 2 + y ^ 2 = 16 * (m.Dh / (4 * m.H)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, hdh] at hna
    linarith
  have hB := m.weak.modalB_eq hν.ne' hω.ne'
  have hB0 : m.weak.modalB = fromBlocks !![0, 0; 0, -(2 * (m.Dh / (4 * m.H)))] 0 0 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Weak.modalB, weak, hdh]
    ring
  have hfo := (ThirdOrderIdentification.first_order_data (s := 0) (d := 0) hω2
    !![m.weak.fieldPole] (Q.map (algebraMap ℝ ℂ) * smA1 m.field m.point m.Vh m.z *
      P.map (algebraMap ℝ ℂ)) (Q * m.weak.shiftMatrix * P) hsr).2
  have hc := ThreeStateThirdOrderGeneral.pair_core_third hω2 m.weak.fieldPole
    (m.Dh / (4 * m.H)) x y
  rw [hAm, hB, hB0] at hfo
  rw [hA2, hA3, TwoStateThird.physThird_eq_thirdK P Q _ hω2 _ _ hsr ?hb ?hm, hAm, hB, hB0,
    hc.2, hxy]
  · field_simp
    ring
  case hb =>
    rw [hAm, hB, hB0]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have hr : (0 - shiftRe (fromBlocks !![0, 0; 0, -(2 * (m.Dh / (4 * m.H)))] 0 0 0 :
        Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)) ^ 2 +
        (0 - shiftIm (fromBlocks !![0, 0; 0, -(2 * (m.Dh / (4 * m.H)))] 0 0 0 :
          Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)) ^ 2 -
        ‖Element.pump (fromBlocks !![0, 0; (⟨x, y⟩ : ℂ), 0] 0 0 0 :
          Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ).toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^
          2 = 0 := by
      rw [TwoToOne.pump_left_right]
      simp [shiftRe, shiftIm]
      rw [show (‖(⟨x, y⟩ : ℂ)‖ / 2 / 2) ^ 2 = ‖(⟨x, y⟩ : ℂ)‖ ^ 2 / 16 by ring, hna, hdh]
      ring
    rw [hr] at hfo
    linarith
  case hm =>
    rw [hAm, hB, hB0]
    exact hc.1

/-- **The nonlinear forced orbit at the threshold.** For `D̂ > 0` and `(ω₀VV̂)² = Θ`, for all small
`ε > 0` the driven no-load machine has a periodic solution `y` (deviation from the operating
point, period `π/ν`, `‖y‖ ≤ cε`); for `d̂ ≤ 0` every solution starting close to it converges to it
exponentially, for `d̂ > 0` it is unstable from every initial time. For `d̂ ≠ 0`:
`ForcedOrbitSecond.smooth_orbit_boundary` with `y₂ = 0` and `Δ = orbitMixed_threshold`; for
`d̂ = 0`, where `Δ = 0`: `ForcedOrbitThird.smooth_orbit_boundary_third` with `y₂ = y₃ = 0` and
`Δ₃ = physThird_threshold > 0`. -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hD : 0 < m.Dh)
    (hthr : (m.ω₀ * m.V * m.Vh) ^ 2 = m.threshold) :
    ∃ c, 0 ≤ c ∧
      (m.dh ≤ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) ∧
        ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
          IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ v))
            (Ici s) →
          ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
            ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
      (0 < m.dh → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ v))
            (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨-, hPQ, hQP, hA0, hsr, hL, hR⟩ := m.instance_data hH hω hT hV ha hq hd hν
  have hz := m.forced_response hω.ne' hV.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne'
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hs : (physLeft (modalQ m.weak.leftVec Limit.fieldVec) ⬝ᵥ
      (m.weak.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP m.weak.rightVec Limit.fieldVec))).re < 0 := by
    rw [hL, hR, m.weak.shift_eq hν.ne' hω.ne' hH.ne']
    simp only [weak]
    simp [-Complex.ofReal_div, -Complex.ofReal_mul]
    linarith [div_pos hD (by linarith : (0 : ℝ) < 4 * m.H)]
  have hbd : ‖physLeft (modalQ m.weak.leftVec Limit.fieldVec) ⬝ᵥ
      (m.weak.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP m.weak.rightVec Limit.fieldVec))‖ ^ 2 =
      ‖physLeft (modalQ m.weak.leftVec Limit.fieldVec) ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ
        star (physRight (modalP m.weak.rightVec Limit.fieldVec))) / 2‖ ^ 2 := by
    rw [hL, hR, m.norm_pump_sq hω.ne' hν.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne',
      m.shift_norm_sq hH hω hd hν, hthr]
  have h₂d : ∀ t, HasDerivAt (fun _ : ℝ => (0 : Fin 3 → ℝ))
      (matX m.field m.point *ᵥ (fun _ : ℝ => (0 : Fin 3 → ℝ)) t +
        smH2 m.field m.point m.Vh (2 * m.ν) m.weak.shiftMatrix m.z t) t := fun t => by
    rw [m.smH2_point ha.ne' hq.ne', Matrix.mulVec_zero, add_zero]
    exact hasDerivAt_const t 0
  have hΔ := m.orbitMixed_threshold hH hω hT hV ha hq hd hν hthr
  by_cases hdh0 : m.dh = 0
  · have h₃d : ∀ t, HasDerivAt (fun _ : ℝ => (0 : Fin 3 → ℝ))
        (matX m.field m.point *ᵥ (fun _ : ℝ => (0 : Fin 3 → ℝ)) t +
          smH3 m.field m.point m.Vh (2 * m.ν) m.weak.shiftMatrix m.z (fun _ => 0) t) t :=
      fun t => by
        rw [m.smH3_point ha.ne' hq.ne', Matrix.mulVec_zero, add_zero]
        exact hasDerivAt_const t 0
    obtain ⟨c, hc, hst, -⟩ := ForcedOrbitThird.smooth_orbit_boundary_third
      ((m.machine 0).contDiff_inputField ha.ne' hq.ne').contDiffAt m.field_point hω2 hPQ hQP _ hA0
      hsr hz
      m.weak.shiftMatrix (y₂ := fun _ => 0) (fun _ => rfl) h₂d (y₃ := fun _ => 0) (fun _ => rfl)
      h₃d hs hbd (hΔ.trans (by rw [hdh0]; ring))
    refine ⟨c, hc, fun _ => hst ?_, fun hdh => absurd hdh (by rw [hdh0]; exact lt_irrefl 0)⟩
    exact lt_of_lt_of_eq (div_pos (mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))
      (pow_pos hD 4)) (by positivity))
      (m.physThird_threshold hH hω hT hV ha hq hd hν hdh0 hthr).symm
  · obtain ⟨c, hc, hst, hun⟩ := ForcedOrbitSecond.smooth_orbit_boundary
      ((m.machine 0).contDiff_inputField ha.ne' hq.ne').contDiffAt m.field_point hω2 hPQ hQP _ hA0
      hsr hz
      m.weak.shiftMatrix (y₂ := fun _ => 0) (fun _ => rfl) h₂d hs hbd
    have hpos : 0 < m.Dh ^ 2 + 16 * m.H ^ 2 * m.dh ^ 2 * m.ν ^ 2 := by positivity
    refine ⟨c, hc, fun hdh => hst ?_, fun hdh => hun ?_⟩
    · rw [hΔ, neg_pos]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg Real.pi_pos (lt_of_le_of_ne hdh hdh0)) hpos) (by positivity)
    · rw [hΔ, neg_lt_zero]
      positivity

end NoLoad

end powerlib.Synchronous.OneAxisFieldPumped
