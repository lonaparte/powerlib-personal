import theorem.PowerSystem.Synchronous.OneAxis
import theorem.ParametricResonance.SmoothOrbitStability
import theorem.ParametricResonance.SmoothForcedOrbitSecond
import theorem.ParametricResonance.ForcedOrbitNegativeDamping
import theorem.ParametricResonance.ThreeStateThirdOrder

/-! # The nonlinear one-axis machine at no load, pumped through its field voltage

The nonlinear one-axis machine of `Synchronous.OneAxis` on an infinite bus at no load (`δ₀ = 0`,
`T_m = 0`), with the field voltage pumped at twice the swing frequency,
`E_fd = E_fd0 + εV̂ cos 2νt`, and the damping `D = εD̂`. At no load the flux torque and the
demagnetizing coefficients vanish (`K₂ = K₄ = 0`, `sin δ₀ = 0`), so the linearization is the
critical matrix of the weak-coupling data model `FluxDecayParametric.Weak` with `K̂₂ = K̂₄ = 0`
(`matX_point`): the swing pair `±jν` (`K₁ = 2Hν²/ω₀`) and the field pole `−1/τ`,
`τ = K₃T'_{d0}`. The pump drives only the field flux, `z = (0, 0, z_E)` with
`z_E = V̂K₃/(1 + 2jντ)` (`forced_response`), and the flux modulates the synchronizing torque,
`∂K₁/∂E'_q = V cos δ₀/(X'_d + X_e)`: the modulation of the variational equation along the forced
orbit is `A₁ = −(V z_E/(2H(X'_d + X_e))) e₂e₁ᵀ` (`smA1_point`), a pumped `K₁` with no negative
damping. With the first-order shift `λ₁ = −D̂/(4H) − jd̂ν` (`FluxDecayParametric.Weak.shift_eq`)
and the pump `g = jω₀Vz_E/(4Hν(X'_d + X_e))`,
`|g/2|² = (ω₀VV̂)²/(64H²ν²(X_d + X_e)²(1 + 4ν²τ²))` (`norm_pump_sq`), the first-order criterion
`|g/2| ≶ |λ₁|` of `ForcedOrbit.smooth_orbit_floquet_stable` reads, with the threshold
`Θ = 4ν²(X_d + X_e)²(1 + 4ν²τ²)(D̂² + 16H²d̂²ν²)` (`threshold`):

* `D̂ > 0`, `(ω₀VV̂)² < Θ`: for all small `ε > 0` the forced orbit exists and is locally
  exponentially stable for the nonlinear machine (`orbit_exp_stable`,
  `ForcedOrbit.smooth_orbit_exp_stable`);
* `Θ < (ω₀VV̂)²` (parametric resonance) or `D̂ < 0` (negative damping): for all small `ε > 0`
  the forced orbit exists, its variational equation is Floquet unstable and the nonlinear forced
  orbit is unstable (`orbit_unstable`, through `ForcedOrbit.smooth_orbit_floquet_unstable`,
  `NegativeDamping.smooth_orbit_floquet_unstable_damping` and
  `ForcedOrbitSecond.smooth_orbit_L0`).

At exact resonance (`d̂ = 0`) the machine is parametrically unstable exactly when
`2|D̂|ν(X_d + X_e)√(1 + 4ν²τ²) < ω₀V|V̂|`: the external reactance enters the threshold through
`X_d + X_e` and `τ = (X'_d + X_e)T'_{d0}/(X_d + X_e)`, the quadrature reactance only through the
operating point.

Model boundary.
* `Synchronous.OneAxis.Machine` with `D = 0`, `T_m = 0` and field voltage `w`
  (`NoLoad.machine w`): state `(δ, ω, E'_q)` in this order, the same torque
  `T_e = E'_q i_q + (X_q − X'_d) i_d i_q`, field EMF and per-unit conventions, read on
  `(Fin 3 → ℝ) × ℝ` (sup norm) instead of `Dynamics.State 3` (`NoLoad.field`,
  `field_apply`). The damping and a detuning enter as the state perturbation `εA₀'`,
  `A₀' = FluxDecayParametric.Weak.shiftMatrix` of `NoLoad.weak` (`D̂`, `d̂`, `K̂₂ = K̂₄ = 0`):
  for `d̂ = 0` the driven field is exactly the one-axis machine with `D = εD̂`
  (`field_add_shift_eq`); `d̂` detunes `K₁` by the factor `1 − 2εd̂`, as in `Weak`.
* Operating point at no load: `δ₀ = 0`, `ω = 0`, `E'_q = E₀` with `K₁(0, E₀) = 2Hν²/ω₀` (`E0`),
  `E_fd0` the field EMF there (`Efd0`); `H, ω₀, T'_{d0}, V, ν > 0`, `X'_d + X_e`, `X_q + X_e`,
  `X_d + X_e > 0`. Pump `E_fd0 + εV̂ cos 2νt` at exactly twice the swing frequency; statements
  for all sufficiently small `ε > 0`, solutions near the forced orbit (deviation coordinates).
* The threshold itself (`(ω₀VV̂)² = Θ`, `D̂ > 0`) is decided at second order in
  `theorem/PowerSystem/Synchronous/OneAxisFieldThreshold.lean` (`NoLoad.orbit_at_threshold`).
  The loaded machine (`δ₀ ≠ 0`, where `K₂, K₄ ≠ 0` and the pump also reaches the swing pair
  through the forced response) is treated at its Hopf damping `D₀` in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean`. Not covered: `D̂ = 0` below it (a
  centre at first order), AVR, PSS, saturation, damper windings.

Source: the nonlinear item of `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` and
`theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Model boundary: "the nonlinear
pumped machine"), with the no-load design of the wave-11 brief (pump through the field voltage,
no negative damping); `Synchronous.OneAxis` (the model and `Machine.hasFDerivAt_field`, the
Heffron–Phillips Jacobian), `FluxDecayParametric.Weak.modal`, `FluxDecayParametric.Weak.shift_eq`,
`ForcedOrbit.smooth_orbit_exp_stable`, `ForcedOrbit.smooth_orbit_floquet_unstable`,
`NegativeDamping.smooth_orbit_floquet_unstable_damping`, `ForcedOrbitSecond.smooth_orbit_L0`;
P. Kundur, *Power System Stability and Control* (1994) §12.3; F. P. deMello, C. Concordia,
IEEE Trans. PAS-88 (1969).

Results.
* `OneAxis.Machine.inputField`, `OneAxis.Machine.inputField_apply`,
  `OneAxis.Machine.contDiff_inputField`, `OneAxis.Machine.matX_inputField`,
  `OneAxis.Machine.dxMat`, `OneAxis.Machine.smDx_inputField`, `OneAxis.Machine.smM1_inputField`,
  `OneAxis.Machine.fderivW_inputField` — the one-axis field with the field voltage as input and
  its derivatives at every point (the Jacobian is the Heffron–Phillips state matrix of
  `OneAxis.Machine.linParams`), shared with `OneAxisFieldLoaded`.
* `NoLoad`, `NoLoad.machine`, `NoLoad.E0`, `NoLoad.Efd0`, `NoLoad.field`, `NoLoad.point`,
  `NoLoad.weak`, `NoLoad.zE`, `NoLoad.z`, `NoLoad.threshold` — the instance;
  `field_apply`, `field_add_shift_eq`, `field_point`.
* `matX_point` — the Jacobian (at no load the critical matrix of `Weak` with `K̂₂ = K̂₄ = 0`);
  `fderivW_point`, `smDx_point`, `smM1_point`, `smA1_point` — the derivatives at the operating
  point; `forced_response`, `pump_eq`, `norm_pump_sq` — the forced response and the pump.
* `instance_data`, `shift_norm_sq`, `den_pos` — the modal data, `|λ₁|²` against the threshold.
* `orbit_exp_stable`, `orbit_unstable` — the nonlinear forced orbit below and above the
  threshold.

Family and connection conclusions.
None: static evidence on the nonlinear driven machine (forced orbit, Floquet multipliers, local
exponential stability and instability). The driven behaviour along the forced orbit is not a
sentence of a system of the single semantics (whose continuous-time sentences concern the
zero-input dynamics), so no model family is read here and no connection to
`Synchronous.FluxDecayPumped.family` is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxis.Machine

open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smM1)

variable (M : Machine)

/-- The one-axis field of `M` with the field voltage as input, on `(Fin 3 → ℝ) × ℝ`:
`F(x, w)` is the field of `M` with `E_fd = w` at `x`. -/
def inputField (q : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  WithLp.ofLp (({ M with Efd := q.2 } : Machine).field (WithLp.toLp 2 q.1))

/-- The input field in the coordinates of the one-axis model. -/
@[tmio M, powerlib_domain] theorem inputField_apply (q : (Fin 3 → ℝ) × ℝ) :
    M.inputField q = ![M.ω₀ * q.1 1,
      (M.Tm - M.torque (q.1 0) (q.1 2) - M.D * q.1 1) / (2 * M.H),
      (q.2 - M.fieldEMF (q.1 0) (q.1 2)) / M.Td0] := by
  funext i
  fin_cases i <;> simp [inputField, field, torque, fieldEMF, currentD, currentQ]

@[tmio M, powerlib_domain] theorem contDiff_inputField (ha : M.Xd' + M.Xe ≠ 0)
    (hq : M.Xq + M.Xe ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n M.inputField := by
  have e : M.inputField = fun q => ![M.ω₀ * q.1 1,
      (M.Tm - (q.1 2 * M.V * Real.sin (q.1 0) / (M.Xd' + M.Xe) -
        (M.Xq - M.Xd') * M.V ^ 2 * Real.sin (2 * q.1 0) / (2 * ((M.Xq + M.Xe) * (M.Xd' + M.Xe))))
          - M.D * q.1 1) / (2 * M.H),
      (q.2 - (q.1 2 * ((M.Xd + M.Xe) / (M.Xd' + M.Xe)) -
        (M.Xd - M.Xd') * M.V * Real.cos (q.1 0) / (M.Xd' + M.Xe))) / M.Td0] := by
    funext q
    rw [M.inputField_apply, M.torque_eq ha hq, M.fieldEMF_eq ha]
  rw [e]
  have hx : ∀ i : Fin 3, ContDiff ℝ n fun q : (Fin 3 → ℝ) × ℝ => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> fun_prop

/-- **The Jacobian of the input field is the Heffron–Phillips state matrix** of `M` at
`(δ, E'_q)` (`hasFDerivAt_field`). -/
@[tmio M, powerlib_domain] theorem matX_inputField (ha : M.Xd' + M.Xe ≠ 0)
    (hq : M.Xq + M.Xe ≠ 0) (hH : M.H ≠ 0) (hT : M.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ) :
    matX M.inputField q = (M.linParams (q.1 0) (q.1 2)).stateMatrix := by
  refine ForcedOrbit.matX_of_line
    ((M.contDiff_inputField ha hq (n := 1)).differentiable (by norm_num) _) fun y => ?_
  have hF := ({ M with Efd := q.2 } : Machine).hasFDerivAt_field ha hq hH hT
    (WithLp.toLp 2 q.1)
  have hl : HasDerivAt (fun s : ℝ => WithLp.toLp 2 (q.1 + s • y)) (WithLp.toLp 2 y) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 y)).const_add
      (WithLp.toLp 2 q.1)
    convert h using 1
    · funext s; simp
    · simp
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2

/-- The matrix `D_x(∂ₓF) y` of the one-axis field at the angle `δ` and the flux `E`. -/
def dxMat (δ E : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -(1 / (2 * M.H) * ((-(E * M.V * Real.sin δ / (M.Xd' + M.Xe)) +
        2 * ((M.Xq - M.Xd') * M.V ^ 2 * Real.sin (2 * δ) / ((M.Xq + M.Xe) * (M.Xd' + M.Xe)))) *
          y 0 + M.V * Real.cos δ / (M.Xd' + M.Xe) * y 2)), 0,
      -(M.V * Real.cos δ / (M.Xd' + M.Xe) / (2 * M.H) * y 0);
    -((M.Xd - M.Xd') * M.V * Real.cos δ / (M.Xd' + M.Xe) / M.Td0 * y 0), 0, 0]

/-- **The second derivative of the input field along the state at every point**: `K₁` varies
with `δ` and `E'_q`, `K₂` and `K₄` with `δ`. -/
@[tmio M, powerlib_domain] theorem smDx_inputField (ha : M.Xd' + M.Xe ≠ 0)
    (hq : M.Xq + M.Xe ≠ 0) (hH : M.H ≠ 0) (hT : M.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ)
    (y : Fin 3 → ℝ) : smDx M.inputField q y = M.dxMat (q.1 0) (q.1 2) y := by
  refine ForcedOrbit.smDx_of_line ((M.contDiff_inputField ha hq (n := 2)).contDiffAt) y
    (Jr := fun t => (M.linParams (q.1 0 + t * y 0) (q.1 2 + t * y 2)).stateMatrix)
    (Filter.Eventually.of_forall fun t => by
      rw [M.matX_inputField ha hq hH hT]
      simp) fun i j => ?_
  have hδ : HasDerivAt (fun t : ℝ => q.1 0 + t * y 0) (y 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y 0)).const_add (q.1 0)
  have hE : HasDerivAt (fun t : ℝ => q.1 2 + t * y 2) (y 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y 2)).const_add (q.1 2)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      FluxDecayParametric.Params.stateMatrix, linParams, dxMat]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · have h := (((hE.mul_const M.V).mul hδ.cos).div_const (M.Xd' + M.Xe)).sub
      (((hδ.const_mul 2).cos.mul_const ((M.Xq - M.Xd') * M.V ^ 2)).div_const
        ((M.Xq + M.Xe) * (M.Xd' + M.Xe)))
    convert (h.neg.div_const (2 * M.H)) using 1
    · funext t; simp only [K₁, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring
    · simp; field_simp; ring
  · exact hasDerivAt_const _ _
  · convert ((hδ.sin.const_mul M.V).div_const (M.Xd' + M.Xe)).neg.div_const (2 * M.H) using 1
    · funext t; simp [K₂]
    · simp; field_simp
  · convert (((hδ.sin.const_mul ((M.Xd - M.Xd') * M.V)).div_const (M.Xd' + M.Xe)).neg.div_const
      M.Td0) using 1
    · funext t; simp [K₄]
    · simp; field_simp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- The field voltage does not enter the Jacobian at any point: `D_w(∂ₓF) = 0`. -/
@[tmio M, powerlib_domain] theorem smM1_inputField (ha : M.Xd' + M.Xe ≠ 0)
    (hq : M.Xq + M.Xe ≠ 0) (hH : M.H ≠ 0) (hT : M.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ) :
    smM1 M.inputField q = 0 := by
  refine ForcedOrbit.smM1_of_line ((M.contDiff_inputField ha hq (n := 2)).contDiffAt)
    (Jr := fun _ => (M.linParams (q.1 0) (q.1 2)).stateMatrix)
    (Filter.Eventually.of_forall fun t => by
      rw [M.matX_inputField ha hq hH hT]) fun i j => ?_
  simpa using hasDerivAt_const (0 : ℝ) ((M.linParams (q.1 0) (q.1 2)).stateMatrix i j)

/-- The input direction `∂_wF(q) = (0, 0, 1/T'_{d0})` at every point. -/
@[tmio M, powerlib_domain] theorem fderivW_inputField (ha : M.Xd' + M.Xe ≠ 0)
    (hq : M.Xq + M.Xe ≠ 0) (q : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ M.inputField q (0, 1) = ![0, 0, 1 / M.Td0] := by
  refine ForcedOrbit.fderivW_of_line
    ((M.contDiff_inputField ha hq (n := 1)).differentiable (by norm_num) _) ?_
  have e : (fun s : ℝ => M.inputField (q.1, q.2 + s)) =
      fun s => M.inputField (q.1, q.2) + ![0, 0, s * (1 / M.Td0)] := by
    funext s
    rw [M.inputField_apply, M.inputField_apply]
    funext i
    fin_cases i <;> simp
    ring
  rw [e]
  refine HasDerivAt.const_add _ (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 / M.Td0)

end powerlib.Synchronous.OneAxis.Machine

namespace powerlib.Synchronous.OneAxisFieldPumped

open Complex Matrix Filter Topology Set
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smM1 smA1 smJ DxC)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight modalP modalQ)
open Transform (complexSymm)
open powerlib.Synchronous.FluxDecayParametric (Limit Weak)
open powerlib.Synchronous.FluxDecayParametric.Limit (fieldVec)

/-- The no-load one-axis machine pumped through its field voltage: inertia `H`, synchronous
frequency `ω₀`, open-circuit transient time constant `T'_{d0}`, reactances `X_d`, `X'_d`, `X_q`,
external reactance `X_e`, bus voltage `V`, swing frequency `ν`, damping `D̂`, detuning `d̂`, pump
amplitude `V̂`. -/
structure NoLoad where
  H : ℝ
  ω₀ : ℝ
  Td0 : ℝ
  Xd : ℝ
  Xd' : ℝ
  Xq : ℝ
  Xe : ℝ
  V : ℝ
  ν : ℝ
  Dh : ℝ
  dh : ℝ
  Vh : ℝ

namespace NoLoad

variable (m : NoLoad)

/-- The one-axis machine at no load (`T_m = 0`), undamped, with field voltage `w`. -/
def machine (w : ℝ) : OneAxis.Machine :=
  ⟨m.H, 0, m.ω₀, m.Td0, m.Xd, m.Xd', m.Xq, m.Xe, m.V, 0, w⟩

/-- The transient voltage of the operating point, chosen so that `K₁(0, E₀) = 2Hν²/ω₀`. -/
def E0 : ℝ :=
  (2 * m.H * m.ν ^ 2 / m.ω₀ + (m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
    (m.Xd' + m.Xe) / m.V

/-- The field voltage of the operating point, the field EMF at `(0, E₀)`. -/
def Efd0 : ℝ := (m.machine 0).fieldEMF 0 m.E0

/-- The one-axis field with field voltage `w`, on `(Fin 3 → ℝ) × ℝ`
(`OneAxis.Machine.inputField`). -/
abbrev field : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := (m.machine 0).inputField

/-- The operating point `((0, 0, E₀), E_fd0)`. -/
def point : (Fin 3 → ℝ) × ℝ := (![0, 0, m.E0], m.Efd0)

/-- The weak-coupling data model of the linearization: `K₃` of the machine,
`K₃ = (X'_d + X_e)/(X_d + X_e)` (field time constant `τ = K₃T'_{d0}`, `m.weak.tau`),
`K̂₂ = K̂₄ = 0`, no pump of `K₁` (`η̂ = 0`). -/
def weak : Weak := ⟨⟨m.H, m.ω₀, m.ν, (m.machine 0).K₃, m.Td0, m.Dh, m.dh, 0⟩, 0, 0⟩

/-- The flux component of the first-order forced response, `z_E = V̂K₃/(1 + 2jντ)`. -/
def zE : ℂ := ((m.Vh * (m.machine 0).K₃ : ℝ) : ℂ) / (1 + ((2 * m.ν * m.weak.tau : ℝ) : ℂ) * I)

/-- The first-order forced response `z = (0, 0, z_E)`. -/
def z : Fin 3 → ℂ := ![0, 0, m.zE]

/-- The threshold `Θ = 4ν²(X_d + X_e)²(1 + 4ν²τ²)(D̂² + 16H²d̂²ν²)` of `(ω₀VV̂)²`. -/
def threshold : ℝ :=
  4 * m.ν ^ 2 * (m.Xd + m.Xe) ^ 2 * (1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2) *
    (m.Dh ^ 2 + 16 * m.H ^ 2 * m.dh ^ 2 * m.ν ^ 2)

/-- The field in the coordinates of the one-axis model. -/
@[tmio M, powerlib_domain] theorem field_apply (q : (Fin 3 → ℝ) × ℝ) :
    m.field q = ![m.ω₀ * q.1 1, -(m.machine 0).torque (q.1 0) (q.1 2) / (2 * m.H),
      (q.2 - (m.machine 0).fieldEMF (q.1 0) (q.1 2)) / m.Td0] := by
  funext i
  fin_cases i <;>
    simp [field, OneAxis.Machine.inputField, OneAxis.Machine.field, machine,
      OneAxis.Machine.torque, OneAxis.Machine.fieldEMF, OneAxis.Machine.currentD,
      OneAxis.Machine.currentQ]

/-- **Without detuning the driven field is the one-axis machine with `D = εD̂`.** For `d̂ = 0`,
`F(x, w) + εA₀'(x − x₀)` is the field of `OneAxis.Machine` with damping `εD̂`, `T_m = 0` and field
voltage `w`. -/
@[tmio M, powerlib_domain] theorem field_add_shift_eq (hd : m.dh = 0) (ε : ℝ)
    (y : Fin 3 → ℝ) (w : ℝ) :
    m.field (m.point.1 + y, w) + ε • (m.weak.shiftMatrix *ᵥ y) =
      WithLp.ofLp (({ m.machine w with D := ε * m.Dh } : OneAxis.Machine).field
        (WithLp.toLp 2 (m.point.1 + y))) := by
  rw [m.field_apply]
  funext i
  fin_cases i <;>
    simp [OneAxis.Machine.field, machine, OneAxis.Machine.torque, OneAxis.Machine.fieldEMF,
      OneAxis.Machine.currentD, OneAxis.Machine.currentQ, Weak.shiftMatrix, weak, point, hd,
      dotProduct, Fin.sum_univ_three]
  ring

/-- The operating point is an equilibrium: no torque at `δ = 0`, field voltage and EMF
balance. -/
@[tmio M, powerlib_domain] theorem field_point : m.field m.point = 0 := by
  rw [m.field_apply]
  funext i
  fin_cases i <;> simp [point, Efd0, OneAxis.Machine.torque, OneAxis.Machine.currentQ]

/-- **At no load the linearization is the weak-coupling critical matrix**: the swing pair `±jν`
(`K₁(0, E₀) = 2Hν²/ω₀`), the field pole `−1/τ`, and no coupling (`K₂ = K₄ = 0`). -/
@[tmio M, powerlib_domain] theorem matX_point (hω : m.ω₀ ≠ 0) (hV : m.V ≠ 0)
    (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) :
    matX m.field m.point = m.weak.critMatrix := by
  rw [(m.machine 0).matX_inputField ha hq hH hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [point, FluxDecayParametric.Params.stateMatrix, OneAxis.Machine.linParams,
      OneAxis.Machine.K₁, OneAxis.Machine.K₂, OneAxis.Machine.K₄, Weak.critMatrix, weak,
      machine]
  simp only [E0]
  field_simp
  ring

/-- The input direction `∂_wF(x₀, w₀) = (0, 0, 1/T'_{d0})`. -/
@[tmio M, powerlib_domain] theorem fderivW_point (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) :
    fderiv ℝ m.field m.point (0, 1) = ![0, 0, 1 / m.Td0] :=
  (m.machine 0).fderivW_inputField ha hq m.point

/-- The second derivative along the state at the operating point: only `K₁` (through `E'_q`),
`K₂` and `K₄` (through `δ`) vary. -/
@[tmio M, powerlib_domain] theorem smDx_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (y : Fin 3 → ℝ) :
    smDx m.field m.point y =
      !![0, 0, 0;
        -(m.V / (2 * m.H * (m.Xd' + m.Xe)) * y 2), 0, -(m.V / (2 * m.H * (m.Xd' + m.Xe)) * y 0);
        -((m.Xd - m.Xd') * m.V / ((m.Xd' + m.Xe) * m.Td0) * y 0), 0, 0] := by
  rw [(m.machine 0).smDx_inputField ha hq hH hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [OneAxis.Machine.dxMat, point, machine, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one, mul_zero, Real.sin_zero, Real.cos_zero] <;> field_simp <;> ring

/-- The field voltage does not enter the Jacobian: `D_w(∂ₓF) = 0`. -/
@[tmio M, powerlib_domain] theorem smM1_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) : smM1 m.field m.point = 0 :=
  (m.machine 0).smM1_inputField ha hq hH hT m.point

/-- **The modulation along the forced orbit**: `A₁ = D_x(∂ₓF) z`, the flux response `z₂`
modulating `K₁` and the angle response `z₀` modulating `K₂`, `K₄`. -/
@[tmio M, powerlib_domain] theorem smA1_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (z : Fin 3 → ℂ) :
    smA1 m.field m.point m.Vh z =
      !![0, 0, 0;
        -(((m.V / (2 * m.H * (m.Xd' + m.Xe)) : ℝ) : ℂ) * z 2), 0,
          -(((m.V / (2 * m.H * (m.Xd' + m.Xe)) : ℝ) : ℂ) * z 0);
        -((((m.Xd - m.Xd') * m.V / ((m.Xd' + m.Xe) * m.Td0) : ℝ) : ℂ) * z 0), 0, 0] := by
  have hdx := m.smDx_point ha hq hH hT
  have hm := m.smM1_point ha hq hH hT
  ext i j
  simp only [ForcedOrbit.smA1, ForcedOrbit.DxC, hdx, hm, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub]

/-- `1 + jc ≠ 0` for real `c`. -/
@[tmio T, powerlib_foundation] private theorem one_add_ne (c : ℝ) : (1 + (c : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **The first-order forced response** `z = (0, 0, z_E)`, `z_E = V̂K₃/(1 + 2jντ)`, solves
`(2jν − ∂ₓF) z = V̂ ∂_wF`: the pump reaches only the field flux. -/
@[tmio M, powerlib_domain] theorem forced_response (hω : m.ω₀ ≠ 0) (hV : m.V ≠ 0)
    (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0) (hd : m.Xd + m.Xe ≠ 0) (hH : m.H ≠ 0)
    (hT : m.Td0 ≠ 0) :
    (((2 * m.ν : ℝ) : ℂ) * I) • m.z - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.z =
      (m.Vh : ℂ) • fun i => ((fderiv ℝ m.field m.point (0, 1) i : ℝ) : ℂ) := by
  rw [m.matX_point hω hV ha hq hH hT, m.fderivW_point ha hq]
  have hK : (m.machine 0).K₃ ≠ 0 := by
    simp only [OneAxis.Machine.K₃, machine]; exact div_ne_zero ha hd
  have hne := one_add_ne (2 * m.ν * ((m.machine 0).K₃ * m.Td0))
  have hKc : (((m.machine 0).K₃ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK
  have hTc : ((m.Td0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT
  push_cast at hne
  funext i
  fin_cases i
  · simp [z, Weak.critMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [z, Weak.critMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [z, zE, Limit.tau, Weak.critMatrix, weak, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    have hne' : (1 + (m.ν : ℂ) * I * ((m.machine 0).K₃ : ℂ) * (m.Td0 : ℂ) * 2) ≠ 0 := by
      convert hne using 1; ring
    have hinv := mul_inv_cancel₀ hne'
    linear_combination (m.Vh : ℂ) * hinv

/-- **The pump** `g = u A₁ r̄ = jω₀Vz_E/(4Hν(X'_d + X_e))` (`u`, `r` the eigenvectors of
`FluxDecayParametric.Weak`). -/
@[tmio M, powerlib_domain] theorem pump_eq (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) :
    m.weak.leftVec ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ star m.weak.rightVec) =
      ((m.ω₀ * m.V / (4 * m.H * m.ν * (m.Xd' + m.Xe)) : ℝ) : ℂ) * I * m.zE := by
  rw [m.smA1_point ha hq hH hT]
  simp [Limit.leftVec, Limit.rightVec, weak, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

/-- **The pump in machine parameters**:
`|g/2|² = (ω₀VV̂)²/(64H²ν²(X_d + X_e)²(1 + 4ν²τ²))`. -/
@[tmio M, powerlib_domain] theorem norm_pump_sq (hω : m.ω₀ ≠ 0) (hν : m.ν ≠ 0)
    (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0) (hd : m.Xd + m.Xe ≠ 0) (hH : m.H ≠ 0)
    (hT : m.Td0 ≠ 0) :
    ‖m.weak.leftVec ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ star m.weak.rightVec) / 2‖ ^ 2 =
      (m.ω₀ * m.V * m.Vh) ^ 2 /
        (64 * m.H ^ 2 * m.ν ^ 2 * (m.Xd + m.Xe) ^ 2 * (1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2)) := by
  rw [m.pump_eq ha hq hH hT, zE, Complex.sq_norm]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm]
  simp only [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I,
    Complex.normSq_add_mul_I]
  have h2 : Complex.normSq 2 = 4 := by simp; norm_num
  have hden : (1 : ℝ) ^ 2 + (2 * m.ν * m.weak.tau) ^ 2 = 1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2 := by ring
  rw [h2, hden]
  have h1 : 1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2 ≠ 0 := by positivity
  simp only [OneAxis.Machine.K₃, machine]
  field_simp
  ring

/-- The modal data of the instance: real modal coordinates of `∂ₓF(x₀, w₀)` from
`FluxDecayParametric.Weak.modal`, the stable field pole, the forced response. -/
@[tmio M, powerlib_domain] theorem instance_data (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) :
    ContDiffAt ℝ 3 m.field m.point ∧
      modalP m.weak.rightVec fieldVec * modalQ m.weak.leftVec fieldVec = 1 ∧
      modalQ m.weak.leftVec fieldVec * modalP m.weak.rightVec fieldVec = 1 ∧
      modalQ m.weak.leftVec fieldVec * matX m.field m.point *
          modalP m.weak.rightVec fieldVec =
        fromBlocks (complexSymm 0 (2 * m.ν / 2)) 0 0 !![m.weak.fieldPole] ∧
      spectralRadius ℂ ((BlockAveraging.expS (!![m.weak.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
        (2 * Real.pi / (2 * m.ν))).map (algebraMap ℝ ℂ)) < 1 ∧
      physLeft (modalQ m.weak.leftVec fieldVec) = m.weak.leftVec ∧
      physRight (modalP m.weak.rightVec fieldVec) = m.weak.rightVec := by
  obtain ⟨hQP, hPQ, hA, hL, hR⟩ := m.weak.modal hν.ne' hω.ne'
  have hK : 0 < (m.machine 0).K₃ := by
    simp only [OneAxis.Machine.K₃, machine]; exact div_pos ha hd
  have hl : m.weak.fieldPole < 0 := by
    simp only [Limit.fieldPole, weak]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hK hT)
  refine ⟨((m.machine 0).contDiff_inputField ha.ne' hq.ne').contDiffAt, hPQ, hQP, ?_,
    ThreeStateThirdOrder.rho_one hν hl, hL, hR⟩
  rw [m.matX_point hω.ne' hV.ne' ha.ne' hq.ne' hH.ne' hT.ne', hA,
    mul_div_cancel_left₀ _ two_ne_zero]
  rfl

/-- `|λ₁|² = (D̂/(4H))² + (d̂ν)² = Θ/(64H²ν²(X_d + X_e)²(1 + 4ν²τ²))`. -/
@[tmio M, powerlib_domain] theorem shift_norm_sq (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) :
    ‖m.weak.leftVec ⬝ᵥ (m.weak.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.weak.rightVec)‖ ^ 2 =
      m.threshold /
        (64 * m.H ^ 2 * m.ν ^ 2 * (m.Xd + m.Xe) ^ 2 * (1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2)) := by
  rw [m.weak.shift_eq hν.ne' hω.ne' hH.ne', Complex.sq_norm, Complex.normSq_apply]
  simp only [weak, threshold]
  simp [-Complex.ofReal_div, -Complex.ofReal_mul]
  have h1 : 1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2 ≠ 0 := by positivity
  have hH' := hH.ne'
  have hν' := hν.ne'
  have hd' := hd.ne'
  field_simp
  ring

/-- The denominator of `|g/2|²` and `|λ₁|²` is positive. -/
@[tmio M, powerlib_domain] theorem den_pos (hH : 0 < m.H) (hd : 0 < m.Xd + m.Xe)
    (hν : 0 < m.ν) :
    0 < 64 * m.H ^ 2 * m.ν ^ 2 * (m.Xd + m.Xe) ^ 2 * (1 + 4 * m.ν ^ 2 * m.weak.tau ^ 2) :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hH 2)) (pow_pos hν 2))
    (pow_pos hd 2)) (by positivity)

/-- **Below the threshold the nonlinear forced orbit is locally exponentially stable.** For
`D̂ > 0` and `(ω₀VV̂)² < Θ`, for all small `ε > 0` the driven no-load machine has a periodic
solution `y` (deviation from the operating point, period `π/ν`, `‖y‖ ≤ cε`), and every solution
starting close to it converges to it exponentially
(`ForcedOrbit.smooth_orbit_exp_stable`). -/
@[tmio M, powerlib_domain] theorem orbit_exp_stable (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hD : 0 < m.Dh)
    (hthr : (m.ω₀ * m.V * m.Vh) ^ 2 < m.threshold) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
        m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ v))
          (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨hF, hPQ, hQP, hA0, hsr, hL, hR⟩ := m.instance_data hH hω hT hV ha hq hd hν
  have hz := m.forced_response hω.ne' hV.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne'
  have hA0' : modalQ m.weak.leftVec fieldVec * matX m.field m.point *
      modalP m.weak.rightVec fieldVec =
        fromBlocks (complexSymm 0 m.ν) 0 0 !![m.weak.fieldPole] := by
    rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]
  refine ForcedOrbit.smooth_orbit_exp_stable hF m.field_point hν
    ⟨_, _, _, hPQ, hQP, hA0', hL, hR, hsr⟩ hz _ ?_ ?_
  · rw [m.weak.shift_eq hν.ne' hω.ne' hH.ne']
    simp only [weak]
    simp [-Complex.ofReal_div, -Complex.ofReal_mul]
    linarith [div_pos hD (by linarith : (0 : ℝ) < 4 * m.H)]
  · rw [m.norm_pump_sq hω.ne' hν.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne',
      m.shift_norm_sq hH hω hd hν]
    exact div_lt_div_of_pos_right hthr (m.den_pos hH hd hν)

/-- **Above the threshold, or with negative damping, the nonlinear forced orbit is unstable.**
For `Θ < (ω₀VV̂)²` (parametric resonance) or `D̂ < 0`, for all small `ε > 0` the driven no-load
machine has a periodic solution `y` with `‖y‖ ≤ cε`, and every such solution has a Floquet
multiplier outside the unit circle and is unstable: from every initial time solutions starting
arbitrarily close to it leave a fixed neighbourhood (`ForcedOrbit.smooth_orbit_floquet_unstable`,
`NegativeDamping.smooth_orbit_floquet_unstable_damping`, `ForcedOrbitSecond.smooth_orbit_L0`). -/
@[tmio M, powerlib_domain] theorem orbit_unstable (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (hV : 0 < m.V) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (h : m.threshold < (m.ω₀ * m.V * m.Vh) ^ 2 ∨ m.Dh < 0) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ m.field m.point m.Vh (2 * m.ν)
          m.weak.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ v))
            (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖ := by
  obtain ⟨hF, hPQ, hQP, hA0, hsr, hL, hR⟩ := m.instance_data hH hω hT hV ha hq hd hν
  have hz := m.forced_response hω.ne' hV.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne'
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hfl : ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.weak.shiftMatrix *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ m.field m.point m.Vh (2 * m.ν)
          m.weak.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) := by
    rcases h with hthr | hD
    · have hA0' : modalQ m.weak.leftVec fieldVec * matX m.field m.point *
          modalP m.weak.rightVec fieldVec =
            fromBlocks (complexSymm 0 m.ν) 0 0 !![m.weak.fieldPole] := by
        rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]
      refine ForcedOrbit.smooth_orbit_floquet_unstable hF m.field_point hν
        ⟨_, _, _, hPQ, hQP, hA0', hL, hR, hsr⟩ hz _ ?_
      rw [m.norm_pump_sq hω.ne' hν.ne' ha.ne' hq.ne' hd.ne' hH.ne' hT.ne',
        m.shift_norm_sq hH hω hd hν]
      exact div_lt_div_of_pos_right hthr (m.den_pos hH hd hν)
    · refine NegativeDamping.smooth_orbit_floquet_unstable_damping hF m.field_point hω2 hPQ hQP _
        hA0 hsr hz _ ?_
      rw [hL, hR, m.weak.shift_eq hν.ne' hω.ne' hH.ne']
      simp only [weak]
      simp [-Complex.ofReal_div, -Complex.ofReal_mul]
      have : m.Dh / (4 * m.H) < 0 := div_neg_of_neg_of_pos hD (by linarith)
      linarith
  obtain ⟨c, hc, hex, hun⟩ := hfl
  refine ⟨c, hc, hex, ?_⟩
  filter_upwards [hun, ForcedOrbitSecond.smooth_orbit_L0 hF m.field_point m.Vh hω2
    m.weak.shiftMatrix c] with ε h1 h2
  intro y hp hb hy
  exact ⟨h1 y hp hb hy, (h2 y hp hb hy).2 (h1 y hp hb hy)⟩

end NoLoad

end powerlib.Synchronous.OneAxisFieldPumped
