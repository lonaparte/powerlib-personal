import theorem.PowerSystem.Synchronous.OneAxisFieldPumped
import theorem.ParametricResonance.HopfThreeState
import theorem.ParametricResonance.ThreeStateOrbit
import theorem.ParametricResonance.PolynomialFieldJets
import theorem.ParametricResonance.OrbitMixedClosedForm

/-! # The nonlinear loaded one-axis machine at its Hopf damping, pumped through its field voltage

`Synchronous.OneAxisFieldPumped` treats the one-axis machine at no load, where `K₂ = K₄ = 0` and
the swing pair `±jν` of the undamped machine is exactly imaginary. At a load angle `δ₀ ≠ 0` the
flux torque `K₂` and the demagnetizing coefficient `K₄` couple the swing pair to the field pole:
the characteristic polynomial of the Heffron–Phillips matrix is `λ³ + αλ² + βλ + γ` with
`α = 1/τ + D/(2H)`, `β = ω₀K₁/(2H) + D/(2Hτ)`, `γ = ω₀(K₁ − K₂K₃K₄)/(2Hτ)` (`τ = K₃T'_{d0}`), and
it has a pair `±jν` exactly at a Hopf damping `D₀` with `γ = αβ`, `ν² = β` (generically `D₀ < 0`,
the negative damping of the flux decay). This file writes `D = D₀ + εD̂` and pumps the field
voltage at `2ν`, `E_fd = E_fd0 + εV̂ cos 2νt`:
* the linearization at the loaded operating point `(δ₀, 0, E₀)` is the Hopf core
  `HopfThree.hopfMat` with the pair `±jν` and the field pole `−σ`, `σ = 1/τ + D₀/(2H)`
  (`matX_point`); its eigen-data are those of `HopfThree.hopf_eigen` (`eigen_data`);
* the pump now reaches the swing pair through the forced response:
  `z = (2jνI − A)⁻¹(0, 0, V̂/T'_{d0})` has an angle and a speed component proportional to `K₂`
  (`forced_response`, `HopfThree.hopf_forced`);
* the modulation of the variational equation along the forced orbit,
  `A₁ = D_x(∂ₓF) z`, carries the `sin δ₀`, `cos δ₀` terms of the curvature of the torque and the
  field EMF:
  `∂K₁/∂δ = −E₀V sin δ₀/(X'_d + X_e) + 2(X_q − X'_d)V² sin 2δ₀/((X_q + X_e)(X'_d + X_e))`,
  `∂K₁/∂E'_q = ∂K₂/∂δ = V cos δ₀/(X'_d + X_e)`, `∂K₄/∂δ = (X_d − X'_d)V cos δ₀/(X'_d + X_e)`
  (`smDx_point`, `smA1_point`);
* the damping `D̂` acts on the pair through `λ₁ = −(D̂/(4H))(jν + 1/τ)/(jν + σ)` (`shift_eq`),
  `Re λ₁ = −(D̂/(4H))(σ/τ + ν²)/(σ² + ν²)`, `|λ₁|² = (D̂/(4H))²(1/τ² + ν²)/(σ² + ν²)`
  (`shift_norm_sq`).
With the pump `g = u A₁ r̄` (`pump`), for all small `ε > 0` the forced orbit exists and
* `D̂ > 0`, `|g/2|² < |λ₁|²`: it is locally exponentially stable for the nonlinear machine
  (`orbit_exp_stable`);
* `|λ₁|² < |g/2|²` or `D̂ < 0`: it is Floquet unstable and unstable for the nonlinear machine
  (`orbit_unstable`);
* on the boundary `|g/2|² = |λ₁|²`, `D̂ > 0`: its stability is decided by the sign of the
  second-order quantity `Δ = orbitMixed P Q (−σ) 2ν A₀' A₁ A₂` of the machine's modal data,
  `Δ = (π/ν) Φ` (`orbit_at_threshold`), with the second-order data in closed form:
  - the jets at `δ₀ ≠ 0`: `D²F(q₀)[a, c] = D_x(∂ₓF)(q₀) a_x c_x` (`fderiv2_point`), so
    `h₂ = (0, −(K₁δ k₀² + 2K₁E k₀k₂)/(4H) − D̂k₁/(2H), −K₄δ k₀²/(2T'_{d0}))` (`smH2_point`), and
    `B₂ = ½ D²(∂ₓF)(q₀)[k, k]` has the rows `0`, `(−(K₁δδ k₀² + 2K₁δE k₀k₂)/(4H), 0,
    −K₁δE k₀²/(4H))`, `(−K₄δδ k₀²/(2T'_{d0}), 0, 0)` (`smB2_point`; `K₁δδ = ∂²K₁/∂δ²`,
    `K₁δE = ∂²K₁/∂δ∂E'_q`, `K₄δδ = ∂²K₄/∂δ²`), `k = Re{z e^{2jνt}}`;
  - the second-order response by harmonic balance,
    `y₂ = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}` with `w₀ = −∂ₓF(q₀)⁻¹ h₀`,
    `w₁ = (2jν − ∂ₓF(q₀))⁻¹ A₀'z`, `w₂ = (4jν − ∂ₓF(q₀))⁻¹ h₂ᶜ` through the adjugate resolvent
    `HopfThree.hopfRes` (`smH0_point`, `smH2c_point`, `second_order_response`), the only
    periodic second-order response;
  - `A₂ = D_x(∂ₓF)(q₀) y₂ + B₂ = R2` (`R2_eq`), with the harmonics
    `R2 = R2c + Re{R2f e^{2jνt}} + Re{R2s e^{4jνt}}` (`R2_harmonic`);
  - the decisive quantity in closed form (`orbitMixed_eq`): `Δ = (π/ν) Φ` with
    `Φ = thresholdMixed`, a finite expression in the modal vectors `u`, `r`, `p`, `ℓ`, the pump
    matrix `A₁`, `D̂/(2H)`, the field-pole resolvents `(−σ ∓ jν)⁻¹`, `(−σ − 3jν)⁻¹` and the
    harmonics `R2c` (from `w₀`, `|z₀|²`, `Re(z₀z̄₂)`) and `R2f` (from `w₁`) of `A₂`
    (`OrbitMixedClosedForm.orbitMixed_harmonic`, `OrbitMixedClosedForm.blockMixed_one`); the
    second harmonic `R2s` (from `w₂`) does not enter, and the verdict is the sign of `Φ`.
At no load (`δ₀ = 0`, `D₀ = 0`) the pair and the pump are those of `OneAxisFieldPumped`
(`σ = 1/τ`, `|λ₁| = D̂/(4H)`).

Model boundary.
* `Synchronous.OneAxis.Machine` with damping `D₀`, mechanical torque `T_m0 = T_e(δ₀, E₀)` and field
  voltage `w` (`Loaded.machine w`), state `(δ, ω, E'_q)`, read on `(Fin 3 → ℝ) × ℝ` (sup norm)
  as in `OneAxisFieldPumped`; operating point `(δ₀, 0, E₀)` with `E_fd0 = E_fd(δ₀, E₀)` (any
  `δ₀`, `E₀`). The residual damping enters as the state perturbation `εA₀'`,
  `A₀' = −(D̂/(2H)) e₁e₁ᵀ` (`shiftMatrix`): `F(x, w) + εA₀'(x − x₀)` is the one-axis field with
  damping `D₀ + εD̂` (`field_add_shift_eq`). The pump is at exactly `2ν` (no detuning).
* The Hopf point: `ν² = ω₀K₁/(2H) + D₀/(2Hτ)`, `ω₀(K₁ − K₂K₃K₄)/(2Hτ) = σν²`, `σ > 0`, `D₀ ≠ 0`
  (at `D₀ = 0` the Hopf conditions force `K₂K₄ = 0`, the decoupled case of `OneAxisFieldPumped`);
  `H, ω₀, T'_{d0}, ν > 0`, `X'_d + X_e`, `X_q + X_e`, `X_d + X_e > 0`.
* Statements for all sufficiently small `ε > 0`, solutions near the forced orbit (deviation
  coordinates). `Φ` is written through the closed-form modal vectors, `z`, `w₀`, `w₁` and the
  pump matrix; it is not expanded into one rational function of `(H, D₀, ω₀, T'_{d0}, X_d, X'_d,
  X_q, X_e, V, δ₀, E₀, ν, D̂, V̂)`. Not covered: the sign of `Φ` itself (`Φ = 0` needs third
  order), detuning, AVR, PSS, saturation.

Source: the loaded-machine item of `theorem/PowerSystem/Synchronous/OneAxisFieldPumped.lean`
(Model boundary: "a loaded machine (`δ₀ ≠ 0`, where `K₂, K₄ ≠ 0` and the pump also reaches the
swing pair through the forced response)"); `HopfThree.hopf_eigen`, `HopfThree.hopf_forced`,
`HopfThree.hopf_damping`, `ForcedOrbit.smooth_orbit_exp_three_stable`,
`ForcedOrbit.smooth_orbit_floquet_three_unstable`,
`NegativeDamping.smooth_orbit_floquet_unstable_damping`, `ForcedOrbitSecond.smooth_orbit_L0`,
`ForcedOrbitSecond.smooth_orbit_boundary`, `ForcedOrbitSecond.second_response_harmonic`,
`OrbitMixedClosedForm.orbitMixed_harmonic`, `OrbitMixedClosedForm.blockMixed_one`,
`HopfThree.hopf_res`, `PolynomialField.fderiv2_of_input_const`,
`PolynomialField.toMatrix_fderiv2_jacX_of_line`; P. Kundur, *Power System Stability and Control*
(1994) §12.3; F. P. deMello, C. Concordia, IEEE Trans. PAS-88 (1969).

Results.
* `Loaded`, `Loaded.base`, `Loaded.machine`, `Loaded.Tm0`, `Loaded.Efd0`, `Loaded.field`,
  `Loaded.point`, `Loaded.K1`, `Loaded.K2`, `Loaded.K3`, `Loaded.K4`, `Loaded.tau`,
  `Loaded.sigma`, `Loaded.K1δ`, `Loaded.K1E`, `Loaded.K4δ`, `Loaded.shiftMatrix`,
  `Loaded.rightVec`, `Loaded.leftVec`, `Loaded.fieldRight`, `Loaded.fieldLeft`, `Loaded.z`,
  `Loaded.pumpMatrix`, `Loaded.pump` — the instance; `field_apply`, `field_add_shift_eq`,
  `contDiff_field`, `field_point`.
* `Loaded.dxMat`, `Loaded.K1δδ`, `Loaded.K1δE`, `Loaded.K4δδ`, `Loaded.hZero`, `Loaded.hTwo`,
  `Loaded.res`, `Loaded.w0`, `Loaded.w1`, `Loaded.w2`, `Loaded.y2`, `Loaded.R2`, `Loaded.R2c`,
  `Loaded.R2f`, `Loaded.R2s`, `Loaded.thresholdMixed` — the second-order data.
* `matX_field`, `matX_point`, `fderivW_field`, `smDx_field`, `smDx_point`,
  `smM1_field`, `smM1_point`, `smA1_point` — the derivatives at every point and at the loaded
  operating point; `eigen_data`, `forced_response` — the modal data and the forced response;
  `shift_eq`, `shift_norm_sq` — `λ₁`, its real part and its modulus.
* `fderiv2_point`, `smH2_point`, `smH0_point`, `smH2c_point`, `smB2_point`,
  `second_order_response`, `R2_eq`, `R2_harmonic`, `shift_dot` — the second-order data in closed
  form; `orbitMixed_eq` — the decisive quantity `Δ = (π/ν) Φ` on the threshold.
* `orbit_exp_stable`, `orbit_unstable`, `orbit_at_threshold` — the nonlinear forced orbit below,
  above and on the threshold.

Corrections.
None: an extension (the loaded machine left open by `OneAxisFieldPumped`).

Family and connection conclusions.
None: static evidence on the nonlinear driven machine (forced orbit, Floquet multipliers, local
exponential stability and instability), as in `Synchronous.OneAxisFieldPumped`; no family
membership is stated, so no `connection%` statement arises.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

open Complex Matrix Filter Topology Set
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smM1 smA1 smJ DxC harm)
open powerlib.ParametricResonance.TwoToOne (modReal)
open powerlib.ParametricResonance.ForcedOrbitSecond (smH2 smB2 orbitMixed)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight modalP modalQ expS)
open powerlib.ParametricResonance.HopfThree (hopfMat hopfRes hopfRight hopfLeft hopfFieldRight
  hopfFieldLeft hopfForced)
open Transform (complexSymm)

/-- The loaded one-axis machine at its Hopf damping, pumped through its field voltage: inertia `H`,
Hopf damping `D₀`, synchronous frequency `ω₀`, open-circuit transient time constant `T'_{d0}`,
reactances `X_d`, `X'_d`, `X_q`, external reactance `X_e`, bus voltage `V`, operating point
`(δ₀, E₀)`, swing frequency `ν`, residual damping `D̂`, pump amplitude `V̂`. -/
structure Loaded where
  H : ℝ
  D0 : ℝ
  ω₀ : ℝ
  Td0 : ℝ
  Xd : ℝ
  Xd' : ℝ
  Xq : ℝ
  Xe : ℝ
  V : ℝ
  δ0 : ℝ
  E0 : ℝ
  ν : ℝ
  Dh : ℝ
  Vh : ℝ

namespace Loaded

variable (m : Loaded)

/-- The machine with no mechanical torque and no field voltage (carrier of the coefficients). -/
def base : OneAxis.Machine :=
  ⟨m.H, m.D0, m.ω₀, m.Td0, m.Xd, m.Xd', m.Xq, m.Xe, m.V, 0, 0⟩

/-- The mechanical torque of the operating point, `T_m0 = T_e(δ₀, E₀)`. -/
def Tm0 : ℝ := m.base.torque m.δ0 m.E0

/-- The field voltage of the operating point, `E_fd0 = E_fd(δ₀, E₀)`. -/
def Efd0 : ℝ := m.base.fieldEMF m.δ0 m.E0

/-- The loaded machine with damping `D₀`, torque `T_m0` and field voltage `w`. -/
def machine (w : ℝ) : OneAxis.Machine :=
  ⟨m.H, m.D0, m.ω₀, m.Td0, m.Xd, m.Xd', m.Xq, m.Xe, m.V, m.Tm0, w⟩

/-- The one-axis field with field voltage `w`, on `(Fin 3 → ℝ) × ℝ`. -/
def field (q : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  WithLp.ofLp ((m.machine q.2).field (WithLp.toLp 2 q.1))

/-- The operating point `((δ₀, 0, E₀), E_fd0)`. -/
def point : (Fin 3 → ℝ) × ℝ := (![m.δ0, 0, m.E0], m.Efd0)

/-- `K₁(δ₀, E₀)`. -/
def K1 : ℝ := m.base.K₁ m.δ0 m.E0

/-- `K₂(δ₀)`. -/
def K2 : ℝ := m.base.K₂ m.δ0

/-- `K₃`. -/
def K3 : ℝ := m.base.K₃

/-- `K₄(δ₀)`. -/
def K4 : ℝ := m.base.K₄ m.δ0

/-- The field time constant `τ = K₃T'_{d0}`. -/
def tau : ℝ := m.K3 * m.Td0

/-- The decay rate of the field pole at the Hopf point, `σ = 1/τ + D₀/(2H)`. -/
def sigma : ℝ := 1 / m.tau + m.D0 / (2 * m.H)

/-- `∂K₁/∂δ = −E₀V sin δ₀/(X'_d + X_e) + 2(X_q − X'_d)V² sin 2δ₀/((X_q + X_e)(X'_d + X_e))`. -/
def K1δ : ℝ :=
  -(m.E0 * m.V * Real.sin m.δ0 / (m.Xd' + m.Xe)) +
    2 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * m.δ0) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))

/-- `∂K₁/∂E'_q = ∂K₂/∂δ = V cos δ₀/(X'_d + X_e)`. -/
def K1E : ℝ := m.V * Real.cos m.δ0 / (m.Xd' + m.Xe)

/-- `∂K₄/∂δ = (X_d − X'_d)V cos δ₀/(X'_d + X_e)`. -/
def K4δ : ℝ := (m.Xd - m.Xd') * m.V * Real.cos m.δ0 / (m.Xd' + m.Xe)

/-- The residual damping `A₀' = −(D̂/(2H)) e₁e₁ᵀ`. -/
def shiftMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, -(m.Dh / (2 * m.H)), 0; 0, 0, 0]

/-- The right eigenvector of `jν` (`HopfThree.hopfRight`). -/
def rightVec : Fin 3 → ℂ := hopfRight m.ω₀ (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) m.ν

/-- The left eigenvector of `jν` (`HopfThree.hopfLeft`), `u r = 1`. -/
def leftVec : Fin 3 → ℂ :=
  hopfLeft m.ω₀ (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-1 / (m.K3 * m.Td0)) m.ν

/-- The right eigenvector of the field pole (`HopfThree.hopfFieldRight`). -/
def fieldRight : Fin 3 → ℝ :=
  hopfFieldRight m.ω₀ (-m.D0 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0))

/-- The left eigenvector of the field pole (`HopfThree.hopfFieldLeft`). -/
def fieldLeft : Fin 3 → ℝ :=
  hopfFieldLeft m.ω₀ (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-1 / (m.K3 * m.Td0)) m.ν

/-- The first-order forced response `z = (2jνI − A)⁻¹(0, 0, V̂/T'_{d0})`
(`HopfThree.hopfForced`). -/
def z : Fin 3 → ℂ :=
  hopfForced m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H))
    (-1 / (m.K3 * m.Td0)) m.ν ((m.Vh / m.Td0 : ℝ) : ℂ)

/-- The modulation along the forced orbit, `A₁ = D_x(∂ₓF)(q₀) z`. -/
def pumpMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
    -(((1 / (2 * m.H) : ℝ) : ℂ) * ((m.K1δ : ℂ) * m.z 0 + (m.K1E : ℂ) * m.z 2)), 0,
      -(((m.K1E / (2 * m.H) : ℝ) : ℂ) * m.z 0);
    -(((m.K4δ / m.Td0 : ℝ) : ℂ) * m.z 0), 0, 0]

/-- The pump `g = u A₁ r̄`. -/
def pump : ℂ := m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ star m.rightVec)

/-- The field in the coordinates of the one-axis model. -/
@[tmio M, powerlib_domain] theorem field_apply (q : (Fin 3 → ℝ) × ℝ) :
    m.field q = ![m.ω₀ * q.1 1,
      (m.Tm0 - m.base.torque (q.1 0) (q.1 2) - m.D0 * q.1 1) / (2 * m.H),
      (q.2 - m.base.fieldEMF (q.1 0) (q.1 2)) / m.Td0] := by
  funext i
  fin_cases i <;>
    simp [field, OneAxis.Machine.field, machine, base, OneAxis.Machine.torque,
      OneAxis.Machine.fieldEMF, OneAxis.Machine.currentD, OneAxis.Machine.currentQ]

/-- **The driven field with the residual damping is the one-axis machine with `D = D₀ + εD̂`**:
`F(x₀ + y, w) + εA₀'y` is the field of `OneAxis.Machine` with damping `D₀ + εD̂`, torque `T_m0`
and field voltage `w`. -/
@[tmio M, powerlib_domain] theorem field_add_shift_eq (ε : ℝ) (y : Fin 3 → ℝ) (w : ℝ) :
    m.field (m.point.1 + y, w) + ε • (m.shiftMatrix *ᵥ y) =
      WithLp.ofLp (({ m.machine w with D := m.D0 + ε * m.Dh } : OneAxis.Machine).field
        (WithLp.toLp 2 (m.point.1 + y))) := by
  rw [m.field_apply]
  funext i
  fin_cases i <;>
    simp [OneAxis.Machine.field, machine, base, OneAxis.Machine.torque,
      OneAxis.Machine.fieldEMF, OneAxis.Machine.currentD, OneAxis.Machine.currentQ, shiftMatrix,
      point, dotProduct, Fin.sum_univ_three]
  ring

@[tmio M, powerlib_domain] theorem contDiff_field (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n m.field := by
  have e : m.field = fun q => ![m.ω₀ * q.1 1,
      (m.Tm0 - (q.1 2 * m.V * Real.sin (q.1 0) / (m.Xd' + m.Xe) -
        (m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * q.1 0) / (2 * ((m.Xq + m.Xe) * (m.Xd' + m.Xe))))
          - m.D0 * q.1 1) / (2 * m.H),
      (q.2 - (q.1 2 * ((m.Xd + m.Xe) / (m.Xd' + m.Xe)) -
        (m.Xd - m.Xd') * m.V * Real.cos (q.1 0) / (m.Xd' + m.Xe))) / m.Td0] := by
    funext q
    rw [m.field_apply, m.base.torque_eq ha hq, m.base.fieldEMF_eq ha]
    rfl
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

/-- The operating point is an equilibrium: the mechanical torque balances the air-gap torque,
the field voltage balances the field EMF. -/
@[tmio M, powerlib_domain] theorem field_point : m.field m.point = 0 := by
  rw [m.field_apply]
  funext i
  fin_cases i <;> simp [point, Tm0, Efd0]

/-- **The Jacobian of the field is the Heffron–Phillips state matrix** of the machine with
damping `D₀` at `(δ, E'_q)` (`OneAxis.Machine.hasFDerivAt_field`). -/
@[tmio M, powerlib_domain] theorem matX_field (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ) :
    matX m.field q = (m.base.linParams (q.1 0) (q.1 2)).stateMatrix := by
  refine ForcedOrbit.matX_of_line
    ((m.contDiff_field ha hq (n := 1)).differentiable (by norm_num) _) fun y => ?_
  have hF := (m.machine q.2).hasFDerivAt_field ha hq hH hT (WithLp.toLp 2 q.1)
  have hl : HasDerivAt (fun s : ℝ => WithLp.toLp 2 (q.1 + s • y)) (WithLp.toLp 2 y) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 y)).const_add
      (WithLp.toLp 2 q.1)
    convert h using 1
    · funext s; simp
    · simp
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2

/-- **At the loaded operating point the linearization is the Hopf core**
`[[0, ω₀, 0], [−K₁/(2H), −D₀/(2H), −K₂/(2H)], [−K₄/T'_{d0}, 0, −1/τ]]`. -/
@[tmio M, powerlib_domain] theorem matX_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) :
    matX m.field m.point = hopfMat m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) := by
  rw [m.matX_field ha hq hH hT]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [point, FluxDecayParametric.Params.stateMatrix, OneAxis.Machine.linParams, hopfMat,
      K1, K2, K3, K4, base]

/-- The matrix `D_x(∂ₓF) y` of the one-axis field at the angle `δ` and the flux `E`. -/
def dxMat (δ E : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -(1 / (2 * m.H) * ((-(E * m.V * Real.sin δ / (m.Xd' + m.Xe)) +
        2 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.sin (2 * δ) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))) *
          y 0 + m.V * Real.cos δ / (m.Xd' + m.Xe) * y 2)), 0,
      -(m.V * Real.cos δ / (m.Xd' + m.Xe) / (2 * m.H) * y 0);
    -((m.Xd - m.Xd') * m.V * Real.cos δ / (m.Xd' + m.Xe) / m.Td0 * y 0), 0, 0]

/-- **The second derivative along the state at every point**: `K₁` varies with `δ` and `E'_q`,
`K₂` and `K₄` with `δ`. -/
@[tmio M, powerlib_domain] theorem smDx_field (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ) (y : Fin 3 → ℝ) :
    smDx m.field q y = m.dxMat (q.1 0) (q.1 2) y := by
  refine ForcedOrbit.smDx_of_line ((m.contDiff_field ha hq (n := 2)).contDiffAt) y
    (Jr := fun t => (m.base.linParams (q.1 0 + t * y 0) (q.1 2 + t * y 2)).stateMatrix)
    (Filter.Eventually.of_forall fun t => by
      rw [m.matX_field ha hq hH hT]
      simp) fun i j => ?_
  have hδ : HasDerivAt (fun t : ℝ => q.1 0 + t * y 0) (y 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y 0)).const_add (q.1 0)
  have hE : HasDerivAt (fun t : ℝ => q.1 2 + t * y 2) (y 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y 2)).const_add (q.1 2)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      FluxDecayParametric.Params.stateMatrix, OneAxis.Machine.linParams, dxMat]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · have h := (((hE.mul_const m.V).mul hδ.cos).div_const (m.Xd' + m.Xe)).sub
      (((hδ.const_mul 2).cos.mul_const ((m.Xq - m.Xd') * m.V ^ 2)).div_const
        ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))
    convert (h.neg.div_const (2 * m.H)) using 1
    · funext t; simp only [OneAxis.Machine.K₁, base, Pi.sub_apply, Pi.mul_apply,
        Pi.neg_apply]; ring
    · simp; field_simp; ring
  · exact hasDerivAt_const _ _
  · convert ((hδ.sin.const_mul m.V).div_const (m.Xd' + m.Xe)).neg.div_const (2 * m.H) using 1
    · funext t; simp [OneAxis.Machine.K₂, base]
    · simp; field_simp
  · convert (((hδ.sin.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)).neg.div_const
      m.Td0) using 1
    · funext t; simp [OneAxis.Machine.K₄, base]
    · simp; field_simp
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- **The second derivative along the state at the loaded operating point**: `K₁` varies with `δ`
and `E'_q`, `K₂` and `K₄` with `δ`. -/
@[tmio M, powerlib_domain] theorem smDx_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (y : Fin 3 → ℝ) :
    smDx m.field m.point y =
      !![0, 0, 0;
        -(1 / (2 * m.H) * (m.K1δ * y 0 + m.K1E * y 2)), 0, -(m.K1E / (2 * m.H) * y 0);
        -(m.K4δ / m.Td0 * y 0), 0, 0] := by
  rw [m.smDx_field ha hq hH hT]
  rfl

/-- The field voltage does not enter the Jacobian at any point: `D_w(∂ₓF) = 0`. -/
@[tmio M, powerlib_domain] theorem smM1_field (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (q : (Fin 3 → ℝ) × ℝ) : smM1 m.field q = 0 := by
  refine ForcedOrbit.smM1_of_line ((m.contDiff_field ha hq (n := 2)).contDiffAt)
    (Jr := fun _ => (m.base.linParams (q.1 0) (q.1 2)).stateMatrix)
    (Filter.Eventually.of_forall fun t => by
      rw [m.matX_field ha hq hH hT]) fun i j => ?_
  simpa using hasDerivAt_const (0 : ℝ) ((m.base.linParams (q.1 0) (q.1 2)).stateMatrix i j)

/-- The field voltage does not enter the Jacobian: `D_w(∂ₓF) = 0`. -/
@[tmio M, powerlib_domain] theorem smM1_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) : smM1 m.field m.point = 0 :=
  m.smM1_field ha hq hH hT m.point

/-- The input direction `∂_wF(q) = (0, 0, 1/T'_{d0})` at every point. -/
@[tmio M, powerlib_domain] theorem fderivW_field (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (q : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ m.field q (0, 1) = ![0, 0, 1 / m.Td0] := by
  refine ForcedOrbit.fderivW_of_line
    ((m.contDiff_field ha hq (n := 1)).differentiable (by norm_num) _) ?_
  have e : (fun s : ℝ => m.field (q.1, q.2 + s)) =
      fun s => m.field (q.1, q.2) + ![0, 0, s * (1 / m.Td0)] := by
    funext s
    rw [m.field_apply, m.field_apply]
    funext i
    fin_cases i <;> simp
    ring
  rw [e]
  refine HasDerivAt.const_add _ (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 / m.Td0)

/-- **The modulation along the forced orbit** at the loaded point: `A₁ = D_x(∂ₓF) z`, the angle
response `z₀` and the flux response `z₂` modulating `K₁`, `K₂`, `K₄` through the `sin δ₀`,
`cos δ₀` terms of `∂K₁/∂δ`, `∂K₁/∂E'_q`, `∂K₄/∂δ`. -/
@[tmio M, powerlib_domain] theorem smA1_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (z : Fin 3 → ℂ) :
    smA1 m.field m.point m.Vh z =
      !![0, 0, 0;
        -(((1 / (2 * m.H) : ℝ) : ℂ) * ((m.K1δ : ℂ) * z 0 + (m.K1E : ℂ) * z 2)), 0,
          -(((m.K1E / (2 * m.H) : ℝ) : ℂ) * z 0);
        -(((m.K4δ / m.Td0 : ℝ) : ℂ) * z 0), 0, 0] := by
  have hdx := m.smDx_point ha hq hH hT
  have hm := m.smM1_point ha hq hH hT
  ext i j
  simp only [ForcedOrbit.smA1, ForcedOrbit.DxC, hdx, hm, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub]

/-- The Hopf conditions in the entries of the Heffron–Phillips matrix:
`ν² = b e − ω₀ a` and `ω₀(a e − c d) = −(b + e)ν²`. -/
@[tmio M, powerlib_domain] private theorem hopf_entries (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0)
    (hK : m.K3 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) - m.ω₀ * (-m.K1 / (2 * m.H)) ∧
      m.ω₀ * (-m.K1 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
        -m.K2 / (2 * m.H) * (-m.K4 / m.Td0)) =
        -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) * m.ν ^ 2 := by
  simp only [tau, sigma] at hβ hγ
  constructor
  · rw [hβ]; field_simp; ring
  · rw [show -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) = 1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)
      by ring, ← hγ]
    field_simp

/-- **The modal data at the Hopf point**: the eigen-data of `HopfThree.hopf_eigen` for
`∂ₓF(x₀, w₀)`, the pair `±jν` and the field pole `−σ`. -/
@[tmio M, powerlib_domain] theorem eigen_data (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.rightVec = ((m.ν : ℂ) * I) • m.rightVec ∧
      m.leftVec ᵥ* (matX m.field m.point).map (algebraMap ℝ ℂ) =
        ((m.ν : ℂ) * I) • m.leftVec ∧
      m.leftVec ⬝ᵥ m.rightVec = 1 ∧
      matX m.field m.point *ᵥ m.fieldRight = (-m.sigma) • m.fieldRight ∧
      m.fieldLeft ᵥ* matX m.field m.point = (-m.sigma) • m.fieldLeft ∧
      m.fieldLeft ⬝ᵥ m.fieldRight = 1 := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  have hs : -m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0) = -m.sigma := by
    simp only [sigma, tau]; ring
  have hb : -m.D0 / (2 * m.H) ≠ 0 := div_ne_zero (neg_ne_zero.2 hD0) (by positivity)
  rw [m.matX_point ha.ne' hq.ne' hH.ne' hT.ne', ← hs]
  exact HopfThree.hopf_eigen hω.ne' hν.ne' hb h1 h2

/-- **The first-order forced response** `z` solves `(2jν − ∂ₓF) z = V̂ ∂_wF`: the pump reaches the
field flux and, through `K₂`, the angle and the speed. -/
@[tmio M, powerlib_domain] theorem forced_response (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    (((2 * m.ν : ℝ) : ℂ) * I) • m.z - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.z =
      (m.Vh : ℂ) • fun i => ((fderiv ℝ m.field m.point (0, 1) i : ℝ) : ℂ) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  rw [m.matX_point ha.ne' hq.ne' hH.ne' hT.ne', m.fderivW_field ha.ne' hq.ne' m.point, z,
    HopfThree.hopf_forced hν.ne' h1 h2]
  funext i
  fin_cases i <;> simp [div_eq_mul_inv]

/-! ### The second-order data at the loaded operating point -/

/-- `∂²K₁/∂δ² = −E₀V cos δ₀/(X'_d + X_e) + 4(X_q − X'_d)V² cos 2δ₀/((X_q + X_e)(X'_d + X_e))`. -/
def K1δδ : ℝ :=
  -(m.E0 * m.V * Real.cos m.δ0 / (m.Xd' + m.Xe)) +
    4 * ((m.Xq - m.Xd') * m.V ^ 2 * Real.cos (2 * m.δ0) / ((m.Xq + m.Xe) * (m.Xd' + m.Xe)))

/-- `∂²K₁/∂δ∂E'_q = ∂²K₂/∂δ² = −V sin δ₀/(X'_d + X_e)`. -/
def K1δE : ℝ := -(m.V * Real.sin m.δ0 / (m.Xd' + m.Xe))

/-- `∂²K₄/∂δ² = −(X_d − X'_d)V sin δ₀/(X'_d + X_e)`. -/
def K4δδ : ℝ := -((m.Xd - m.Xd') * m.V * Real.sin m.δ0 / (m.Xd' + m.Xe))

/-- The constant part of `½ D²F(q₀)[k, k]` for the first-order response `z`:
`(0, −(K₁δ|z₀|² + 2K₁E Re(z₀ z̄₂))/(8H), −K₄δ|z₀|²/(4T'_{d0}))`. -/
def hZero (z : Fin 3 → ℂ) : Fin 3 → ℝ :=
  ![0, -((m.K1δ * ((z 0).re ^ 2 + (z 0).im ^ 2) +
      2 * m.K1E * ((z 0).re * (z 2).re + (z 0).im * (z 2).im)) / (8 * m.H)),
    -(m.K4δ * ((z 0).re ^ 2 + (z 0).im ^ 2) / (4 * m.Td0))]

/-- The second-harmonic amplitude of `½ D²F(q₀)[k, k]`:
`(0, −(K₁δ z₀² + 2K₁E z₀z₂)/(8H), −K₄δ z₀²/(4T'_{d0}))`. -/
def hTwo (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![0, -(((m.K1δ : ℂ) * z 0 ^ 2 + 2 * (m.K1E : ℂ) * z 0 * z 2) / (8 * (m.H : ℂ))),
    -((m.K4δ : ℂ) * z 0 ^ 2 / (4 * (m.Td0 : ℂ)))]

/-- The resolvent `(sI − ∂ₓF(q₀))⁻¹ v` of the Heffron–Phillips matrix (`HopfThree.hopfRes`). -/
def res (s : ℂ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  hopfRes m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0)
    (-1 / (m.K3 * m.Td0)) s v

/-- The constant part `w₀ = −∂ₓF(q₀)⁻¹ h₀` of the second-order response. -/
def w0 : Fin 3 → ℝ := fun i => (m.res 0 (fun j => ((m.hZero m.z j : ℝ) : ℂ)) i).re

/-- The fundamental `w₁ = (2jνI − ∂ₓF(q₀))⁻¹ A₀' z` of the second-order response. -/
def w1 : Fin 3 → ℂ :=
  m.res (((2 * m.ν : ℝ) : ℂ) * I) (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.z)

/-- The second harmonic `w₂ = (4jνI − ∂ₓF(q₀))⁻¹ h₂` of the second-order response. -/
def w2 : Fin 3 → ℂ := m.res (((2 * (2 * m.ν) : ℝ) : ℂ) * I) (m.hTwo m.z)

/-- The second-order response `y₂(t) = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}`. -/
def y2 (t : ℝ) : Fin 3 → ℝ := m.w0 + harm m.w1 (2 * m.ν) t + harm m.w2 (2 * (2 * m.ν)) t

/-- **The second derivative of the field at the loaded operating point**:
`D²F(q₀)[a, c] = D_x(∂ₓF)(q₀) a_x c_x` (the field is affine in `w`, which does not enter the
Jacobian). -/
@[tmio M, powerlib_domain] theorem fderiv2_point (ha : m.Xd' + m.Xe ≠ 0)
    (hq : m.Xq + m.Xe ≠ 0) (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (a c : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ m.field) m.point a c = smDx m.field m.point a.1 *ᵥ c.1 := by
  rw [PolynomialField.fderiv2_of_input_const ((m.contDiff_field ha hq (n := 2)).contDiffAt)
    (m.fderivW_field ha hq) a c, m.smM1_point ha hq hH hT, smul_zero, add_zero]

/-- **The second-order forcing at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `h₂ = ½ D²F(q₀)[k, k] + A₀' k =
(0, −(K₁δ k₀² + 2K₁E k₀k₂)/(4H) − D̂ k₁/(2H), −K₄δ k₀²/(2T'_{d0}))`. -/
@[tmio M, powerlib_domain] theorem smH2_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (t : ℝ) :
    smH2 m.field m.point m.Vh ω m.shiftMatrix z t =
      ![0, -((m.K1δ * harm z ω t 0 ^ 2 + 2 * m.K1E * harm z ω t 0 * harm z ω t 2) / (4 * m.H)) -
          m.Dh * harm z ω t 1 / (2 * m.H),
        -(m.K4δ * harm z ω t 0 ^ 2 / (2 * m.Td0))] := by
  rw [ForcedOrbitSecond.smH2, m.fderiv2_point ha hq hH hT, m.smDx_point ha hq hH hT]
  funext i
  fin_cases i <;>
    simp [ForcedOrbitSecond.smK, shiftMatrix, dotProduct, Fin.sum_univ_three]
  all_goals field_simp
  ring

/-- The constant part of the quadratic forcing: `smH0 = hZero z`. -/
@[tmio M, powerlib_domain] theorem smH0_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (z : Fin 3 → ℂ) :
    ForcedOrbitSecond.smH0 m.field m.point m.Vh z = m.hZero z := by
  rw [ForcedOrbitSecond.smH0, m.fderiv2_point ha hq hH hT, m.fderiv2_point ha hq hH hT,
    m.smDx_point ha hq hH hT, m.smDx_point ha hq hH hT]
  funext i
  fin_cases i <;>
    simp [ForcedOrbitSecond.kapR, ForcedOrbitSecond.kapI, hZero, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- The second-harmonic amplitude of the quadratic forcing: `smH2c = hTwo z`. -/
@[tmio M, powerlib_domain] theorem smH2c_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (z : Fin 3 → ℂ) :
    ForcedOrbitSecond.smH2c m.field m.point m.Vh z = m.hTwo z := by
  have hH' : (m.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hT' : (m.Td0 : ℂ) ≠ 0 := by exact_mod_cast hT
  funext i
  simp only [ForcedOrbitSecond.smH2c, m.fderiv2_point ha hq hH hT, m.smDx_point ha hq hH hT]
  fin_cases i <;> apply Complex.ext <;>
    simp [ForcedOrbitSecond.kapR, ForcedOrbitSecond.kapI, hTwo, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Complex.div_re, Complex.div_im, sq, Complex.mul_re, Complex.mul_im,
      Complex.normSq] <;>
    field_simp <;> ring

/-- `p(jx) = (ν² − x²)(jx + σ) ≠ 0` for `x² ≠ ν²`. -/
@[tmio M, powerlib_domain] private theorem hopfChar_ne (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (x : ℝ) (hx : x ^ 2 ≠ m.ν ^ 2) :
    HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H))
      (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) ((x : ℂ) * I) ≠ 0 := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  rw [HopfThree.hopfChar_eq h1 h2]
  have e1 : ((x : ℂ) * I) ^ 2 + (m.ν : ℂ) ^ 2 = ((m.ν ^ 2 - x ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have e2 : (x : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) =
      ((m.sigma : ℝ) : ℂ) + (x : ℂ) * I := by
    simp only [sigma, tau]; push_cast; ring
  rw [e1, e2]
  refine mul_ne_zero (by exact_mod_cast sub_ne_zero.2 hx.symm) ?_
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- **The second-order response by harmonic balance.** `y₂ = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}`
with `w₀ = −∂ₓF(q₀)⁻¹ hZero`, `w₁ = (2jνI − ∂ₓF(q₀))⁻¹ A₀' z`, `w₂ = (4jνI − ∂ₓF(q₀))⁻¹ hTwo`
(`HopfThree.hopf_res`; `p(s) = (s² + ν²)(s + σ)` vanishes at none of `0`, `2jν`, `4jν`) is a
`π/ν`-periodic solution of `ẏ₂ = ∂ₓF(q₀) y₂ + h₂`
(`ForcedOrbitSecond.second_response_harmonic`). -/
@[tmio M, powerlib_domain] theorem second_order_response (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    (∀ t, m.y2 (t + 2 * Real.pi / (2 * m.ν)) = m.y2 t) ∧
    ∀ t, HasDerivAt m.y2 (matX m.field m.point *ᵥ m.y2 t +
      smH2 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z t) t := by
  have hA := m.matX_point ha.ne' hq.ne' hH.ne' hT.ne'
  have hν2 : 0 < m.ν ^ 2 := by positivity
  have hc0 := m.hopfChar_ne hH hT ha hd hβ hγ hσ 0 (by simpa using hν2.ne)
  rw [Complex.ofReal_zero, zero_mul] at hc0
  have hc1 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * m.ν) (by nlinarith)
  have hc2 := m.hopfChar_ne hH hT ha hd hβ hγ hσ (2 * (2 * m.ν)) (by nlinarith)
  have k0 := HopfThree.hopf_res hc0 (fun j => ((m.hZero m.z j : ℝ) : ℂ))
  rw [zero_smul, zero_sub] at k0
  have h₀ : matX m.field m.point *ᵥ m.w0 + ForcedOrbitSecond.smH0 m.field m.point m.Vh m.z = 0 := by
    rw [m.smH0_point ha.ne' hq.ne' hH.ne' hT.ne', hA]
    funext i
    have hi := congrArg Complex.re (congrFun k0 i)
    simp only [Pi.neg_apply, Complex.neg_re, Complex.ofReal_re] at hi
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [← hi]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w0, res]
  have h₁ : (((2 * m.ν : ℝ) : ℂ) * I) • m.w1 - (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ
      m.w1 = m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.z := by
    rw [hA]; exact HopfThree.hopf_res hc1 _
  have h₂ : (((2 * (2 * m.ν) : ℝ) : ℂ) * I) • m.w2 -
      (matX m.field m.point).map (algebraMap ℝ ℂ) *ᵥ m.w2 =
      ForcedOrbitSecond.smH2c m.field m.point m.Vh m.z := by
    rw [hA, m.smH2c_point ha.ne' hq.ne' hH.ne' hT.ne']; exact HopfThree.hopf_res hc2 _
  exact ForcedOrbitSecond.second_response_harmonic (by positivity) m.shiftMatrix m.z h₀ h₁ h₂

/-- **The second-order part of the Jacobian at the loaded operating point** in closed form: with
`k = Re{z e^{jωt}}`, `B₂ = ½ D²(∂ₓF)(q₀)[k, k]` has the rows `0`,
`(−(K₁δδ k₀² + 2K₁δE k₀k₂)/(4H), 0, −K₁δE k₀²/(4H))`, `(−K₄δδ k₀²/(2T'_{d0}), 0, 0)`
(`PolynomialField.toMatrix_fderiv2_jacX_of_line`). -/
@[tmio M, powerlib_domain] theorem smB2_point (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (ω : ℝ) (z : Fin 3 → ℂ) (t : ℝ) :
    smB2 m.field m.point m.Vh ω z t =
      !![0, 0, 0;
        -((m.K1δδ * harm z ω t 0 ^ 2 + 2 * m.K1δE * harm z ω t 0 * harm z ω t 2) / (4 * m.H)),
          0, -(m.K1δE * harm z ω t 0 ^ 2 / (4 * m.H));
        -(m.K4δδ * harm z ω t 0 ^ 2 / (2 * m.Td0)), 0, 0] := by
  set h := ForcedOrbitSecond.smK z m.Vh ω t with hh
  set k := harm z ω t with hk
  have hk1 : h.1 = k := rfl
  have hδ : HasDerivAt (fun s : ℝ => m.δ0 + s * k 0) (k 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 0)).const_add m.δ0
  have hE : HasDerivAt (fun s : ℝ => m.E0 + s * k 2) (k 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (k 2)).const_add m.E0
  have hM := PolynomialField.toMatrix_fderiv2_jacX_of_line (m.contDiff_field ha hq (n := 3))
    (m.smM1_field ha hq hH hT) h (q0 := m.point)
    (Dr := fun s => m.dxMat (m.δ0 + s * k 0) (m.E0 + s * k 2) k)
    (fun s => by rw [m.smDx_field ha hq hH hT, hk1]; simp [point, hk1])
    (M := !![0, 0, 0;
      -(1 / (2 * m.H) * (m.K1δδ * k 0 ^ 2 + 2 * m.K1δE * k 0 * k 2)), 0,
        -(m.K1δE / (2 * m.H) * k 0 ^ 2);
      -(m.K4δδ / m.Td0 * k 0 ^ 2), 0, 0]) (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, dxMat]
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · have h1 := ((((hE.mul_const m.V).mul hδ.sin).div_const (m.Xd' + m.Xe)).neg.add
          ((((hδ.const_mul 2).sin.const_mul ((m.Xq - m.Xd') * m.V ^ 2)).div_const
            ((m.Xq + m.Xe) * (m.Xd' + m.Xe))).const_mul 2)).mul_const (k 0)
        have h2 := ((hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)).mul_const (k 2)
        convert ((h1.add h2).const_mul (1 / (2 * m.H))).neg using 1
        simp only [zero_mul, add_zero, K1δδ, K1δE]; ring
      · exact hasDerivAt_const _ _
      · convert ((((hδ.cos.const_mul m.V).div_const (m.Xd' + m.Xe)).div_const
          (2 * m.H)).mul_const (k 0)).neg using 1
        simp only [zero_mul, add_zero, K1δE]; ring
      · convert ((((hδ.cos.const_mul ((m.Xd - m.Xd') * m.V)).div_const (m.Xd' + m.Xe)).div_const
          m.Td0).mul_const (k 0)).neg using 1
        simp only [zero_mul, add_zero, K4δδ]; ring
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _)
  rw [ForcedOrbitSecond.smB2, ← hh, hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **The residual damping on the pair**: `λ₁ = u A₀' r = −(D̂/(2H))(jν + 1/τ)/(2(jν + σ))`. -/
@[tmio M, powerlib_domain] theorem shift_eq (hω : m.ω₀ ≠ 0) (hν : m.ν ≠ 0) :
    m.leftVec ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.rightVec) =
      -((m.Dh / (2 * m.H) : ℝ) : ℂ) * (((m.ν : ℂ) * I + ((1 / m.tau : ℝ) : ℂ)) /
        (2 * ((m.ν : ℂ) * I + (m.sigma : ℂ)))) := by
  have h := HopfThree.hopf_damping (b := -m.D0 / (2 * m.H)) (c := -m.K2 / (2 * m.H))
    (d := -m.K4 / m.Td0) (e := -1 / (m.K3 * m.Td0)) hω hν
  have e1 : m.leftVec ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.rightVec) =
      -((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * m.rightVec 1) := by
    simp [shiftMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [e1, leftVec, rightVec, h]
  simp only [tau, sigma]
  push_cast
  have hne : (m.ν : ℂ) * I - (-(m.D0 : ℂ) / (2 * m.H) + -1 / (m.K3 * m.Td0)) =
      (m.ν : ℂ) * I + (1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)) := by ring
  rw [hne]
  ring

/-- `Re` and `|·|²` of `−c(jν + a)/(2(jν + σ))`. -/
@[tmio T, powerlib_foundation] private theorem shift_parts (c a σ ν : ℝ) (hσ : 0 < σ) :
    (-(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ)))).re =
        -(c / 2) * ((σ * a + ν ^ 2) / (σ ^ 2 + ν ^ 2)) ∧
      ‖-(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ)))‖ ^ 2 =
        (c / 2) ^ 2 * ((a ^ 2 + ν ^ 2) / (σ ^ 2 + ν ^ 2)) := by
  have hd : σ ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have e : -(c : ℂ) * (((ν : ℂ) * I + a) / (2 * ((ν : ℂ) * I + σ))) =
      ((-(c / 2) * ((σ * a + ν ^ 2) / (σ ^ 2 + ν ^ 2)) : ℝ) : ℂ) +
        ((-(c / 2) * ((σ * ν - a * ν) / (σ ^ 2 + ν ^ 2)) : ℝ) : ℂ) * I := by
    have hz : (ν : ℂ) * I + σ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      exact hσ.ne' this
    have hdc : ((σ ^ 2 + ν ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast at hdc ⊢
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  refine ⟨by ring, ?_⟩
  field_simp
  ring

/-- **The first-order damping and its modulus**: `Re λ₁ = −(D̂/(4H))(σ/τ + ν²)/(σ² + ν²)` and
`|λ₁|² = (D̂/(4H))²(1/τ² + ν²)/(σ² + ν²)`; at no load (`σ = 1/τ`) `|λ₁| = |D̂|/(4H)`. -/
@[tmio M, powerlib_domain] theorem shift_norm_sq (hω : m.ω₀ ≠ 0) (hν : m.ν ≠ 0)
    (hσ : 0 < m.sigma) :
    (m.leftVec ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.rightVec)).re =
        -(m.Dh / (4 * m.H)) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) ∧
      ‖m.leftVec ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.rightVec)‖ ^ 2 =
        (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
  obtain ⟨h1, h2⟩ := shift_parts (m.Dh / (2 * m.H)) (1 / m.tau) m.sigma m.ν hσ
  rw [m.shift_eq hω hν, h1, h2]
  constructor
  · ring
  · ring

/-- The common hypotheses give the modal data of the instance. -/
@[tmio M, powerlib_domain] private theorem modal_data (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    modalQ m.leftVec m.fieldLeft * modalP m.rightVec m.fieldRight = 1 ∧
      modalP m.rightVec m.fieldRight * modalQ m.leftVec m.fieldLeft = 1 ∧
      modalQ m.leftVec m.fieldLeft * matX m.field m.point * modalP m.rightVec m.fieldRight =
        fromBlocks (complexSymm 0 (2 * m.ν / 2)) 0 0 !![-m.sigma] ∧
      spectralRadius ℂ ((expS (!![-m.sigma] : Matrix (Fin 1) (Fin 1) ℝ)
        (2 * Real.pi / (2 * m.ν))).map (algebraMap ℝ ℂ)) < 1 ∧
      physLeft (modalQ m.leftVec m.fieldLeft) = m.leftVec ∧
      physRight (modalP m.rightVec m.fieldRight) = m.rightVec := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := m.eigen_data hH hT ha hq hd hω hν hD0 hβ hγ
  obtain ⟨hQP, hPQ, hA0, hL, hR⟩ := BlockAveraging.modal_three hν.ne' hr hu hur hr3 hu3 hur3
  refine ⟨hQP, hPQ, ?_, ThreeStateThirdOrder.rho_one hν (neg_lt_zero.2 hσ), hL, hR⟩
  rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]

/-- **Below the threshold the nonlinear forced orbit is locally exponentially stable.** At the
Hopf point, for `D̂ > 0` and `|g/2|² < |λ₁|² = (D̂/(4H))²(1/τ² + ν²)/(σ² + ν²)`, for all small
`ε > 0` the driven loaded machine has a periodic solution `y` (deviation from the operating
point, period `π/ν`, `‖y‖ ≤ cε`), and every solution starting close to it converges to it
exponentially (`ForcedOrbit.smooth_orbit_exp_three_stable`). -/
@[tmio M, powerlib_domain] theorem orbit_exp_stable (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr : ‖m.pump / 2‖ ^ 2 <
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
        m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
          (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := m.eigen_data hH hT ha hq hd hω hν hD0 hβ hγ
  obtain ⟨hre, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  refine ForcedOrbit.smooth_orbit_exp_three_stable
    (m.contDiff_field ha.ne' hq.ne').contDiffAt m.field_point hν (neg_lt_zero.2 hσ) hr hu hur
    hr3 hu3 hur3 (m.forced_response hH hT ha hq hd hν hβ hγ) _ ?_ ?_
  · rw [hre]
    have : 0 < (m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2) := by positivity
    have : 0 < m.Dh / (4 * m.H) := by positivity
    nlinarith
  · rw [hnorm, m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne']
    exact hthr

/-- **Above the threshold, or with negative residual damping, the nonlinear forced orbit is
unstable.** At the Hopf point, for `|λ₁|² < |g/2|²` (parametric resonance) or `D̂ < 0`, for all
small `ε > 0` the driven loaded machine has a periodic solution `y` with `‖y‖ ≤ cε`, and every such
solution has a Floquet multiplier outside the unit circle and is unstable: from every initial time
solutions starting arbitrarily close to it leave a fixed neighbourhood
(`ForcedOrbit.smooth_orbit_floquet_three_unstable`,
`NegativeDamping.smooth_orbit_floquet_unstable_damping`, `ForcedOrbitSecond.smooth_orbit_L0`). -/
@[tmio M, powerlib_domain] theorem orbit_unstable (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma)
    (h : (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) <
      ‖m.pump / 2‖ ^ 2 ∨ m.Dh < 0) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ m.field m.point m.Vh (2 * m.ν)
          m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
            (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖ := by
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := m.eigen_data hH hT ha hq hd hω hν hD0 hβ hγ
  obtain ⟨hre, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hF := (m.contDiff_field ha.ne' hq.ne' (n := 3)).contDiffAt (x := m.point)
  have hz := m.forced_response hH hT ha hq hd hν hβ hγ
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have hfl : ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ m.field m.point m.Vh (2 * m.ν)
          m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) := by
    rcases h with hthr | hD
    · refine ForcedOrbit.smooth_orbit_floquet_three_unstable hF m.field_point hν
        (neg_lt_zero.2 hσ) hr hu hur hr3 hu3 hur3 hz _ ?_
      rw [hnorm, m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne']
      exact hthr
    · obtain ⟨hPQ, hQP, hA0, hsr, hL, hR⟩ :=
        m.modal_data hH hT ha hq hd hω hν hD0 hβ hγ hσ
      refine NegativeDamping.smooth_orbit_floquet_unstable_damping hF m.field_point hω2 hQP hPQ _
        hA0 hsr hz _ ?_
      rw [hL, hR, hre]
      have : 0 < (m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2) := by positivity
      have : m.Dh / (4 * m.H) < 0 := div_neg_of_neg_of_pos hD (by positivity)
      nlinarith
  obtain ⟨c, hc, hex, hun⟩ := hfl
  refine ⟨c, hc, hex, ?_⟩
  filter_upwards [hun, ForcedOrbitSecond.smooth_orbit_L0 hF m.field_point m.Vh hω2
    m.shiftMatrix c] with ε h1 h2
  intro y hp hb hy
  exact ⟨h1 y hp hb hy, (h2 y hp hb hy).2 (h1 y hp hb hy)⟩

/-- The second-order part of the variational matrix along the forced orbit,
`A₂(t) = D_x(∂ₓF)(q₀) y₂(t) + ½ D²(∂ₓF)(q₀)[k(t), k(t)]` with `k = Re{z e^{2jνt}}`. -/
def R2 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -(1 / (2 * m.H) * (m.K1δ * m.y2 t 0 + m.K1E * m.y2 t 2)) -
      (m.K1δδ * harm m.z (2 * m.ν) t 0 ^ 2 +
        2 * m.K1δE * harm m.z (2 * m.ν) t 0 * harm m.z (2 * m.ν) t 2) / (4 * m.H), 0,
      -(m.K1E / (2 * m.H) * m.y2 t 0) - m.K1δE * harm m.z (2 * m.ν) t 0 ^ 2 / (4 * m.H);
    -(m.K4δ / m.Td0 * m.y2 t 0) - m.K4δδ * harm m.z (2 * m.ν) t 0 ^ 2 / (2 * m.Td0), 0, 0]

/-- The constant part of `A₂ = R2`: the rows `0`,
`(−(K₁δ w₀,₀ + K₁E w₀,₂)/(2H) − (K₁δδ|z₀|² + 2K₁δE Re(z₀z̄₂))/(8H), 0,
  −K₁E w₀,₀/(2H) − K₁δE|z₀|²/(8H))`, `(−K₄δ w₀,₀/T'_{d0} − K₄δδ|z₀|²/(4T'_{d0}), 0, 0)`. -/
def R2c : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
    -((m.K1δ * m.w0 0 + m.K1E * m.w0 2) / (2 * m.H)) -
      (m.K1δδ * ((m.z 0).re ^ 2 + (m.z 0).im ^ 2) +
        2 * m.K1δE * ((m.z 0).re * (m.z 2).re + (m.z 0).im * (m.z 2).im)) / (8 * m.H), 0,
      -(m.K1E * m.w0 0 / (2 * m.H)) - m.K1δE * ((m.z 0).re ^ 2 + (m.z 0).im ^ 2) / (8 * m.H);
    -(m.K4δ * m.w0 0 / m.Td0) - m.K4δδ * ((m.z 0).re ^ 2 + (m.z 0).im ^ 2) / (4 * m.Td0), 0, 0]

/-- The fundamental (`e^{2jνt}`) amplitude of `A₂ = R2`: `D_x(∂ₓF)(q₀) w₁`. -/
def R2f : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
    ((-(m.K1δ / (2 * m.H)) : ℝ) : ℂ) * m.w1 0 + ((-(m.K1E / (2 * m.H)) : ℝ) : ℂ) * m.w1 2, 0,
      ((-(m.K1E / (2 * m.H)) : ℝ) : ℂ) * m.w1 0;
    ((-(m.K4δ / m.Td0) : ℝ) : ℂ) * m.w1 0, 0, 0]

/-- The second-harmonic (`e^{4jνt}`) amplitude of `A₂ = R2`. -/
def R2s : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
    ((-(m.K1δ / (2 * m.H)) : ℝ) : ℂ) * m.w2 0 + ((-(m.K1E / (2 * m.H)) : ℝ) : ℂ) * m.w2 2 +
      ((-(m.K1δδ / (8 * m.H)) : ℝ) : ℂ) * m.z 0 ^ 2 +
      ((-(m.K1δE / (4 * m.H)) : ℝ) : ℂ) * (m.z 0 * m.z 2), 0,
      ((-(m.K1E / (2 * m.H)) : ℝ) : ℂ) * m.w2 0 + ((-(m.K1δE / (8 * m.H)) : ℝ) : ℂ) * m.z 0 ^ 2;
    ((-(m.K4δ / m.Td0) : ℝ) : ℂ) * m.w2 0 + ((-(m.K4δδ / (4 * m.Td0)) : ℝ) : ℂ) * m.z 0 ^ 2, 0,
      0]

/-- **The harmonics of `A₂`**: `R2(t) = R2c + Re{R2f e^{2jνt}} + Re{R2s e^{4jνt}}`. -/
@[tmio M, powerlib_domain] theorem R2_harmonic (t : ℝ) :
    m.R2 t = m.R2c + modReal m.R2f (2 * m.ν) t + modReal m.R2s (2 * (2 * m.ν)) t := by
  have hc : Real.cos (2 * (2 * m.ν) * t) = 2 * Real.cos (2 * m.ν * t) ^ 2 - 1 := by
    rw [show 2 * (2 * m.ν) * t = 2 * (2 * m.ν * t) by ring, Real.cos_two_mul]
  have hs : Real.sin (2 * (2 * m.ν) * t) = 2 * Real.sin (2 * m.ν * t) * Real.cos (2 * m.ν * t) := by
    rw [show 2 * (2 * m.ν) * t = 2 * (2 * m.ν * t) by ring, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (2 * m.ν * t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R2, R2c, R2f, R2s, modReal, NormalForm.pumpRe, y2, harm, Complex.mul_re,
      Complex.mul_im, pow_two, hc, hs, -Complex.ofReal_div, -Complex.ofReal_neg,
      -Complex.ofReal_mul]
  · linear_combination (-(m.K1δδ * (m.z 0).im ^ 2 + 2 * m.K1δE * (m.z 0).im * (m.z 2).im) /
      (4 * m.H)) * hsc
  · linear_combination (-(m.K1δE * (m.z 0).im ^ 2) / (4 * m.H)) * hsc
  · linear_combination (-(m.K4δδ * (m.z 0).im ^ 2) / (2 * m.Td0)) * hsc

/-- `A₂ = D_x(∂ₓF)(q₀) y₂ + B₂` in closed form (`smDx_point`, `smB2_point`). -/
@[tmio M, powerlib_domain] theorem R2_eq (ha : m.Xd' + m.Xe ≠ 0) (hq : m.Xq + m.Xe ≠ 0)
    (hH : m.H ≠ 0) (hT : m.Td0 ≠ 0) (t : ℝ) :
    smDx m.field m.point (m.y2 t) + smB2 m.field m.point m.Vh (2 * m.ν) m.z t = m.R2 t := by
  rw [m.smDx_point ha hq hH hT, m.smB2_point ha hq hH hT]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2] <;> ring

/-- The residual damping in a bilinear form: `v A₀' x = −(D̂/(2H)) v₁ x₁`. -/
@[tmio M, powerlib_domain] theorem shift_dot (v x : Fin 3 → ℂ) :
    v ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ x) =
      -((m.Dh / (2 * m.H) : ℝ) : ℂ) * (v 1 * x 1) := by
  simp [shiftMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **The decisive second-order quantity on the threshold in closed form.** With the modal
vectors `u = leftVec`, `r = rightVec`, `p = fieldRight`, `ℓ = fieldLeft`, the pump matrix
`A₁ = pumpMatrix`, the damping `c = D̂/(2H)`, `λ₁ = −c u₁r₁`, `n = −c u₁r̄₁`, `g = u A₁ r̄`
(`pump`), and the field pole `−σ`:
`Φ = −Im λ₁ |ū A₁ r|²/(8ν) + (1/ν)(Re(κ (g/2) n̄) − Im λ₁ |n|²)`
`  + 2 Re(−λ̄₁ [c² u₁p₁ ℓ₁r₁/(−σ − jν) + ¼ (u A₁ p)(ℓ Ā₁ r)/(−σ + jν)`
`      + ¼ (u Ā₁ p)(ℓ A₁ r)/(−σ − 3jν)])`
`  + 2 Re((g/2) conj[−½ c u₁p₁ (ℓ A₁ r̄)/(−σ − jν) − ½ c (u A₁ p) ℓ₁r̄₁/(−σ + jν)])`
`  + 2 Re(λ̄₁ u R2c r) − Re((g/2) conj(u R2f r̄))`,
`κ = j conj(u A₁ r − ū A₁ r̄)/2`. Its sign decides the forced orbit on the threshold
(`orbitMixed_eq`, `orbit_at_threshold`). -/
def thresholdMixed : ℝ :=
  -(-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * m.rightVec 1)).im *
      ‖star m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ m.rightVec)‖ ^ 2 / (4 * (2 * m.ν)) +
    2 / (2 * m.ν) * ((I * star (m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ m.rightVec) -
          star m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ star m.rightVec)) / 2 * (m.pump / 2) *
        star (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * star (m.rightVec 1)))).re +
      -(-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * m.rightVec 1)).im *
        ‖-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * star (m.rightVec 1))‖ ^ 2) +
    2 * (-star (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * m.rightVec 1)) *
      (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * (m.fieldRight 1 : ℂ)) *
          ((-m.sigma : ℝ) - ((2 * m.ν / 2 : ℝ) : ℂ) * I)⁻¹ *
          (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * ((m.fieldLeft 1 : ℂ) * m.rightVec 1)) +
        1 / 4 * ((m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ fun i => (m.fieldRight i : ℂ))) *
          ((-m.sigma : ℝ) + ((2 * m.ν / 2 : ℝ) : ℂ) * I)⁻¹ *
          ((fun j => (m.fieldLeft j : ℂ)) ⬝ᵥ (m.pumpMatrix.map star *ᵥ m.rightVec))) +
        1 / 4 * ((m.leftVec ⬝ᵥ (m.pumpMatrix.map star *ᵥ fun i => (m.fieldRight i : ℂ))) *
          ((-m.sigma : ℝ) - ((3 * (2 * m.ν) / 2 : ℝ) : ℂ) * I)⁻¹ *
          ((fun j => (m.fieldLeft j : ℂ)) ⬝ᵥ (m.pumpMatrix *ᵥ m.rightVec))))).re +
    2 * (m.pump / 2 *
      star (1 / 2 * (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * (m.fieldRight 1 : ℂ)) *
          ((-m.sigma : ℝ) - ((2 * m.ν / 2 : ℝ) : ℂ) * I)⁻¹ *
          ((fun j => (m.fieldLeft j : ℂ)) ⬝ᵥ (m.pumpMatrix *ᵥ star m.rightVec))) +
        1 / 2 * ((m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ fun i => (m.fieldRight i : ℂ))) *
          ((-m.sigma : ℝ) + ((2 * m.ν / 2 : ℝ) : ℂ) * I)⁻¹ *
          (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * ((m.fieldLeft 1 : ℂ) * star (m.rightVec 1)))))).re +
    2 * (star (-((m.Dh / (2 * m.H) : ℝ) : ℂ) * (m.leftVec 1 * m.rightVec 1)) *
      (m.leftVec ⬝ᵥ (m.R2c.map (algebraMap ℝ ℂ) *ᵥ m.rightVec))).re -
    (m.pump / 2 * star (m.leftVec ⬝ᵥ (m.R2f *ᵥ star m.rightVec))).re

/-- **The decisive second-order quantity on the threshold**: at the Hopf point, on
`|g/2|² = |λ₁|²`, `orbitMixed P Q (−σ) 2ν A₀' A₁ A₂ = (π/ν) Φ` with `Φ = thresholdMixed`
(`OrbitMixedClosedForm.orbitMixed_harmonic`, `OrbitMixedClosedForm.blockMixed_one`,
`R2_harmonic`). -/
@[tmio M, powerlib_domain] theorem orbitMixed_eq (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma)
    (hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) :
    orbitMixed (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
        !![-m.sigma] (2 * m.ν) m.shiftMatrix m.pumpMatrix m.R2 =
      2 * Real.pi / (2 * m.ν) * m.thresholdMixed := by
  obtain ⟨-, -, -, hsr, hL, hR⟩ := m.modal_data hH hT ha hq hd hω hν hD0 hβ hγ hσ
  obtain ⟨-, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hR2 : m.R2 = fun t => m.R2c + modReal m.R2f (2 * m.ν) t +
      modReal m.R2s (2 * (2 * m.ν)) t := funext m.R2_harmonic
  have hp : (fun i => ((modalP m.rightVec m.fieldRight) i (Sum.inr 0) : ℂ)) =
      fun i => (m.fieldRight i : ℂ) := rfl
  have hl : (fun j => ((modalQ m.leftVec m.fieldLeft) (Sum.inr 0) j : ℂ)) =
      fun j => (m.fieldLeft j : ℂ) := rfl
  rw [hR2, OrbitMixedClosedForm.orbitMixed_harmonic hω2 _ _ _ hsr,
    OrbitMixedClosedForm.blockMixed_one hω2 _ _ hsr, hp, hl, hL, hR, hnorm]
  have hg : m.leftVec ⬝ᵥ (m.pumpMatrix *ᵥ star m.rightVec) = m.pump := rfl
  rw [hg, hthr, sub_self, mul_zero, zero_add, thresholdMixed]
  simp only [shift_dot, Pi.star_apply]

/-- **On the threshold the nonlinear forced orbit is decided at second order, with the
second-order data in closed form.** At the Hopf point, for `D̂ > 0` and `|g/2|² = |λ₁|²`: the
second-order response is `y₂ = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}` (`second_order_response`;
it is the only `π/ν`-periodic solution of `ẏ₂ = ∂ₓF(q₀) y₂ + h₂`), the second-order part of the
variational matrix is `A₂ = R2` (`R2_eq`), and the decisive quantity
`Δ = orbitMixed P Q (−σ) 2ν A₀' A₁ A₂` of the machine's modal coordinates
`P = [Re r, −Im r, r₃]`, `Q = [2 Re u; 2 Im u; u₃]` is `(π/ν) Φ` with the closed form
`Φ = thresholdMixed` (`orbitMixed_eq`): `Φ > 0` gives for all small `ε > 0` a locally
exponentially stable forced orbit, `Φ < 0` an unstable one
(`ForcedOrbitSecond.smooth_orbit_boundary`). -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) :
    (∀ t, m.y2 (t + 2 * Real.pi / (2 * m.ν)) = m.y2 t) ∧
    (∀ t, HasDerivAt m.y2 (matX m.field m.point *ᵥ m.y2 t +
        smH2 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z t) t) ∧
    (∀ y₂ : ℝ → Fin 3 → ℝ, (∀ t, y₂ (t + 2 * Real.pi / (2 * m.ν)) = y₂ t) →
      (∀ t, HasDerivAt y₂ (matX m.field m.point *ᵥ y₂ t +
        smH2 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z t) t) → y₂ = m.y2) ∧
    ∃ c, 0 ≤ c ∧
      (0 < m.thresholdMixed →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
          (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
          ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
            IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
              m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
              (Ici s) →
            ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
              ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
      (m.thresholdMixed < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
          (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
          ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
            IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
              m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
              (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨hPQ, hQP, hA0, hsr, hL, hR⟩ := m.modal_data hH hT ha hq hd hω hν hD0 hβ hγ hσ
  obtain ⟨hre, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hz := m.forced_response hH hT ha hq hd hν hβ hγ
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
  obtain ⟨Minv, hML, hMR⟩ := ForcedOrbit.exists_minv_of_modal hω2 hQP hPQ _ hA0 hsr
  obtain ⟨-, -, huniq⟩ := ForcedOrbitSecond.second_response (F := m.field) (q0 := m.point)
    (Vh := m.Vh) hω2 hML hMR m.shiftMatrix m.z
  obtain ⟨hyp, hyd⟩ := m.second_order_response hH hT ha hq hd hν hβ hγ hσ
  refine ⟨hyp, hyd, fun y₂ h₂yp h₂d => (huniq y₂ h₂yp h₂d).trans (huniq _ hyp hyd).symm, ?_⟩
  have hs : (physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))).re < 0 := by
    rw [hL, hR, hre]
    have : 0 < (m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2) := by positivity
    have : 0 < m.Dh / (4 * m.H) := by positivity
    nlinarith
  have hbd : ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))‖ ^ 2 =
      ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ
        star (physRight (modalP m.rightVec m.fieldRight))) / 2‖ ^ 2 := by
    rw [hL, hR, hnorm, hA1]
    exact hthr.symm
  have h := ForcedOrbitSecond.smooth_orbit_boundary
    ((m.contDiff_field ha.ne' hq.ne' (n := 4)).contDiffAt) m.field_point hω2 hQP hPQ _ hA0 hsr hz
    m.shiftMatrix hyp hyd hs hbd
  have hR2 : (fun t => smDx m.field m.point (m.y2 t) +
      smB2 m.field m.point m.Vh (2 * m.ν) m.z t) = m.R2 :=
    funext (m.R2_eq ha.ne' hq.ne' hH.ne' hT.ne')
  have hE : orbitMixed (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
      !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2 =
      2 * Real.pi / (2 * m.ν) * m.thresholdMixed := by
    rw [hA1]; exact m.orbitMixed_eq hH hT ha hq hd hω hν hD0 hβ hγ hσ hthr
  rw [hR2, hE] at h
  have hT2 : 0 < 2 * Real.pi / (2 * m.ν) := by positivity
  obtain ⟨c, hc, h1, h2⟩ := h
  exact ⟨c, hc, fun hp => h1 (mul_pos hT2 hp), fun hn => h2 (mul_neg_of_pos_of_neg hT2 hn)⟩

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
