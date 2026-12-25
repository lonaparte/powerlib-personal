import theorem.PowerSystem.Synchronous.OneAxisFieldPumped
import theorem.ParametricResonance.HopfThreeState
import theorem.ParametricResonance.ThreeStateOrbit
import theorem.ParametricResonance.PolynomialFieldJets
import theorem.ParametricResonance.OrbitMixedClosedForm
import theorem.ParametricResonance.SmoothForcedOrbitThird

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
* the three theorems state the threshold in closed form: `|g/2|² − |λ₁|²` is a positive factor
  times `(V̂/T'_{d0})² ω₀² (K₂/(2H))² W − 36 ν⁶ (4ν² + σ²)(D̂/(2H))²`,
  `W = (ω₀K₁δ/(2H) − 3 cot δ₀ (1/τ² − σ/τ − ν²))² + 4ν²(D₀/(2H))² cot²δ₀`
  (`pump_norm_sq`, `thresholdSign_eq`, `shift_norm_sq`);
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
    second harmonic `R2s` (from `w₂`) does not enter, and the verdict is the sign of `Φ`;
  - `Φ` as one real rational expression (`thresholdMixed_eq`): with `hopfChar = (s² + ν²)(s + σ)`
    the resolvents are cleared and `Φ = (D̂/(2H)) N / (1728 ν⁶ σ (ν² + σ²)³ (4ν² + σ²)²
    (9ν² + σ²))`, `N = thresholdNum = 216 ν⁶ σ (σ − 1/τ)(1/τ² + ν²)(ν² − 3σ²)(4ν² + σ²)²
    (9ν² + σ²)(D̂/(2H))² + (V̂/T'_{d0})² ω₀² P` with `P = thresholdPoly` a polynomial in
    `ω₀, K₂/(2H), 1/τ, σ, ν` and the slopes and curvatures `K₁δ/(2H)`, `K₁E/(2H)`,
    `K₄δ/T'_{d0}`, `K₁δE/(2H)`, `K₄δδ/T'_{d0}` (the curvature `K₁δδ` drops out); the
    denominator is positive, so the verdict is the sign of `N`;
  - the pump modulus in closed form (`pump_norm_sq`): `|g|² = (V̂/T'_{d0})² ω₀² M /
    (36 ν⁶ (ν² + σ²)(4ν² + σ²))` with `M = pumpPoly` a quadratic form in `K₁δ/(2H)`, `K₁E/(2H)`,
    `K₄δ/T'_{d0}`; on the threshold this eliminates `D̂` and `V̂`:
    `N = (V̂/T'_{d0})² ω₀² S`, `S = thresholdSign = 6σ(σ − 1/τ)(ν² − 3σ²)(4ν² + σ²)(9ν² + σ²) M
    + P` (`thresholdMixed_eq`);
  - the sign in the machine data (`thresholdSign_eq`): the one-axis slopes satisfy
    `K₁δE = −K₂`, `K₄δδ = −K₄`, `K₁E = K₂ cot δ₀`, `K₄δ = K₄ cot δ₀`, and with the Hopf condition
    `S = (K₂/(2H))² (D₀/(2H)) (1/τ² + ν²)(ν² + σ²)² Q`, `Q = thresholdQuad` the quadratic
    `machineQuad (−1/τ) σ ν x t` in `x = ω₀K₁δ/(2H)`, `t = cot δ₀`; the verdict on the threshold
    is the sign of `D₀ Q` (`orbit_at_threshold`), and `4aQ = (2ax + bt)² − ((b² − 4ac)t² − 4aq)`
    with `a`, `q > 0` (`machineQuad_sign`) places the sign of `Q` in the plane `(x, t)`; in the
    same data
    `M = (K₂/(2H))² (1/τ² + ν²) ((ω₀K₁δ/(2H) − 3 cot δ₀ (1/τ² − σ/τ − ν²))² +
    4ν²(D₀/(2H))² cot²δ₀)`, a sum of two squares, which places the threshold itself;
* on the threshold with `Q = 0` (`orbit_at_threshold_third`): `Δ = 0`; the third-order response
  `y₃` (`ẏ₃ = ∂ₓF(q₀) y₃ + h₃`, `h₃ = ForcedOrbitThird.smH3` along `y₂`) exists and is unique, and
  `Δ₃ = RemainderThird.physThird P Q (−σ) 2ν A₀' A₁ R2 A₃`,
  `A₃ = D_x(∂ₓF)(q₀) y₃ + ForcedOrbitThird.smB3`, decides: `Δ₃ > 0` stable, `Δ₃ < 0` unstable
  (`ForcedOrbitThird.smooth_orbit_boundary_third`).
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
  coordinates). `Φ` is expanded in the Heffron-Phillips data `K₁, …, K₄`, their slopes and
  curvatures, `H`, `T'_{d0}`, `D̂`, `V̂`, `σ`, `ν` (`thresholdMixed_eq`), not further in
  `(X_d, X'_d, X_q, X_e, V, δ₀, E₀)`; on the threshold `D̂` and `V̂` are eliminated through
  `|g|²` (`pump_norm_sq`), leaving `S`, and `S` reduces to `D₀ Q` with `Q` explicit in
  `1/τ = (X_d + X_e)/((X'_d + X_e)T'_{d0})`, `σ`, `ν`, `ω₀K₁δ/(2H)` and `cot δ₀`
  (`thresholdSign_eq`); `σ` and `ν` are kept as the Hopf data (`σ = 1/τ + D₀/(2H)`,
  `ν² = ω₀K₁/(2H) + D₀/(2Hτ)`; eliminated with `D₀` implicit in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedRaw.lean`: `(1/τ)² Q = A + B D₀/(2H)`,
  `Loaded.thresholdQuad_raw`). `Q` takes both signs; its sign is decided in the plane
  `(x, t) = (ω₀K₁δ/(2H), cot δ₀)` by `machineQuad_sign`: `Q < 0` exactly where
  `(2a x + b t)² < (b² − 4ac) t² − 4aq` (between the branches of the hyperbola `Q = 0` when
  `b² > 4ac`), and `Q > 0` for every `x` where `(b² − 4ac) t² < 4aq` (e.g. `δ₀ = π/2`).
  On `Q = 0` the verdict is the sign of the third-order quantity `Δ₃`
  (`orbit_at_threshold_third`); `Δ₃ = (π/ν)² harmG G 2` in harmonic closed form, with the
  explicit third-order response, is in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` (`Loaded.delta3_harmonic`);
  `Q = 0` at every order and the doubly degenerate case `Q = Δ₃ = 0` (decided by the first
  nonvanishing coefficient `κₖ`, `k ≥ 3`, of the critical exponent) are in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedAllOrders.lean`.
  `harmG G 2` expanded into one rational expression in the machine data:
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoClosed.lean`
  (`Loaded.harmG_two_closed`); for `D₀ < 0` it is positive on `Q = 0`, so there the orbit is
  stable: `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoStable.lean`
  (`Loaded.harmG_two_pos`, `Loaded.orbit_at_threshold_third_stable`). For `D₀ > 0` the sign
  of `Δ₃` on `Q = 0` is the sign of the remainder `q₁ t x + q₀` and takes both signs
  (`Loaded.harmG_two_remainder`, `Loaded.orbit_at_threshold_third_remainder`,
  `Loaded.exists_threshold_harmG_two_sign`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoMixed.lean`); it is positive,
  and the orbit stable, for `σ ≥ 11/10 ν` (`Loaded.harmG_two_pos_region`,
  `Loaded.orbit_at_threshold_third_region`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoRegion.lean`). In the doubly
  degenerate case `Q = Δ₃ = 0` (only for `D₀ > 0`, `σ < 11/10 ν`) `κ₃ > 0`: every such machine
  has an unstable forced orbit (`Loaded.kappa3_pos`, `Loaded.harmG_four_three_ne_zero`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThreeLocus.lean`).
  The sign of `Δ₃` on the threshold is described without `x` by `Loaded.harmG_two_sign_branch`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoBranch.lean`); for `D₀ > 0`,
  `σ ≥ c ν` forces `Δ₃ > 0` exactly when `c ≥ cStar`, `8219/7734 < cStar ≤ 6321/5948`
  (`Loaded.harmG_two_pos_iff_cStar`, `Loaded.harmG_two_pos_cStar`, `HarmTwoSharp.cStar_bounds`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoSharp.lean`).
  Not covered: the exact algebraic value of `cStar`, `κₖ` (`k ≥ 5`) in closed form, detuning,
  AVR, PSS, saturation.

Source: the loaded-machine item of `theorem/PowerSystem/Synchronous/OneAxisFieldPumped.lean`
(Model boundary: "a loaded machine (`δ₀ ≠ 0`, where `K₂, K₄ ≠ 0` and the pump also reaches the
swing pair through the forced response)"); `HopfThree.hopf_eigen`, `HopfThree.hopf_forced`,
`HopfThree.hopf_damping`, `ForcedOrbit.smooth_orbit_exp_three_stable`,
`ForcedOrbit.smooth_orbit_floquet_three_unstable`,
`NegativeDamping.smooth_orbit_floquet_unstable_damping`, `ForcedOrbitSecond.smooth_orbit_L0`,
`ForcedOrbitSecond.smooth_orbit_boundary`, `ForcedOrbitSecond.second_response_harmonic`,
`ForcedOrbitThird.smooth_orbit_boundary_third`, `ForcedOrbitThird.third_response`,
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
  `Loaded.R2f`, `Loaded.R2s`, `Loaded.thresholdMixed`, `Loaded.thresholdPoly`,
  `Loaded.thresholdNum`, `Loaded.pumpPoly`, `Loaded.thresholdSign`, `Loaded.machineQuad`,
  `Loaded.quadXX`, `Loaded.quadXT`, `Loaded.quadTT`, `Loaded.quadOne`, `Loaded.thresholdQuad` —
  the second-order data.
* `matX_field`, `matX_point`, `fderivW_field`, `smDx_field`, `smDx_point`,
  `smM1_field`, `smM1_point`, `smA1_point` — the derivatives at every point and at the loaded
  operating point; `eigen_data`, `forced_response` — the modal data and the forced response;
  `shift_eq`, `shift_norm_sq` — `λ₁`, its real part and its modulus; `hopfChar_ne` — the
  resolvents `(jxI − ∂ₓF(q₀))⁻¹`, `x² ≠ ν²`, exist.
* `fderiv2_point`, `smH2_point`, `smH0_point`, `smH2c_point`, `smB2_point`,
  `second_order_response`, `R2_eq`, `R2_harmonic`, `shift_dot` — the second-order data in closed
  form; `orbitMixed_eq` — the decisive quantity `Δ = (π/ν) Φ` on the threshold;
  `thresholdMixed_eq` — `Φ` as one real rational expression with sign numerator `N`, and
  `N = (V̂/T'_{d0})² ω₀² S` on the threshold; `pump_norm_sq` — `|g|²` in closed form;
  `thresholdSign_eq` — `S` in the machine data, `S ∝ D₀ Q`, and `M` as a sum of two squares;
  `machineQuad_sign` — the sign of `Q` in the plane `(ω₀K₁δ/(2H), cot δ₀)`.
* `orbit_exp_stable`, `orbit_unstable`, `orbit_at_threshold` — the nonlinear forced orbit below,
  above and on the threshold; `orbit_at_threshold_third` — on the threshold with `Q = 0`: `Δ = 0`,
  the third-order response `y₃` exists and is unique, and the sign of `Δ₃` decides.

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
@[tmio M, powerlib_domain] theorem hopfChar_ne (hH : 0 < m.H) (hT : 0 < m.Td0)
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

@[tmio T, powerlib_foundation] private theorem hopf_closed {w a c d e s ν : ℝ} (hw : w ≠ 0)
    (hν : 0 < ν) (hs : 0 < s) (hes : e + s ≠ 0) (ha : w * a = (-s - e) * e - ν ^ 2)
    (hd : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (V : ℝ) :
    c ≠ 0 ∧
    hopfRight w d e ν = ![((-e*w : ℝ) : ℂ) + ((ν*w : ℝ) : ℂ) * I, ((-ν^2 : ℝ) : ℂ) + ((-e*ν : ℝ) :
      ℂ) * I, ((-(e + s)*(e^2 + ν^2)/c : ℝ) : ℂ)] ∧
    hopfLeft w (-s - e) c e ν = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 +
      s^2)/(2*ν*w*(ν^2 + s^2)) : ℝ) : ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 +
      s^2)) : ℝ) : ℂ) * I, ((-c*(-e + s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s +
      ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) * I] ∧
    hopfFieldRight w (-s - e) d e = ![-w*(e + s), s*(e + s), -(e + s)*(e^2 + ν^2)/c] ∧
    hopfFieldLeft w (-s - e) c e ν = ![e/(w*(ν^2 + s^2)), 1/(ν^2 + s^2), -c/((e + s)*(ν^2 + s^2))] ∧
    hopfForced w a (-s - e) c e ν (V : ℂ) = ![((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-4*V*c/(3*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((-2*V*c*s/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I] := by
  have hν0 : ν ≠ 0 := hν.ne'
  have he2 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hc : c ≠ 0 := by
    rintro rfl
    have : -(e + s) * (e ^ 2 + ν ^ 2) = 0 := by rw [← hd]; ring
    exact mul_ne_zero (neg_ne_zero.2 hes) he2 this
  have hd' : d = -(e + s) * (e ^ 2 + ν ^ 2) / (w * c) := by field_simp; linarith
  have ha' : a = ((-s - e) * e - ν ^ 2) / w := by field_simp; linarith
  subst hd' ha'
  have hn : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h4 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have hes' : -e - s ≠ 0 := by intro h; apply hes; linarith
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · funext k; fin_cases k
    · apply Complex.ext
      · simp [hopfRight]; ring
      · simp [hopfRight]; ring
    · apply Complex.ext
      · simp [hopfRight, pow_two]
      · simp [hopfRight, pow_two]; ring
    · simp only [hopfRight, Fin.reduceFinMk, Matrix.cons_val]
      rw [← Complex.ofReal_mul]; congr 1; field_simp
  · funext k; fin_cases k <;> apply Complex.ext <;>
      simp [hopfLeft, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq, pow_two] <;> field_simp <;> ring
  · funext k; fin_cases k <;> simp [hopfFieldRight] <;> field_simp <;> ring
  · have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
    funext k; fin_cases k <;> simp [hopfFieldLeft] <;> field_simp <;> ring
  · funext k; fin_cases k <;> apply Complex.ext <;>
      simp [hopfForced, Complex.div_re, Complex.div_im, Complex.normSq, pow_two] <;>
        field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem hopfRes_closed {w a c d e s ν : ℝ}
    (hc : c ≠ 0) (ha : w * a = (-s - e) * e - ν ^ 2)
    (hd : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (S : ℂ) (v : Fin 3 → ℂ) (hv : v 0 = 0) :
    hopfRes w a (-s - e) c d e S v 0 =
        ((S ^ 2 + (ν : ℂ) ^ 2) * (S + s))⁻¹ * ((w : ℂ) * (S - e) * v 1 + (w : ℂ) * c * v 2) ∧
      hopfRes w a (-s - e) c d e S v 2 = ((S ^ 2 + (ν : ℂ) ^ 2) * (S + s))⁻¹ *
        (((-(e + s) * (e ^ 2 + ν ^ 2) / c : ℝ) : ℂ) * v 1 +
          (S * (S + s + e) - (((-s - e) * e - ν ^ 2 : ℝ) : ℂ)) * v 2) := by
  have h1 : ν ^ 2 = (-s - e) * e - w * a := by linarith
  have h2 : w * (a * e - c * d) = -((-s - e) + e) * ν ^ 2 := by linear_combination e * ha - hd
  have hp : HopfThree.hopfChar w a (-s - e) c d e S = (S ^ 2 + (ν : ℂ) ^ 2) * (S + s) := by
    rw [HopfThree.hopfChar_eq h1 h2]; push_cast; ring
  have hwd : ((w * d : ℝ) : ℂ) = ((-(e + s) * (e ^ 2 + ν ^ 2) / c : ℝ) : ℂ) := by
    congr 1; field_simp; linarith
  have hwa : ((w * a : ℝ) : ℂ) = (((-s - e) * e - ν ^ 2 : ℝ) : ℂ) := by rw [ha]
  push_cast at hwd hwa
  simp only [hopfRes, hp, Pi.smul_apply, smul_eq_mul, hv]
  constructor
  · simp
  · simp only [Fin.isValue, Matrix.cons_val, mul_zero, zero_add]
    rw [hwd, hwa]; push_cast; ring

/-- The quadratic form `M` of the pump modulus (`pump_norm_sq`) in the slopes `α`, `β`, `γ` of
the pump. -/
def pumpPoly (w c e s ν α β γ : ℝ) : ℝ :=
  α ^ 2 * (c ^ 2 * w ^ 2 * (e ^ 2 + ν ^ 2)) +
    α * β * (2 * c * w * (2 * e ^ 4 + 2 * e ^ 3 * s - e ^ 2 * ν ^ 2 + 2 * e * ν ^ 2 * s -
      3 * ν ^ 4)) + α * γ * (-2 * c ^ 3 * e * w ^ 2) +
    β ^ 2 * ((e ^ 2 + ν ^ 2) * (4 * e ^ 4 + 8 * e ^ 3 * s - 11 * e ^ 2 * ν ^ 2 + 4 * e ^ 2 * s ^ 2 -
      10 * e * ν ^ 2 * s + 9 * ν ^ 4 + ν ^ 2 * s ^ 2)) +
    β * γ * (-2 * c ^ 2 * w * (2 * e ^ 3 + 2 * e ^ 2 * s - 2 * e * ν ^ 2 + ν ^ 2 * s)) +
    γ ^ 2 * (c ^ 4 * w ^ 2)

/-- The pump `g = u A₁ r̄` of the closed-form modal data (`hopf_closed`) has
`|g|² = V² w² M / (36 ν⁶ (ν² + s²)(4ν² + s²))`, `M = pumpPoly`. -/
@[tmio T, powerlib_foundation] private theorem pump_closed {w c e s ν V α β γ : ℝ}
    (hw : w ≠ 0) (hc : c ≠ 0) (hν : 0 < ν) (hs : 0 < s)
    {u r : Fin 3 → ℂ} {A1 : Matrix (Fin 3) (Fin 3) ℂ}
    (hu : u = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 + s^2)/(2*ν*w*(ν^2 + s^2)) : ℝ) :
      ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 + s^2)) : ℝ) : ℂ) * I, ((-c*(-e +
      s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s + ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ)
      : ℂ) * I])
    (hr : r = ![((-e*w : ℝ) : ℂ) + ((ν*w : ℝ) : ℂ) * I, ((-ν^2 : ℝ) : ℂ) + ((-e*ν : ℝ) : ℂ) * I,
      ((-(e + s)*(e^2 + ν^2)/c : ℝ) : ℂ)])
    (hA1 : A1 = !![0, 0, 0; -((α : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I) + (β : ℂ) * (((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I)), 0, -((β : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2
      + s^2)) : ℝ) : ℂ) * I)); -((γ : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I)), 0, 0]) :
    ‖u ⬝ᵥ (A1 *ᵥ star r)‖ ^ 2 = V ^ 2 * w ^ 2 * pumpPoly w c e s ν α β γ /
      (36 * ν ^ 6 * (ν ^ 2 + s ^ 2) * (4 * ν ^ 2 + s ^ 2)) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h2 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h3 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hg : u ⬝ᵥ (A1 *ᵥ star r) = ((-V*w*(-3*α*c*e^3*s*w - 2*α*c*e^2*ν^2*w + α*c*e^2*s^2*w -
      3*α*c*e*ν^2*s*w - 2*α*c*ν^4*w + α*c*ν^2*s^2*w - 6*β*e^5*s - 6*β*e^4*ν^2 - 3*β*e^4*s^2 +
      3*β*e^3*s^3 - 3*β*e^2*ν^2*s^2 + 6*β*e*ν^4*s + 3*β*e*ν^2*s^3 + 6*β*ν^6 + 3*c^2*e^2*γ*s*w +
      4*c^2*e*γ*ν^2*w - 2*c^2*e*γ*s^2*w - 3*c^2*γ*ν^2*s*w)/(6*ν^2*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 +
      s^2)) : ℝ) : ℂ) + ((V*w*(-2*α*c*e^3*ν^2*w + α*c*e^3*s^2*w + 3*α*c*e^2*ν^2*s*w - 2*α*c*e*ν^4*w
      + α*c*e*ν^2*s^2*w + 3*α*c*ν^4*s*w - 4*β*e^5*ν^2 + 2*β*e^5*s^2 + 5*β*e^4*ν^2*s + 2*β*e^4*s^3 +
      4*β*e^3*ν^4 + 7*β*e^3*ν^2*s^2 - 2*β*e^2*ν^4*s + β*e^2*ν^2*s^3 + 8*β*e*ν^6 + 5*β*e*ν^4*s^2 -
      7*β*ν^6*s - β*ν^4*s^3 + 2*c^2*e^2*γ*ν^2*w - c^2*e^2*γ*s^2*w - 6*c^2*e*γ*ν^2*s*w -
      2*c^2*γ*ν^4*w + c^2*γ*ν^2*s^2*w)/(6*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I
      := by
    rw [hu, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  rw [hg, Complex.sq_norm, Complex.normSq_add_mul_I, pumpPoly]
  field_simp
  ring
/-- **The pump modulus in closed form.** At the Hopf point the pump `g = u A₁ r̄` has
`|g|² = (V̂/T'_{d0})² ω₀² M / (36 ν⁶ (ν² + σ²)(4ν² + σ²))` with `M = pumpPoly` a quadratic form
in the slopes `K₁δ/(2H)`, `K₁E/(2H)`, `K₄δ/T'_{d0}` with coefficients in `ω₀, K₂/(2H), 1/τ, σ, ν`.
So the threshold `|g/2|² = |λ₁|²` reads
`(V̂/T'_{d0})² ω₀² M = 36 ν⁶ (4ν² + σ²)(1/τ² + ν²)(D̂/(2H))²` (`shift_norm_sq`). -/
@[tmio M, powerlib_domain] theorem pump_norm_sq (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    ‖m.pump‖ ^ 2 = (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * pumpPoly m.ω₀ (-m.K2 / (2 * m.H))
      (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H)) (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) /
      (36 * m.ν ^ 6 * (m.ν ^ 2 + m.sigma ^ 2) * (4 * m.ν ^ 2 + m.sigma ^ 2)) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  have hes : -1 / (m.K3 * m.Td0) + m.sigma ≠ 0 := by
    rw [show -1 / (m.K3 * m.Td0) + m.sigma = m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]
    exact div_ne_zero hD0 (by positivity)
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hD : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  rw [show (-1 / m.tau) = -1 / (m.K3 * m.Td0) from rfl]
  set e := -1 / (m.K3 * m.Td0) with he
  set c := -m.K2 / (2 * m.H) with hcd
  set V := m.Vh / m.Td0 with hV
  set α := m.K1δ / (2 * m.H) with hα
  set β := m.K1E / (2 * m.H) with hβ'
  set γ := m.K4δ / m.Td0 with hγ'
  set w := m.ω₀ with hw
  set s := m.sigma with hs
  set ν := m.ν with hνd
  obtain ⟨hc, hr, hu, -, -, hz⟩ := hopf_closed hω.ne' hν hσ hes hA hD V
  have hu' : m.leftVec = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 + s^2)/(2*ν*w*(ν^2 +
      s^2)) : ℝ) : ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 + s^2)) : ℝ) : ℂ) * I,
      ((-c*(-e + s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s + ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 +
      s^2)) : ℝ) : ℂ) * I] := by
    simp only [leftVec]; rw [hb]; exact hu
  have hz' : m.z = ![((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I, ((-4*V*c/(3*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*c*s/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I,
      ((-V*(e^2*s + 4*e*ν^2 + e*s^2 + ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2
      + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I] := by
    simp only [z]; rw [hb]; exact hz
  have hA1 : m.pumpMatrix = !![0, 0, 0; -((α : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I) + (β : ℂ) * (((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I)), 0, -((β : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2
      + s^2)) : ℝ) : ℂ) * I)); -((γ : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I)), 0, 0] := by
    simp only [pumpMatrix, hz']
    ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ', hγ']
    all_goals ring
  exact pump_closed hω.ne' hc hν hσ hu' hr hA1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- The fourth-order numerator `P` of the threshold quantity (`thresholdMixed_eq`). -/
def thresholdPoly (w c e s ν α β γ β₂ γ₂ : ℝ) : ℝ :=
  α^2 * (c^2*s*w^2*(e + s)*(e^2 + ν^2)*(108*ν^6 + 1259*ν^4*s^2 + 634*ν^2*s^4 + 59*s^6)) + α*β *
    (2*c*w*(e + s)*(e^2 + ν^2)*(216*e^2*ν^6*s + 2518*e^2*ν^4*s^3 + 1268*e^2*ν^2*s^5 + 118*e^2*s^7 +
    432*e*ν^8 + 1212*e*ν^6*s^2 + 3220*e*ν^4*s^4 + 1412*e*ν^2*s^6 + 124*e*s^8 - 252*ν^8*s -
    3615*ν^6*s^3 - 1794*ν^4*s^5 - 159*ν^2*s^7)) + α*γ * (-2*c^3*w^2*(108*e^2*ν^6*s +
    1259*e^2*ν^4*s^3 + 634*e^2*ν^2*s^5 + 59*e^2*s^7 + 432*e*ν^8 + 1104*e*ν^6*s^2 + 1961*e*ν^4*s^4 +
    778*e*ν^2*s^6 + 65*e*s^8 + 72*ν^8*s + 162*ν^6*s^3 + 108*ν^4*s^5 + 18*ν^2*s^7)) + β^2 * ((e +
    s)*(e^2 + ν^2)*(432*e^4*ν^6*s + 5036*e^4*ν^4*s^3 + 2536*e^4*ν^2*s^5 + 236*e^4*s^7 + 1728*e^3*ν^8
    + 4848*e^3*ν^6*s^2 + 12880*e^3*ν^4*s^4 + 5648*e^3*ν^2*s^6 + 496*e^3*s^8 + 684*e^2*ν^8*s -
    9109*e^2*ν^6*s^3 + 1086*e^2*ν^4*s^5 + 2499*e^2*ν^2*s^7 + 260*e^2*s^9 - 5184*e*ν^10 -
    12888*e*ν^8*s^2 - 20690*e*ν^6*s^4 - 7852*e*ν^4*s^6 - 626*e*ν^2*s^8 - 1188*ν^10*s + 6531*ν^8*s^3
    + 3617*ν^6*s^5 + 553*ν^4*s^7 + 47*ν^2*s^9)) + β*γ * (-2*c^2*w*(216*e^4*ν^6*s + 2518*e^4*ν^4*s^3
    + 1268*e^4*ν^2*s^5 + 118*e^4*s^7 + 1296*e^3*ν^8 + 3420*e^3*ν^6*s^2 + 7142*e^3*ν^4*s^4 +
    2968*e^3*ν^2*s^6 + 254*e^3*s^8 + 1152*e^2*ν^8*s + 848*e^2*ν^6*s^3 + 3464*e^2*ν^4*s^5 +
    1600*e^2*ν^2*s^7 + 136*e^2*s^9 - 2160*e*ν^10 - 5016*e*ν^8*s^2 - 4607*e*ν^6*s^4 - 1246*e*ν^4*s^6
    - 71*e*ν^2*s^8 - 360*ν^10*s - 798*ν^8*s^3 + 503*ν^6*s^5 + 400*ν^4*s^7 + 35*ν^2*s^9)) + γ^2 *
    (c^4*w^2*(108*e*ν^6*s + 1259*e*ν^4*s^3 + 634*e*ν^2*s^5 + 59*e*s^7 + 864*ν^8 + 2100*ν^6*s^2 +
    2663*ν^4*s^4 + 922*ν^2*s^6 + 71*s^8)) + β₂ * (24*c*ν^2*s*(e + s)*(e^2 + ν^2)*(ν^2 +
    s^2)^2*(4*ν^2 + s^2)*(9*ν^2 + s^2)) + γ₂ * (-24*c^3*ν^2*s*w*(ν^2 + s^2)^2*(4*ν^2 + s^2)*(9*ν^2 +
    s^2))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- The decisive quantity in closed form for the closed-form modal data of the Hopf core
(`hopf_closed`), the pump matrix, `A₂`'s harmonics `R2c`, `R2f`: a sum of six real rational
terms, combined over one denominator. -/
@[tmio T, powerlib_foundation] private theorem threshold_core {w c e s ν k V α β γ α₂ β₂ γ₂ : ℝ}
    (hw : w ≠ 0) (hc : c ≠ 0) (hν : 0 < ν) (hs : 0 < s) (hes : e + s ≠ 0)
    {u r : Fin 3 → ℂ} {p l : Fin 3 → ℝ}
    {A1 R2f : Matrix (Fin 3) (Fin 3) ℂ} {R2c : Matrix (Fin 3) (Fin 3) ℝ}
    (hu : u = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 + s^2)/(2*ν*w*(ν^2 + s^2)) : ℝ) :
      ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 + s^2)) : ℝ) : ℂ) * I, ((-c*(-e +
      s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s + ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ)
      : ℂ) * I])
    (hr : r = ![((-e*w : ℝ) : ℂ) + ((ν*w : ℝ) : ℂ) * I, ((-ν^2 : ℝ) : ℂ) + ((-e*ν : ℝ) : ℂ) * I,
      ((-(e + s)*(e^2 + ν^2)/c : ℝ) : ℂ)])
    (hp : p = ![-w*(e + s), s*(e + s), -(e + s)*(e^2 + ν^2)/c])
    (hl : l = ![e/(w*(ν^2 + s^2)), 1/(ν^2 + s^2), -c/((e + s)*(ν^2 + s^2))])
    (hA1 : A1 = !![0, 0, 0; -((α : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I) + (β : ℂ) * (((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I)), 0, -((β : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2
      + s^2)) : ℝ) : ℂ) * I)); -((γ : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I)), 0, 0])
    (hR2c : R2c = !![0, 0, 0; -V^2*w*(α^2*c^2*e*w^2 + 3*α*β*c*e^3*w + 3*α*β*c*e^2*s*w -
      5*α*β*c*e*ν^2*w + α*β*c*ν^2*s*w - α*c^3*γ*w^2 + α₂*c^2*ν^2*s*w + 2*β^2*e^5 + 4*β^2*e^4*s -
      4*β^2*e^3*ν^2 + 2*β^2*e^3*s^2 - 2*β^2*e^2*ν^2*s - 6*β^2*e*ν^4 + 2*β^2*e*ν^2*s^2 - 6*β^2*ν^4*s
      - β*c^2*e^2*γ*w - β*c^2*e*γ*s*w - β*c^2*γ*ν^2*w + 2*β₂*c*e^2*ν^2*s + 2*β₂*c*e*ν^2*s^2 -
      6*β₂*c*ν^4*s)/(36*ν^6*s*(4*ν^2 + s^2)), 0, -V^2*c*w^2*(α*β*c*e*w + 2*β^2*e^3 + 2*β^2*e^2*s -
      6*β^2*e*ν^2 - β*c^2*γ*w + β₂*c*ν^2*s)/(36*ν^6*s*(4*ν^2 + s^2)); -V^2*c*w^2*(α*c*e*γ*w +
      2*β*e^3*γ + 2*β*e^2*γ*s - 6*β*e*γ*ν^2 - c^2*γ^2*w + c*γ₂*ν^2*s)/(36*ν^6*s*(4*ν^2 + s^2)), 0,
      0])
    (hR2f : R2f = !![0, 0, 0; ((-4*V*k*(2*α*c*e*s*w - 4*α*c*ν^2*w + α*c*s^2*w + 2*β*e^3*s +
      2*β*e^2*s^2 + 2*β*e*ν^2*s + 2*β*ν^2*s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((-2*V*k*(-4*α*c*e*ν^2*w + α*c*e*s^2*w - 8*α*c*ν^2*s*w - 4*β*e^3*ν^2 + β*e^3*s^2 -
      4*β*e^2*ν^2*s + β*e^2*s^3 - 4*β*e*ν^4 + β*e*ν^2*s^2 - 4*β*ν^4*s + β*ν^2*s^3)/(9*ν^3*(4*ν^2 +
      s^2)^2) : ℝ) : ℂ) * I, 0, ((-4*V*β*c*k*w*(2*e*s - 4*ν^2 + s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) :
      ℂ) + ((-2*V*β*c*k*w*(-4*e*ν^2 + e*s^2 - 8*ν^2*s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I;
      ((-4*V*c*γ*k*w*(2*e*s - 4*ν^2 + s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((-2*V*c*γ*k*w*(-4*e*ν^2 + e*s^2 - 8*ν^2*s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I, 0, 0]) :
    -(-((k : ℝ) : ℂ) * (u 1 * r 1)).im * ‖star u ⬝ᵥ (A1 *ᵥ r)‖ ^ 2 / (4 * (2 * ν)) + 2 / (2 * ν) *
      ((I * star (u ⬝ᵥ (A1 *ᵥ r) - star u ⬝ᵥ (A1 *ᵥ star r)) / 2 * ((u ⬝ᵥ (A1 *ᵥ star r)) / 2) *
      star (-((k : ℝ) : ℂ) * (u 1 * star (r 1)))).re + -(-((k : ℝ) : ℂ) * (u 1 * r 1)).im * ‖-((k :
      ℝ) : ℂ) * (u 1 * star (r 1))‖ ^ 2) + 2 * (-star (-((k : ℝ) : ℂ) * (u 1 * r 1)) * (-((k : ℝ) :
      ℂ) * (u 1 * (p 1 : ℂ)) * ((-s : ℝ) - ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * (-((k : ℝ) : ℂ) * ((l 1 :
      ℂ) * r 1)) + 1 / 4 * ((u ⬝ᵥ (A1 *ᵥ fun i => (p i : ℂ))) * ((-s : ℝ) + ((2 * ν / 2 : ℝ) : ℂ) *
      I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ (A1.map star *ᵥ r))) + 1 / 4 * ((u ⬝ᵥ (A1.map star *ᵥ fun i =>
      (p i : ℂ))) * ((-s : ℝ) - ((3 * (2 * ν) / 2 : ℝ) : ℂ) * I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ
      r))))).re + 2 * ((u ⬝ᵥ (A1 *ᵥ star r)) / 2 * star (1 / 2 * (-((k : ℝ) : ℂ) * (u 1 * (p 1 : ℂ))
      * ((-s : ℝ) - ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ star r))) + 1 / 2
      * ((u ⬝ᵥ (A1 *ᵥ fun i => (p i : ℂ))) * ((-s : ℝ) + ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * (-((k : ℝ) :
      ℂ) * ((l 1 : ℂ) * star (r 1)))))).re + 2 * (star (-((k : ℝ) : ℂ) * (u 1 * r 1)) * (u ⬝ᵥ
      (R2c.map (algebraMap ℝ ℂ) *ᵥ r))).re - ((u ⬝ᵥ (A1 *ᵥ star r)) / 2 * star (u ⬝ᵥ (R2f *ᵥ star
      r))).re = k ^ 3 * (e + s) * (e ^ 2 + ν ^ 2) * (ν ^ 2 - 3 * s ^ 2) / (8 * (ν ^ 2 + s ^ 2) ^ 3)
      + k * V ^ 2 * w ^ 2 * thresholdPoly w c e s ν α β γ β₂ γ₂ / (1728 * ν ^ 6 * s * (ν ^ 2 + s ^
      2) ^ 3 * (4 * ν ^ 2 + s ^ 2) ^ 2 * (9 * ν ^ 2 + s ^ 2)) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have h1 : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h2 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h3 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hQ1 : star u ⬝ᵥ (A1 *ᵥ r) = ((V*w*(-α*c*e^3*s*w - 2*α*c*e^2*ν^2*w - α*c*e^2*s^2*w -
      α*c*e*ν^2*s*w - 2*α*c*ν^4*w - α*c*ν^2*s^2*w - 2*β*e^5*s + 2*β*e^4*ν^2 - β*e^4*s^2 + β*e^3*s^3
      + 8*β*e^2*ν^4 - β*e^2*ν^2*s^2 + 2*β*e*ν^4*s + β*e*ν^2*s^3 + 6*β*ν^6 + c^2*e^2*γ*s*w +
      4*c^2*e*γ*ν^2*w + 2*c^2*e*γ*s^2*w - c^2*γ*ν^2*s*w)/(6*ν^2*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 +
      s^2)) : ℝ) : ℂ) + ((-V*w*(2*α*c*e^3*ν^2*w + α*c*e^3*s^2*w - α*c*e^2*ν^2*s*w + 2*α*c*e*ν^4*w +
      α*c*e*ν^2*s^2*w - α*c*ν^4*s*w + 4*β*e^5*ν^2 + 2*β*e^5*s^2 + 5*β*e^4*ν^2*s + 2*β*e^4*s^3 +
      4*β*e^3*ν^4 + 3*β*e^3*ν^2*s^2 + 14*β*e^2*ν^4*s + 5*β*e^2*ν^2*s^3 + β*e*ν^4*s^2 + 9*β*ν^6*s +
      3*β*ν^4*s^3 - 2*c^2*e^2*γ*ν^2*w - c^2*e^2*γ*s^2*w + 2*c^2*e*γ*ν^2*s*w + 2*c^2*γ*ν^4*w +
      c^2*γ*ν^2*s^2*w)/(6*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I := by
    rw [hu, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hQ3 : star u ⬝ᵥ (A1 *ᵥ star r) = ((V*w*(-α*c*e*s*w + 2*α*c*ν^2*w + α*c*s^2*w - 2*β*e^3*s +
      6*β*e^2*ν^2 + β*e^2*s^2 + 10*β*e*ν^2*s + 3*β*e*s^3 - 6*β*ν^4 - 2*β*ν^2*s^2 +
      c^2*γ*s*w)/(6*ν^2*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-V*w*(2*α*c*e*ν^2*w + α*c*e*s^2*w +
      α*c*ν^2*s*w + 4*β*e^3*ν^2 + 2*β*e^3*s^2 + 7*β*e^2*ν^2*s + 2*β*e^2*s^3 - 8*β*e*ν^4 -
      β*e*ν^2*s^2 - 5*β*ν^4*s - β*ν^2*s^3 - 2*c^2*γ*ν^2*w - c^2*γ*s^2*w)/(6*ν^3*(ν^2 + s^2)*(4*ν^2 +
      s^2)) : ℝ) : ℂ) * I := by
    rw [hu, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hQ2 : u ⬝ᵥ (A1 *ᵥ r) = ((-V*w*(-3*α*c*e*s*w + 2*α*c*ν^2*w - α*c*s^2*w - 6*β*e^3*s -
      2*β*e^2*ν^2 - 5*β*e^2*s^2 - 2*β*e*ν^2*s + β*e*s^3 - 6*β*ν^4 - 6*β*ν^2*s^2 +
      3*c^2*γ*s*w)/(6*ν^2*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((V*w*(-2*α*c*e*ν^2*w + α*c*e*s^2*w
      - 3*α*c*ν^2*s*w - 4*β*e^3*ν^2 + 2*β*e^3*s^2 - β*e^2*ν^2*s + 2*β*e^2*s^3 + 3*β*e*ν^2*s^2 +
      3*β*ν^4*s + 3*β*ν^2*s^3 + 2*c^2*γ*ν^2*w - c^2*γ*s^2*w)/(6*ν^3*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I := by
    rw [hu, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hg : u ⬝ᵥ (A1 *ᵥ star r) = ((-V*w*(-3*α*c*e^3*s*w - 2*α*c*e^2*ν^2*w + α*c*e^2*s^2*w -
      3*α*c*e*ν^2*s*w - 2*α*c*ν^4*w + α*c*ν^2*s^2*w - 6*β*e^5*s - 6*β*e^4*ν^2 - 3*β*e^4*s^2 +
      3*β*e^3*s^3 - 3*β*e^2*ν^2*s^2 + 6*β*e*ν^4*s + 3*β*e*ν^2*s^3 + 6*β*ν^6 + 3*c^2*e^2*γ*s*w +
      4*c^2*e*γ*ν^2*w - 2*c^2*e*γ*s^2*w - 3*c^2*γ*ν^2*s*w)/(6*ν^2*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 +
      s^2)) : ℝ) : ℂ) + ((V*w*(-2*α*c*e^3*ν^2*w + α*c*e^3*s^2*w + 3*α*c*e^2*ν^2*s*w - 2*α*c*e*ν^4*w
      + α*c*e*ν^2*s^2*w + 3*α*c*ν^4*s*w - 4*β*e^5*ν^2 + 2*β*e^5*s^2 + 5*β*e^4*ν^2*s + 2*β*e^4*s^3 +
      4*β*e^3*ν^4 + 7*β*e^3*ν^2*s^2 - 2*β*e^2*ν^4*s + β*e^2*ν^2*s^3 + 8*β*e*ν^6 + 5*β*e*ν^4*s^2 -
      7*β*ν^6*s - β*ν^4*s^3 + 2*c^2*e^2*γ*ν^2*w - c^2*e^2*γ*s^2*w - 6*c^2*e*γ*ν^2*s*w -
      2*c^2*γ*ν^4*w + c^2*γ*ν^2*s^2*w)/(6*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I
      := by
    rw [hu, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have huAp : u ⬝ᵥ (A1 *ᵥ fun i => (p i : ℂ)) = ((-V*w*(e + s)*(-3*α*c*e^2*s*w - 3*α*c*ν^2*s*w -
      6*β*e^4*s - 4*β*e^3*ν^2 - β*e^3*s^2 - 4*β*e^2*ν^2*s + 2*β*e^2*s^3 - 4*β*e*ν^4 - β*e*ν^2*s^2 +
      2*β*ν^4*s + 2*β*ν^2*s^3 + 3*c^2*e*γ*s*w + 2*c^2*γ*ν^2*w - c^2*γ*s^2*w)/(6*ν^2*(e^2 + ν^2)*(ν^2
      + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((V*w*(e + s)*(-2*α*c*e^2*ν^2*w + α*c*e^2*s^2*w -
      2*α*c*ν^4*w + α*c*ν^2*s^2*w - 4*β*e^4*ν^2 + 2*β*e^4*s^2 + 4*β*e^3*ν^2*s + β*e^3*s^3 +
      6*β*e^2*ν^2*s^2 + 4*β*e*ν^4*s + β*e*ν^2*s^3 + 4*β*ν^6 + 4*β*ν^4*s^2 + 2*c^2*e*γ*ν^2*w -
      c^2*e*γ*s^2*w - 3*c^2*γ*ν^2*s*w)/(6*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I
      := by
    rw [hu, hA1, hp]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hlAbr : (fun j => (l j : ℂ)) ⬝ᵥ (A1.map star *ᵥ r) = ((-V*w*(α*c*e^2*s*w + 2*α*c*e*ν^2*w +
      α*c*e*s^2*w + 2*α*c*ν^2*s*w + 2*β*e^4*s + 6*β*e^3*ν^2 + 4*β*e^3*s^2 + 8*β*e^2*ν^2*s +
      2*β*e^2*s^3 - 6*β*e*ν^4 + β*e*ν^2*s^2 - 6*β*ν^4*s - β*ν^2*s^3 - c^2*e*γ*s*w -
      2*c^2*γ*ν^2*w)/(3*ν^2*(e + s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((V*w*(-2*α*c*e^2*w -
      α*c*e*s*w + α*c*s^2*w - 4*β*e^4 - 5*β*e^3*s + 8*β*e^2*ν^2 + 2*β*e^2*s^2 + 7*β*e*ν^2*s +
      3*β*e*s^3 - β*ν^2*s^2 + 2*c^2*e*γ*w - c^2*γ*s*w)/(3*ν*(e + s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I := by
    rw [hl, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have huAbp : u ⬝ᵥ (A1.map star *ᵥ fun i => (p i : ℂ)) = ((V*w*(e + s)*(-α*c*e^2*s*w - α*c*ν^2*s*w
      - 2*β*e^4*s + 4*β*e^3*ν^2 + β*e^3*s^2 + 4*β*e^2*ν^2*s + 2*β*e^2*s^3 + 4*β*e*ν^4 + β*e*ν^2*s^2
      + 6*β*ν^4*s + 2*β*ν^2*s^3 + c^2*e*γ*s*w + 2*c^2*γ*ν^2*w + c^2*γ*s^2*w)/(6*ν^2*(e^2 + ν^2)*(ν^2
      + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((V*w*(e + s)*(2*α*c*e^2*ν^2*w + α*c*e^2*s^2*w + 2*α*c*ν^4*w
      + α*c*ν^2*s^2*w + 4*β*e^4*ν^2 + 2*β*e^4*s^2 + 4*β*e^3*ν^2*s + β*e^3*s^3 + 2*β*e^2*ν^2*s^2 +
      4*β*e*ν^4*s + β*e*ν^2*s^3 - 4*β*ν^6 - 2*c^2*e*γ*ν^2*w - c^2*e*γ*s^2*w +
      c^2*γ*ν^2*s*w)/(6*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I := by
    rw [hu, hA1, hp]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hlAr : (fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ r) = ((-V*w*(α*c*e^2*s*w - 2*α*c*e*ν^2*w + α*c*e*s^2*w
      - 2*α*c*ν^2*s*w + 2*β*e^4*s + 2*β*e^3*ν^2 + 4*β*e^3*s^2 + 4*β*e^2*ν^2*s + 2*β*e^2*s^3 +
      6*β*e*ν^4 + 5*β*e*ν^2*s^2 + 6*β*ν^4*s + 3*β*ν^2*s^3 - c^2*e*γ*s*w + 2*c^2*γ*ν^2*w)/(3*ν^2*(e +
      s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-V*w*(-2*α*c*e^2*w - 3*α*c*e*s*w - α*c*s^2*w -
      4*β*e^4 - 7*β*e^3*s - 2*β*e^2*s^2 - 3*β*e*ν^2*s + β*e*s^3 - 3*β*ν^2*s^2 + 2*c^2*e*γ*w +
      c^2*γ*s*w)/(3*ν*(e + s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I := by
    rw [hl, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have hlArb : (fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ star r) = ((-V*w*(α*c*e^2*s*w + 2*α*c*e*ν^2*w +
      α*c*e*s^2*w + 2*α*c*ν^2*s*w + 2*β*e^4*s + 6*β*e^3*ν^2 + 4*β*e^3*s^2 + 8*β*e^2*ν^2*s +
      2*β*e^2*s^3 - 6*β*e*ν^4 + β*e*ν^2*s^2 - 6*β*ν^4*s - β*ν^2*s^3 - c^2*e*γ*s*w -
      2*c^2*γ*ν^2*w)/(3*ν^2*(e + s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-V*w*(-2*α*c*e^2*w -
      α*c*e*s*w + α*c*s^2*w - 4*β*e^4 - 5*β*e^3*s + 8*β*e^2*ν^2 + 2*β*e^2*s^2 + 7*β*e*ν^2*s +
      3*β*e*s^3 - β*ν^2*s^2 + 2*c^2*e*γ*w - c^2*γ*s*w)/(3*ν*(e + s)*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I := by
    rw [hl, hA1, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have huR2cr : u ⬝ᵥ (R2c.map (algebraMap ℝ ℂ) *ᵥ r) = ((-V^2*w^2*(α^2*c^2*e^2*w^2 + α^2*c^2*e*s*w^2
      + 4*α*β*c*e^4*w + 7*α*β*c*e^3*s*w - 4*α*β*c*e^2*ν^2*w + 3*α*β*c*e^2*s^2*w - 3*α*β*c*e*ν^2*s*w
      + α*β*c*ν^2*s^2*w - 2*α*c^3*e*γ*w^2 - α*c^3*γ*s*w^2 + α₂*c^2*e*ν^2*s*w + α₂*c^2*ν^2*s^2*w +
      4*β^2*e^6 + 10*β^2*e^5*s - 8*β^2*e^4*ν^2 + 8*β^2*e^4*s^2 - 8*β^2*e^3*ν^2*s + 2*β^2*e^3*s^3 -
      12*β^2*e^2*ν^4 + 2*β^2*e^2*ν^2*s^2 - 18*β^2*e*ν^4*s + 2*β^2*e*ν^2*s^3 - 6*β^2*ν^4*s^2 -
      4*β*c^2*e^3*γ*w - 5*β*c^2*e^2*γ*s*w + 4*β*c^2*e*γ*ν^2*w - β*c^2*e*γ*s^2*w - 2*β*c^2*γ*ν^2*s*w
      + 3*β₂*c*e^3*ν^2*s + 5*β₂*c*e^2*ν^2*s^2 - 5*β₂*c*e*ν^4*s + 2*β₂*c*e*ν^2*s^3 - 5*β₂*c*ν^4*s^2 +
      c^4*γ^2*w^2 - c^3*γ₂*ν^2*s*w)/(72*ν^6*s*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((-V^2*w^2*(α^2*c^2*e^2*s*w^2 - α^2*c^2*e*ν^2*w^2 + 4*α*β*c*e^4*s*w - 3*α*β*c*e^3*ν^2*w +
      4*α*β*c*e^3*s^2*w - 7*α*β*c*e^2*ν^2*s*w + 5*α*β*c*e*ν^4*w + 2*α*β*c*e*ν^2*s^2*w -
      α*β*c*ν^4*s*w - 2*α*c^3*e*γ*s*w^2 + α*c^3*γ*ν^2*w^2 + α₂*c^2*e*ν^2*s^2*w - α₂*c^2*ν^4*s*w +
      4*β^2*e^6*s - 2*β^2*e^5*ν^2 + 8*β^2*e^5*s^2 - 12*β^2*e^4*ν^2*s + 4*β^2*e^4*s^3 + 4*β^2*e^3*ν^4
      - 6*β^2*e^3*ν^2*s^2 - 10*β^2*e^2*ν^4*s + 4*β^2*e^2*ν^2*s^3 + 6*β^2*e*ν^6 - 14*β^2*e*ν^4*s^2 +
      6*β^2*ν^6*s - 4*β*c^2*e^3*γ*s*w + β*c^2*e^2*γ*ν^2*w - 4*β*c^2*e^2*γ*s^2*w +
      5*β*c^2*e*γ*ν^2*s*w + β*c^2*γ*ν^4*w - β*c^2*γ*ν^2*s^2*w + 3*β₂*c*e^3*ν^2*s^2 -
      2*β₂*c*e^2*ν^4*s + 3*β₂*c*e^2*ν^2*s^3 - 7*β₂*c*e*ν^4*s^2 + 6*β₂*c*ν^6*s + β₂*c*ν^4*s^3 +
      c^4*γ^2*s*w^2 - c^3*γ₂*ν^2*s^2*w)/(72*ν^7*s*(ν^2 + s^2)*(4*ν^2 + s^2)) : ℝ) : ℂ) * I := by
    rw [hu, hR2c, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have huR2frb : u ⬝ᵥ (R2f *ᵥ star r) = ((V*k*w*(-8*α*c*e^4*ν^2*s*w + α*c*e^4*s^3*w +
      4*α*c*e^3*ν^4*w - 5*α*c*e^3*ν^2*s^2*w - 24*α*c*e^2*ν^4*s*w + 3*α*c*e^2*ν^2*s^3*w +
      4*α*c*e*ν^6*w - 5*α*c*e*ν^4*s^2*w - 16*α*c*ν^6*s*w + 2*α*c*ν^4*s^3*w - 16*β*e^6*ν^2*s +
      2*β*e^6*s^3 + 4*β*e^5*ν^4 - 21*β*e^5*ν^2*s^2 + 2*β*e^5*s^4 - 28*β*e^4*ν^4*s - β*e^4*ν^2*s^3 +
      8*β*e^3*ν^6 - 42*β*e^3*ν^4*s^2 + 4*β*e^3*ν^2*s^4 - 8*β*e^2*ν^6*s - 8*β*e^2*ν^4*s^3 + 4*β*e*ν^8
      - 21*β*e*ν^6*s^2 + 2*β*e*ν^4*s^4 + 4*β*ν^8*s - 5*β*ν^6*s^3 + 8*c^2*e^3*γ*ν^2*s*w -
      c^2*e^3*γ*s^3*w + 24*c^2*e*γ*ν^4*s*w - 3*c^2*e*γ*ν^2*s^3*w + 8*c^2*γ*ν^6*w -
      10*c^2*γ*ν^4*s^2*w)/(9*ν^4*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((-V*k*w*(-4*α*c*e^4*ν^2*w + 5*α*c*e^4*s^2*w - 8*α*c*e^3*ν^2*s*w + α*c*e^3*s^3*w -
      12*α*c*e^2*ν^4*w + 15*α*c*e^2*ν^2*s^2*w - 8*α*c*e*ν^4*s*w + α*c*e*ν^2*s^3*w - 8*α*c*ν^6*w +
      10*α*c*ν^4*s^2*w - 8*β*e^6*ν^2 + 10*β*e^6*s^2 - 16*β*e^5*ν^2*s + 11*β*e^5*s^3 - 16*β*e^4*ν^4 +
      12*β*e^4*ν^2*s^2 + β*e^4*s^4 - 32*β*e^3*ν^4*s + 22*β*e^3*ν^2*s^3 - 8*β*e^2*ν^6 -
      6*β*e^2*ν^4*s^2 + 2*β*e^2*ν^2*s^4 - 16*β*e*ν^6*s + 11*β*e*ν^4*s^3 - 8*β*ν^6*s^2 + β*ν^4*s^4 +
      4*c^2*e^3*γ*ν^2*w - 5*c^2*e^3*γ*s^2*w + 12*c^2*e*γ*ν^4*w - 15*c^2*e*γ*ν^2*s^2*w -
      16*c^2*γ*ν^4*s*w + 2*c^2*γ*ν^2*s^3*w)/(9*ν^3*(e^2 + ν^2)*(ν^2 + s^2)*(4*ν^2 + s^2)^2) : ℝ) :
      ℂ) * I := by
    rw [hu, hR2f, hr]
    apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, -Complex.ofReal_div,
      -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
      -Complex.ofReal_pow, -Complex.ofReal_inv] <;> field_simp <;> ring
  have e1 : -(-((k : ℝ) : ℂ) * (u 1 * r 1)).im * ‖star u ⬝ᵥ (A1 *ᵥ r)‖ ^ 2 / (4 * (2 * ν)) =
      V^2*k*w^2*(e + s)*(α^2*c^2*e^2*w^2 + α^2*c^2*ν^2*w^2 + 4*α*β*c*e^4*w + 4*α*β*c*e^3*s*w -
      2*α*β*c*e^2*ν^2*w + 4*α*β*c*e*ν^2*s*w - 6*α*β*c*ν^4*w - 2*α*c^3*e*γ*w^2 + 4*β^2*e^6 +
      8*β^2*e^5*s + β^2*e^4*ν^2 + 4*β^2*e^4*s^2 + 14*β^2*e^3*ν^2*s + 6*β^2*e^2*ν^4 +
      13*β^2*e^2*ν^2*s^2 + 6*β^2*e*ν^4*s + 9*β^2*ν^6 + 9*β^2*ν^4*s^2 - 4*β*c^2*e^3*γ*w -
      4*β*c^2*e^2*γ*s*w + 12*β*c^2*e*γ*ν^2*w + 6*β*c^2*γ*ν^2*s*w + c^4*γ^2*w^2)/(576*ν^6*(ν^2 +
      s^2)^2*(4*ν^2 + s^2)) := by
    rw [hQ1]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [hu, hr]
    simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  have e2 : 2 / (2 * ν) * ((I * star (u ⬝ᵥ (A1 *ᵥ r) - star u ⬝ᵥ (A1 *ᵥ star r)) / 2 * ((u ⬝ᵥ (A1 *ᵥ
      star r)) / 2) * star (-((k : ℝ) : ℂ) * (u 1 * star (r 1)))).re + -(-((k : ℝ) : ℂ) * (u 1 * r
      1)).im * ‖-((k : ℝ) : ℂ) * (u 1 * star (r 1))‖ ^ 2) = -k*(V^2*α*β*c*e^4*s*w^3 -
      V^2*α*β*c*e^3*ν^2*w^3 + V^2*α*β*c*e^3*s^2*w^3 - V^2*α*β*c*e*ν^4*w^3 + V^2*α*β*c*e*ν^2*s^2*w^3
      - V^2*α*β*c*ν^4*s*w^3 + V^2*α*c^3*e*γ*s*w^4 - V^2*α*c^3*γ*ν^2*w^4 + 2*V^2*β^2*e^6*s*w^2 -
      3*V^2*β^2*e^5*ν^2*w^2 + 4*V^2*β^2*e^5*s^2*w^2 - 8*V^2*β^2*e^4*ν^2*s*w^2 +
      2*V^2*β^2*e^4*s^3*w^2 - 4*V^2*β^2*e^3*ν^2*s^2*w^2 - 7*V^2*β^2*e^2*ν^4*s*w^2 +
      V^2*β^2*e^2*ν^2*s^3*w^2 + 3*V^2*β^2*e*ν^6*w^2 - 8*V^2*β^2*e*ν^4*s^2*w^2 + 3*V^2*β^2*ν^6*s*w^2
      - V^2*β^2*ν^4*s^3*w^2 + V^2*β*c^2*e^3*γ*s*w^3 + V^2*β*c^2*e^2*γ*ν^2*w^3 +
      V^2*β*c^2*e^2*γ*s^2*w^3 + 3*V^2*β*c^2*γ*ν^4*w^3 + 2*V^2*β*c^2*γ*ν^2*s^2*w^3 -
      V^2*c^4*γ^2*s*w^4 - 72*e^3*k^2*ν^8 - 18*e^3*k^2*ν^6*s^2 - 72*e^2*k^2*ν^8*s -
      18*e^2*k^2*ν^6*s^3 - 72*e*k^2*ν^10 - 18*e*k^2*ν^8*s^2 - 72*k^2*ν^10*s -
      18*k^2*ν^8*s^3)/(144*ν^6*(ν^2 + s^2)^2*(4*ν^2 + s^2)) := by
    rw [hQ3, hQ2, hg]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [hu, hr]
    simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  have e3 : 2 * (-star (-((k : ℝ) : ℂ) * (u 1 * r 1)) * (-((k : ℝ) : ℂ) * (u 1 * (p 1 : ℂ)) * ((-s :
      ℝ) - ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * (-((k : ℝ) : ℂ) * ((l 1 : ℂ) * r 1)) + 1 / 4 * ((u ⬝ᵥ (A1
      *ᵥ fun i => (p i : ℂ))) * ((-s : ℝ) + ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ
      (A1.map star *ᵥ r))) + 1 / 4 * ((u ⬝ᵥ (A1.map star *ᵥ fun i => (p i : ℂ))) * ((-s : ℝ) - ((3 *
      (2 * ν) / 2 : ℝ) : ℂ) * I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ r))))).re =
      -k*(-3*V^2*α^2*c^2*e^3*ν^2*w^4 + V^2*α^2*c^2*e^3*s^2*w^4 - 3*V^2*α^2*c^2*e^2*ν^2*s*w^4 +
      V^2*α^2*c^2*e^2*s^3*w^4 - 3*V^2*α^2*c^2*e*ν^4*w^4 + V^2*α^2*c^2*e*ν^2*s^2*w^4 -
      3*V^2*α^2*c^2*ν^4*s*w^4 + V^2*α^2*c^2*ν^2*s^3*w^4 - 12*V^2*α*β*c*e^5*ν^2*w^3 +
      4*V^2*α*β*c*e^5*s^2*w^3 - 26*V^2*α*β*c*e^4*ν^2*s*w^3 + 6*V^2*α*β*c*e^4*s^3*w^3 +
      3*V^2*α*β*c*e^3*ν^4*w^3 - 20*V^2*α*β*c*e^3*ν^2*s^2*w^3 + V^2*α*β*c*e^3*s^4*w^3 -
      11*V^2*α*β*c*e^2*ν^4*s*w^3 - 4*V^2*α*β*c*e^2*ν^2*s^3*w^3 - V^2*α*β*c*e^2*s^5*w^3 +
      15*V^2*α*β*c*e*ν^6*w^3 - 24*V^2*α*β*c*e*ν^4*s^2*w^3 + V^2*α*β*c*e*ν^2*s^4*w^3 +
      15*V^2*α*β*c*ν^6*s*w^3 - 10*V^2*α*β*c*ν^4*s^3*w^3 - V^2*α*β*c*ν^2*s^5*w^3 +
      6*V^2*α*c^3*e^2*γ*ν^2*w^4 - 2*V^2*α*c^3*e^2*γ*s^2*w^4 + 8*V^2*α*c^3*e*γ*ν^2*s*w^4 +
      3*V^2*α*c^3*γ*ν^4*w^4 + 4*V^2*α*c^3*γ*ν^2*s^2*w^4 + V^2*α*c^3*γ*s^4*w^4 -
      12*V^2*β^2*e^7*ν^2*w^2 + 4*V^2*β^2*e^7*s^2*w^2 - 40*V^2*β^2*e^6*ν^2*s*w^2 +
      8*V^2*β^2*e^6*s^3*w^2 + 18*V^2*β^2*e^5*ν^4*w^2 - 55*V^2*β^2*e^5*ν^2*s^2*w^2 +
      3*V^2*β^2*e^5*s^4*w^2 + 29*V^2*β^2*e^4*ν^4*s*w^2 - 25*V^2*β^2*e^4*ν^2*s^3*w^2 -
      2*V^2*β^2*e^4*s^5*w^2 + 12*V^2*β^2*e^3*ν^6*w^2 + 4*V^2*β^2*e^3*ν^4*s^2*w^2 +
      11*V^2*β^2*e^3*ν^2*s^4*w^2 - V^2*β^2*e^3*s^6*w^2 + 51*V^2*β^2*e^2*ν^6*s*w^2 -
      9*V^2*β^2*e^2*ν^4*s^3*w^2 + 8*V^2*β^2*e^2*ν^2*s^5*w^2 - 18*V^2*β^2*e*ν^8*w^2 +
      63*V^2*β^2*e*ν^6*s^2*w^2 + 8*V^2*β^2*e*ν^4*s^4*w^2 - V^2*β^2*e*ν^2*s^6*w^2 -
      18*V^2*β^2*ν^8*s*w^2 + 24*V^2*β^2*ν^6*s^3*w^2 + 10*V^2*β^2*ν^4*s^5*w^2 +
      12*V^2*β*c^2*e^4*γ*ν^2*w^3 - 4*V^2*β*c^2*e^4*γ*s^2*w^3 + 30*V^2*β*c^2*e^3*γ*ν^2*s*w^3 -
      2*V^2*β*c^2*e^3*γ*s^3*w^3 + 36*V^2*β*c^2*e^2*γ*ν^2*s^2*w^3 + 4*V^2*β*c^2*e^2*γ*s^4*w^3 +
      5*V^2*β*c^2*e*γ*ν^4*s*w^3 + 16*V^2*β*c^2*e*γ*ν^2*s^3*w^3 + 3*V^2*β*c^2*e*γ*s^5*w^3 -
      6*V^2*β*c^2*γ*ν^6*w^3 + 4*V^2*β*c^2*γ*ν^4*s^2*w^3 + 2*V^2*β*c^2*γ*ν^2*s^4*w^3 -
      3*V^2*c^4*e*γ^2*ν^2*w^4 + V^2*c^4*e*γ^2*s^2*w^4 - 5*V^2*c^4*γ^2*ν^2*s*w^4 -
      V^2*c^4*γ^2*s^3*w^4 + 648*e^3*k^2*ν^8*s^2 + 234*e^3*k^2*ν^6*s^4 + 18*e^3*k^2*ν^4*s^6 +
      648*e^2*k^2*ν^8*s^3 + 234*e^2*k^2*ν^6*s^5 + 18*e^2*k^2*ν^4*s^7 + 648*e*k^2*ν^10*s^2 +
      234*e*k^2*ν^8*s^4 + 18*e*k^2*ν^6*s^6 + 648*k^2*ν^10*s^3 + 234*k^2*ν^8*s^5 +
      18*k^2*ν^6*s^7)/(36*ν^4*(ν^2 + s^2)^3*(4*ν^2 + s^2)*(9*ν^2 + s^2)) := by
    rw [huAp, hlAbr, huAbp, hlAr]
    simp only [hu, hr, hp, hl]
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, -Complex.ofReal_div,
        -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  have e4 : 2 * ((u ⬝ᵥ (A1 *ᵥ star r)) / 2 * star (1 / 2 * (-((k : ℝ) : ℂ) * (u 1 * (p 1 : ℂ)) *
      ((-s : ℝ) - ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * ((fun j => (l j : ℂ)) ⬝ᵥ (A1 *ᵥ star r))) + 1 / 2 *
      ((u ⬝ᵥ (A1 *ᵥ fun i => (p i : ℂ))) * ((-s : ℝ) + ((2 * ν / 2 : ℝ) : ℂ) * I)⁻¹ * (-((k : ℝ) :
      ℂ) * ((l 1 : ℂ) * star (r 1)))))).re = V^2*k*w^2*(-α^2*c^2*e^3*ν^2*w^2 + α^2*c^2*e^3*s^2*w^2 -
      α^2*c^2*e^2*ν^2*s*w^2 + α^2*c^2*e^2*s^3*w^2 - α^2*c^2*e*ν^4*w^2 + α^2*c^2*e*ν^2*s^2*w^2 -
      α^2*c^2*ν^4*s*w^2 + α^2*c^2*ν^2*s^3*w^2 - 4*α*β*c*e^5*ν^2*w + 4*α*β*c*e^5*s^2*w -
      8*α*β*c*e^4*ν^2*s*w + 8*α*β*c*e^4*s^3*w + α*β*c*e^3*ν^4*w - 7*α*β*c*e^3*ν^2*s^2*w +
      4*α*β*c*e^3*s^4*w - 3*α*β*c*e^2*ν^4*s*w + α*β*c*e^2*ν^2*s^3*w + 5*α*β*c*e*ν^6*w -
      11*α*β*c*e*ν^4*s^2*w + 4*α*β*c*e*ν^2*s^4*w + 5*α*β*c*ν^6*s*w - 7*α*β*c*ν^4*s^3*w +
      2*α*c^3*e^2*γ*ν^2*w^2 - 2*α*c^3*e^2*γ*s^2*w^2 + 3*α*c^3*e*γ*ν^2*s*w^2 - α*c^3*e*γ*s^3*w^2 -
      4*β^2*e^7*ν^2 + 4*β^2*e^7*s^2 - 12*β^2*e^6*ν^2*s + 12*β^2*e^6*s^3 + 4*β^2*e^5*ν^4 -
      22*β^2*e^5*ν^2*s^2 + 12*β^2*e^5*s^4 + 3*β^2*e^4*ν^4*s - 19*β^2*e^4*ν^2*s^3 + 4*β^2*e^4*s^5 +
      2*β^2*e^3*ν^6 - 8*β^2*e^3*ν^4*s^2 + 9*β^2*e^2*ν^6*s - 20*β^2*e^2*ν^4*s^3 + 5*β^2*e^2*ν^2*s^5 -
      6*β^2*e*ν^8 + 18*β^2*e*ν^6*s^2 - 12*β^2*e*ν^4*s^4 - 6*β^2*ν^8*s + 11*β^2*ν^6*s^3 + β^2*ν^4*s^5
      + 4*β*c^2*e^4*γ*ν^2*w - 4*β*c^2*e^4*γ*s^2*w + 10*β*c^2*e^3*γ*ν^2*s*w - 6*β*c^2*e^3*γ*s^3*w -
      2*β*c^2*e^2*γ*ν^4*w + 12*β*c^2*e^2*γ*ν^2*s^2*w - 2*β*c^2*e^2*γ*s^4*w - 2*β*c^2*e*γ*ν^4*s*w +
      2*β*c^2*e*γ*ν^2*s^3*w + 3*β*c^2*γ*ν^4*s^2*w - β*c^2*γ*ν^2*s^4*w - c^4*e*γ^2*ν^2*w^2 +
      c^4*e*γ^2*s^2*w^2 - 2*c^4*γ^2*ν^2*s*w^2)/(72*ν^6*(ν^2 + s^2)^3*(4*ν^2 + s^2)) := by
    rw [hg, huAp, hlArb]
    simp only [hu, hr, hp, hl]
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, -Complex.ofReal_div,
        -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  have e5 : 2 * (star (-((k : ℝ) : ℂ) * (u 1 * r 1)) * (u ⬝ᵥ (R2c.map (algebraMap ℝ ℂ) *ᵥ r))).re =
      V^2*k*w^2*(α*β*c*e^4*w + α*β*c*e^3*s*w + α*β*c*e^2*ν^2*w + α*β*c*e*ν^2*s*w - α*c^3*e*γ*w^2 +
      2*β^2*e^6 + 4*β^2*e^5*s - 4*β^2*e^4*ν^2 + 2*β^2*e^4*s^2 - 2*β^2*e^3*ν^2*s - 6*β^2*e^2*ν^4 +
      2*β^2*e^2*ν^2*s^2 - 6*β^2*e*ν^4*s - 3*β*c^2*e^3*γ*w - 3*β*c^2*e^2*γ*s*w + 5*β*c^2*e*γ*ν^2*w -
      β*c^2*γ*ν^2*s*w + β₂*c*e^3*ν^2*s + β₂*c*e^2*ν^2*s^2 + β₂*c*e*ν^4*s + β₂*c*ν^4*s^2 +
      c^4*γ^2*w^2 - c^3*γ₂*ν^2*s*w)/(72*ν^6*s*(ν^2 + s^2)*(4*ν^2 + s^2)) := by
    rw [huR2cr]
    simp only [hu, hr]
    simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  have e6 : ((u ⬝ᵥ (A1 *ᵥ star r)) / 2 * star (u ⬝ᵥ (R2f *ᵥ star r))).re =
      -V^2*k*w^2*(2*α^2*c^2*e^3*w^2 + 2*α^2*c^2*e^2*s*w^2 + 2*α^2*c^2*e*ν^2*w^2 +
      2*α^2*c^2*ν^2*s*w^2 + 8*α*β*c*e^5*w + 16*α*β*c*e^4*s*w - 4*α*β*c*e^3*ν^2*w + 8*α*β*c*e^3*s^2*w
      + 4*α*β*c*e^2*ν^2*s*w - 12*α*β*c*e*ν^4*w + 8*α*β*c*e*ν^2*s^2*w - 12*α*β*c*ν^4*s*w -
      4*α*c^3*e^2*γ*w^2 - 4*α*c^3*e*γ*s*w^2 + 8*β^2*e^7 + 24*β^2*e^6*s - 14*β^2*e^5*ν^2 +
      24*β^2*e^5*s^2 - 18*β^2*e^4*ν^2*s + 8*β^2*e^4*s^3 - 16*β^2*e^3*ν^4 + 3*β^2*e^3*ν^2*s^2 -
      36*β^2*e^2*ν^4*s + 7*β^2*e^2*ν^2*s^3 + 6*β^2*e*ν^6 - 21*β^2*e*ν^4*s^2 + 6*β^2*ν^6*s -
      β^2*ν^4*s^3 - 8*β*c^2*e^4*γ*w - 16*β*c^2*e^3*γ*s*w + 8*β*c^2*e^2*γ*ν^2*w - 8*β*c^2*e^2*γ*s^2*w
      + 4*β*c^2*e*γ*ν^2*s*w + 12*β*c^2*γ*ν^4*w - β*c^2*γ*ν^2*s^2*w + 2*c^4*e*γ^2*w^2 +
      2*c^4*γ^2*s*w^2)/(108*ν^6*(ν^2 + s^2)*(4*ν^2 + s^2)^2) := by
    rw [hg, huR2frb]
    simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_pow, -Complex.ofReal_inv]
    field_simp
    ring
  rw [e1, e2, e3, e4, e5, e6, thresholdPoly]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- `thresholdMixed` as two real rational terms (`threshold_core` with the closed-form modal
data `hopf_closed`, `hopfRes_closed`). -/
@[tmio M, powerlib_domain] private theorem thresholdMixed_two (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    m.thresholdMixed = (m.Dh / (2 * m.H)) ^ 3 * (-1 / m.tau + m.sigma) * ((-1 / m.tau) ^ 2 + m.ν ^
      2) * (m.ν ^ 2 - 3 * m.sigma ^ 2) / (8 * (m.ν ^ 2 + m.sigma ^ 2) ^ 3) + m.Dh / (2 * m.H) *
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * thresholdPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma
      m.ν (m.K1δ / (2 * m.H)) (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.K1δE / (2 * m.H)) (m.K4δδ /
      m.Td0) / (1728 * m.ν ^ 6 * m.sigma * (m.ν ^ 2 + m.sigma ^ 2) ^ 3 * (4 * m.ν ^ 2 + m.sigma ^ 2)
      ^ 2 * (9 * m.ν ^ 2 + m.sigma ^ 2)) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  have hes : -1 / (m.K3 * m.Td0) + m.sigma ≠ 0 := by
    rw [show -1 / (m.K3 * m.Td0) + m.sigma = m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]
    exact div_ne_zero hD0 (by positivity)
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hD : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  rw [show (-1 / m.tau) = -1 / (m.K3 * m.Td0) from rfl]
  set e := -1 / (m.K3 * m.Td0) with he
  set c := -m.K2 / (2 * m.H) with hcd
  set k := m.Dh / (2 * m.H) with hk
  set V := m.Vh / m.Td0 with hV
  set α := m.K1δ / (2 * m.H) with hα
  set β := m.K1E / (2 * m.H) with hβ'
  set γ := m.K4δ / m.Td0 with hγ'
  set α₂ := m.K1δδ / (2 * m.H) with hα₂
  set β₂ := m.K1δE / (2 * m.H) with hβ₂
  set γ₂ := m.K4δδ / m.Td0 with hγ₂
  set w := m.ω₀ with hw
  set s := m.sigma with hs
  set ν := m.ν with hνd
  obtain ⟨hc, hr, hu, hp, hl, hz⟩ := hopf_closed hω.ne' hν hσ hes hA hD V
  have hres := hopfRes_closed hc hA hD
  have hH2 : (2 * m.H) ≠ 0 := by positivity
  have hν0 : ν ≠ 0 := hν.ne'
  have hs0 : s ≠ 0 := hσ.ne'
  have hn : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h4 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have he2 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hu' : m.leftVec = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 + s^2)/(2*ν*w*(ν^2 +
      s^2)) : ℝ) : ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 + s^2)) : ℝ) : ℂ) * I,
      ((-c*(-e + s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s + ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 +
      s^2)) : ℝ) : ℂ) * I] := by
    simp only [leftVec]; rw [hb]; exact hu
  have hp' : m.fieldRight = ![-w*(e + s), s*(e + s), -(e + s)*(e^2 + ν^2)/c] := by
    simp only [fieldRight]; rw [hb]; exact hp
  have hl' : m.fieldLeft = ![e/(w*(ν^2 + s^2)), 1/(ν^2 + s^2), -c/((e + s)*(ν^2 + s^2))] := by
    simp only [fieldLeft]; rw [hb]; exact hl
  have hz' : m.z = ![((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I, ((-4*V*c/(3*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*c*s/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I,
      ((-V*(e^2*s + 4*e*ν^2 + e*s^2 + ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2
      + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I] := by
    simp only [z]; rw [hb]; exact hz
  have hr' : m.rightVec = ![((-e*w : ℝ) : ℂ) + ((ν*w : ℝ) : ℂ) * I, ((-ν^2 : ℝ) : ℂ) + ((-e*ν : ℝ) :
      ℂ) * I, ((-(e + s)*(e^2 + ν^2)/c : ℝ) : ℂ)] := hr
  have hA1 : m.pumpMatrix = !![0, 0, 0; -((α : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I) + (β : ℂ) * (((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I)), 0, -((β : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((2*V*c*w/(3*ν*(4*ν^2
      + s^2)) : ℝ) : ℂ) * I)); -((γ : ℂ) * (((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I)), 0, 0] := by
    simp only [pumpMatrix, hz']
    ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ', hγ']
    all_goals ring
  have hK1δ : m.K1δ = 2 * m.H * α := by rw [hα]; field_simp
  have hK1E : m.K1E = 2 * m.H * β := by rw [hβ']; field_simp
  have hK4δ : m.K4δ = m.Td0 * γ := by rw [hγ']; field_simp
  have hK1δδ : m.K1δδ = 2 * m.H * α₂ := by rw [hα₂]; field_simp
  have hK1δE : m.K1δE = 2 * m.H * β₂ := by rw [hβ₂]; field_simp
  have hK4δδ : m.K4δδ = m.Td0 * γ₂ := by rw [hγ₂]; field_simp
  have hDh : m.Dh = 2 * m.H * k := by rw [hk]; field_simp
  have hVh : m.Vh = m.Td0 * V := by rw [hV]; field_simp
  have hv0 : (fun j => ((m.hZero m.z j : ℝ) : ℂ)) 0 = 0 := by simp [hZero]
  have hw00 : m.w0 0 = V^2*c*w^2*(α*c*e*w + 2*β*e^3 + 2*β*e^2*s - 6*β*e*ν^2 -
      c^2*γ*w)/(36*ν^6*s*(4*ν^2 + s^2)) := by
    simp only [w0, res]; rw [hb, (hres 0 _ hv0).1]
    simp [hZero, hz', Complex.inv_re, Complex.normSq_apply, hK1δ, hK1E, hK4δ, ← Complex.ofReal_pow,
      -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv]
    field_simp; ring
  have hw02 : m.w0 2 = V^2*w*(α*c*e^3*w + α*c*e^2*s*w + α*c*e*ν^2*w + α*c*ν^2*s*w + 2*β*e^5 +
      4*β*e^4*s - 4*β*e^3*ν^2 + 2*β*e^3*s^2 - 2*β*e^2*ν^2*s - 6*β*e*ν^4 + 2*β*e*ν^2*s^2 - 6*β*ν^4*s
      - c^2*e^2*γ*w - c^2*e*γ*s*w - c^2*γ*ν^2*w)/(36*ν^6*s*(4*ν^2 + s^2)) := by
    simp only [w0, res]; rw [hb, (hres 0 _ hv0).2]
    simp [hZero, hz', Complex.inv_re, Complex.normSq_apply, hK1δ, hK1E, hK4δ, ← Complex.ofReal_pow,
      -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv]
    field_simp; ring
  have hR2c : m.R2c = !![0, 0, 0; -V^2*w*(α^2*c^2*e*w^2 + 3*α*β*c*e^3*w + 3*α*β*c*e^2*s*w -
      5*α*β*c*e*ν^2*w + α*β*c*ν^2*s*w - α*c^3*γ*w^2 + α₂*c^2*ν^2*s*w + 2*β^2*e^5 + 4*β^2*e^4*s -
      4*β^2*e^3*ν^2 + 2*β^2*e^3*s^2 - 2*β^2*e^2*ν^2*s - 6*β^2*e*ν^4 + 2*β^2*e*ν^2*s^2 - 6*β^2*ν^4*s
      - β*c^2*e^2*γ*w - β*c^2*e*γ*s*w - β*c^2*γ*ν^2*w + 2*β₂*c*e^2*ν^2*s + 2*β₂*c*e*ν^2*s^2 -
      6*β₂*c*ν^4*s)/(36*ν^6*s*(4*ν^2 + s^2)), 0, -V^2*c*w^2*(α*β*c*e*w + 2*β^2*e^3 + 2*β^2*e^2*s -
      6*β^2*e*ν^2 - β*c^2*γ*w + β₂*c*ν^2*s)/(36*ν^6*s*(4*ν^2 + s^2)); -V^2*c*w^2*(α*c*e*γ*w +
      2*β*e^3*γ + 2*β*e^2*γ*s - 6*β*e*γ*ν^2 - c^2*γ^2*w + c*γ₂*ν^2*s)/(36*ν^6*s*(4*ν^2 + s^2)), 0,
      0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R2c, hw00, hw02, hz', hK1δδ, hK1δE, hK4δδ, hK1δ, hK1E, hK4δ, -Complex.ofReal_div,
        -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_inv] <;> field_simp <;>
        ring
  have hS : ((((2 * ν : ℝ) : ℂ) * I) ^ 2 + (ν : ℂ) ^ 2) * (((2 * ν : ℝ) : ℂ) * I + (s : ℂ)) =
      ((-3 * ν ^ 2 : ℝ) : ℂ) * ((s : ℂ) + ((2 * ν : ℝ) : ℂ) * I) := by
    push_cast; linear_combination (8 * (ν : ℂ) ^ 3 * I + 4 * (ν : ℂ) ^ 2 * s) * Complex.I_sq
  have hv1 : (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ m.z) 0 = 0 := by
    simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw10 : m.w1 0 = ((4*V*c*k*w*(2*e*s - 4*ν^2 + s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((2*V*c*k*w*(-4*e*ν^2 + e*s^2 - 8*ν^2*s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I := by
    simp only [w1, res]; rw [hb, (hres _ _ hv1).1, hS]
    apply Complex.ext <;>
      simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz', Complex.inv_re,
        Complex.inv_im, Complex.normSq_apply, hDh, ← hνd, -Complex.ofReal_div,
        -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_inv] <;> field_simp <;> ring
  have hw12 : m.w1 2 = ((8*V*k*s*(e + s)*(e^2 + ν^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) + ((2*V*k*(e
      + s)*(e^2 + ν^2)*(-2*ν + s)*(2*ν + s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I := by
    simp only [w1, res]; rw [hb, (hres _ _ hv1).2, hS]
    apply Complex.ext <;>
      simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz', Complex.inv_re,
        Complex.inv_im, Complex.normSq_apply, hDh, ← hνd, -Complex.ofReal_div,
        -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_inv] <;> field_simp <;> ring
  have hR2f : m.R2f = !![0, 0, 0; ((-4*V*k*(2*α*c*e*s*w - 4*α*c*ν^2*w + α*c*s^2*w + 2*β*e^3*s +
      2*β*e^2*s^2 + 2*β*e*ν^2*s + 2*β*ν^2*s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((-2*V*k*(-4*α*c*e*ν^2*w + α*c*e*s^2*w - 8*α*c*ν^2*s*w - 4*β*e^3*ν^2 + β*e^3*s^2 -
      4*β*e^2*ν^2*s + β*e^2*s^3 - 4*β*e*ν^4 + β*e*ν^2*s^2 - 4*β*ν^4*s + β*ν^2*s^3)/(9*ν^3*(4*ν^2 +
      s^2)^2) : ℝ) : ℂ) * I, 0, ((-4*V*β*c*k*w*(2*e*s - 4*ν^2 + s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) :
      ℂ) + ((-2*V*β*c*k*w*(-4*e*ν^2 + e*s^2 - 8*ν^2*s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I;
      ((-4*V*c*γ*k*w*(2*e*s - 4*ν^2 + s^2)/(9*ν^2*(4*ν^2 + s^2)^2) : ℝ) : ℂ) +
      ((-2*V*c*γ*k*w*(-4*e*ν^2 + e*s^2 - 8*ν^2*s)/(9*ν^3*(4*ν^2 + s^2)^2) : ℝ) : ℂ) * I, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [R2f, hw10, hw12, hK1δ, hK1E, hK4δ, -Complex.ofReal_div, -Complex.ofReal_neg,
        -Complex.ofReal_mul, -Complex.ofReal_add, -Complex.ofReal_sub,
        -Complex.ofReal_inv] <;> field_simp <;> ring
  exact threshold_core hω.ne' hc hν hσ hes hu' hr' hp' hl' hA1 hR2c hR2f

/-- The numerator of the decisive quantity on the threshold (`thresholdMixed_eq`):
`N = 216 ν⁶ σ (σ − 1/τ)(1/τ² + ν²)(ν² − 3σ²)(4ν² + σ²)²(9ν² + σ²) (D̂/(2H))²
  + (V̂/T'_{d0})² ω₀² P` with `P = thresholdPoly ω₀ (−K₂/(2H)) (−1/τ) σ ν (K₁δ/(2H)) (K₁E/(2H))
(K₄δ/T'_{d0}) (K₁δE/(2H)) (K₄δδ/T'_{d0})`. -/
def thresholdNum : ℝ :=
  216 * m.ν ^ 6 * m.sigma * (-1 / m.tau + m.sigma) * ((-1 / m.tau) ^ 2 + m.ν ^ 2) *
      (m.ν ^ 2 - 3 * m.sigma ^ 2) * (4 * m.ν ^ 2 + m.sigma ^ 2) ^ 2 * (9 * m.ν ^ 2 + m.sigma ^ 2) *
      (m.Dh / (2 * m.H)) ^ 2 +
    (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * thresholdPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma
      m.ν (m.K1δ / (2 * m.H)) (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.K1δE / (2 * m.H))
      (m.K4δδ / m.Td0)

/-- The sign of the decisive quantity on the threshold, free of `D̂` and `V̂`
(`thresholdMixed_eq`): `S = 6σ(σ − 1/τ)(ν² − 3σ²)(4ν² + σ²)(9ν² + σ²) M + P` with
`M = pumpPoly ω₀ (−K₂/(2H)) (−1/τ) σ ν (K₁δ/(2H)) (K₁E/(2H)) (K₄δ/T'_{d0})` (`pump_norm_sq`) and
`P = thresholdPoly ω₀ (−K₂/(2H)) (−1/τ) σ ν (K₁δ/(2H)) (K₁E/(2H)) (K₄δ/T'_{d0}) (K₁δE/(2H))
(K₄δδ/T'_{d0})`. -/
def thresholdSign : ℝ :=
  6 * m.sigma * (-1 / m.tau + m.sigma) * (m.ν ^ 2 - 3 * m.sigma ^ 2) *
      (4 * m.ν ^ 2 + m.sigma ^ 2) * (9 * m.ν ^ 2 + m.sigma ^ 2) *
      pumpPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
        (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) +
    thresholdPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
      (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.K1δE / (2 * m.H)) (m.K4δδ / m.Td0)

/-- **The decisive second-order quantity on the threshold is one real rational expression in
the machine parameters.** At the Hopf point, with `c = D̂/(2H)`,
`Φ = c N / (1728 ν⁶ σ (ν² + σ²)³ (4ν² + σ²)² (9ν² + σ²))`, `N = thresholdNum`: the resolvents of
`hopfChar = (s² + ν²)(s + σ)` at `0`, `2jν`, `4jν` and of the field pole at `−σ ∓ jν`, `−σ − 3jν`
are cleared, the modal vectors, `z`, `w₀`, `w₁` are substituted (`hopf_closed`,
`hopfRes_closed`), and the curvature `K₁δδ = ∂²K₁/∂δ²` and the harmonic `R2s` drop out. The
denominator is positive, so for `D̂ > 0` the sign of `Φ` is the sign of the polynomial `N`. On the
threshold `|g/2|² = |λ₁|²` the closed form of `|g|²` (`pump_norm_sq`) eliminates `D̂`:
`N = (V̂/T'_{d0})² ω₀² S` with `S = thresholdSign`
`= 6σ(σ − 1/τ)(ν² − 3σ²)(4ν² + σ²)(9ν² + σ²) M + P`. -/
@[tmio M, powerlib_domain] theorem thresholdMixed_eq (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    m.thresholdMixed = m.Dh / (2 * m.H) * m.thresholdNum /
      (1728 * m.ν ^ 6 * m.sigma * (m.ν ^ 2 + m.sigma ^ 2) ^ 3 * (4 * m.ν ^ 2 + m.sigma ^ 2) ^ 2 *
        (9 * m.ν ^ 2 + m.sigma ^ 2)) ∧
    (‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) →
      m.thresholdNum = (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * m.thresholdSign) := by
  have hν0 : m.ν ≠ 0 := hν.ne'
  have hs0 : m.sigma ≠ 0 := hσ.ne'
  have h1 : m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
  have h2 : 4 * m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
  have h3 : 9 * m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
  refine ⟨?_, fun hthr => ?_⟩
  · rw [m.thresholdMixed_two hH hT ha hd hω hν hD0 hβ hγ hσ, thresholdNum]
    field_simp
    ring
  rw [norm_div, div_pow, m.pump_norm_sq hH hT ha hd hω hν hD0 hβ hγ hσ] at hthr
  have hH0 : m.H ≠ 0 := hH.ne'
  have key : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * pumpPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau)
      m.sigma m.ν (m.K1δ / (2 * m.H)) (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * ((-1 / m.tau) ^ 2 + m.ν ^ 2) *
        (m.Dh / (2 * m.H)) ^ 2 := by
    have h4 : (‖(2 : ℂ)‖ : ℝ) = 2 := by simp
    rw [h4, div_div, div_eq_iff (by positivity)] at hthr
    rw [hthr]
    field_simp
    ring
  rw [thresholdNum, thresholdSign]
  linear_combination -6 * m.sigma * (-1 / m.tau + m.sigma) * (m.ν ^ 2 - 3 * m.sigma ^ 2) *
      (4 * m.ν ^ 2 + m.sigma ^ 2) * (9 * m.ν ^ 2 + m.sigma ^ 2) * key

/-- The quadratic `Q` of the loaded threshold (`thresholdSign_eq`) in the pump slope
`x = ω₀K₁δ/(2H)` and `t = cot δ₀`, with coefficients in `e = −1/τ`, `s = σ`, `ν`. -/
def machineQuad (e s ν x t : ℝ) : ℝ :=
  s * (324 * ν ^ 2 + 41 * s ^ 2) * x ^ 2 -
    6 * (324 * e ^ 2 * ν ^ 2 * s + 41 * e ^ 2 * s ^ 3 + 288 * e * ν ^ 4 + 412 * e * ν ^ 2 * s ^ 2 +
      45 * e * s ^ 4 - 276 * ν ^ 4 * s - 29 * ν ^ 2 * s ^ 3) * x * t +
    (2916 * e ^ 4 * ν ^ 2 * s + 369 * e ^ 4 * s ^ 3 + 5184 * e ^ 3 * ν ^ 4 +
      7416 * e ^ 3 * ν ^ 2 * s ^ 2 + 810 * e ^ 3 * s ^ 4 + 936 * e ^ 2 * ν ^ 4 * s +
      3998 * e ^ 2 * ν ^ 2 * s ^ 3 + 441 * e ^ 2 * s ^ 5 - 8640 * e * ν ^ 6 -
      5592 * e * ν ^ 4 * s ^ 2 - 458 * e * ν ^ 2 * s ^ 4 + 900 * ν ^ 6 * s + 969 * ν ^ 4 * s ^ 3 +
      116 * ν ^ 2 * s ^ 5) * t ^ 2 +
    48 * ν ^ 2 * s * (4 * ν ^ 2 + s ^ 2) * (9 * ν ^ 2 + s ^ 2)

/-- The coefficient of `x²` in `machineQuad`: `s(324ν² + 41s²)`. -/
def quadXX (s ν : ℝ) : ℝ := s * (324 * ν ^ 2 + 41 * s ^ 2)

/-- The coefficient of `x t` in `machineQuad`. -/
def quadXT (e s ν : ℝ) : ℝ :=
  -6 * (324 * e ^ 2 * ν ^ 2 * s + 41 * e ^ 2 * s ^ 3 + 288 * e * ν ^ 4 + 412 * e * ν ^ 2 * s ^ 2 +
    45 * e * s ^ 4 - 276 * ν ^ 4 * s - 29 * ν ^ 2 * s ^ 3)

/-- The coefficient of `t²` in `machineQuad`. -/
def quadTT (e s ν : ℝ) : ℝ :=
  2916 * e ^ 4 * ν ^ 2 * s + 369 * e ^ 4 * s ^ 3 + 5184 * e ^ 3 * ν ^ 4 +
    7416 * e ^ 3 * ν ^ 2 * s ^ 2 + 810 * e ^ 3 * s ^ 4 + 936 * e ^ 2 * ν ^ 4 * s +
    3998 * e ^ 2 * ν ^ 2 * s ^ 3 + 441 * e ^ 2 * s ^ 5 - 8640 * e * ν ^ 6 -
    5592 * e * ν ^ 4 * s ^ 2 - 458 * e * ν ^ 2 * s ^ 4 + 900 * ν ^ 6 * s + 969 * ν ^ 4 * s ^ 3 +
    116 * ν ^ 2 * s ^ 5

/-- The constant term of `machineQuad`: `48ν²s(4ν² + s²)(9ν² + s²)`. -/
def quadOne (s ν : ℝ) : ℝ := 48 * ν ^ 2 * s * (4 * ν ^ 2 + s ^ 2) * (9 * ν ^ 2 + s ^ 2)

/-- **The sign of the threshold quadratic `Q` in the plane `(x, t)`.** With
`Q = a x² + b x t + c t² + q` (`quadXX`, `quadXT`, `quadTT`, `quadOne`), for `s > 0`, `ν ≠ 0`:
`a > 0`, `q > 0` and `4a Q = (2a x + b t)² − ((b² − 4ac) t² − 4aq)`. Hence `Q < 0` exactly where
`(2a x + b t)² < (b² − 4ac) t² − 4aq` (for `b² > 4ac` the region between the two branches of the
hyperbola `Q = 0`, empty for `b² ≤ 4ac`), `Q = 0` exactly where equality holds, `Q > 0` elsewhere;
in particular `Q > 0` for every `x` when `(b² − 4ac) t² < 4aq` (e.g. `t = 0`). -/
@[tmio T, powerlib_foundation] theorem machineQuad_sign {e s ν : ℝ} (hs : 0 < s) (hν : ν ≠ 0)
    (x t : ℝ) :
    0 < quadXX s ν ∧ 0 < quadOne s ν ∧
    machineQuad e s ν x t = quadXX s ν * x ^ 2 + quadXT e s ν * x * t + quadTT e s ν * t ^ 2 +
      quadOne s ν ∧
    4 * quadXX s ν * machineQuad e s ν x t = (2 * quadXX s ν * x + quadXT e s ν * t) ^ 2 -
      ((quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 - 4 * quadXX s ν * quadOne s ν) ∧
    (machineQuad e s ν x t < 0 ↔ (2 * quadXX s ν * x + quadXT e s ν * t) ^ 2 <
      (quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 - 4 * quadXX s ν * quadOne s ν) ∧
    (machineQuad e s ν x t = 0 ↔ (2 * quadXX s ν * x + quadXT e s ν * t) ^ 2 =
      (quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 - 4 * quadXX s ν * quadOne s ν) ∧
    ((quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 < 4 * quadXX s ν * quadOne s ν →
      0 < machineQuad e s ν x t) := by
  have ha : 0 < quadXX s ν := by unfold quadXX; positivity
  have hq : 0 < quadOne s ν := by
    have : 0 < ν ^ 2 := by positivity
    unfold quadOne; positivity
  have hexp : machineQuad e s ν x t = quadXX s ν * x ^ 2 + quadXT e s ν * x * t +
      quadTT e s ν * t ^ 2 + quadOne s ν := by
    simp only [machineQuad, quadXX, quadXT, quadTT, quadOne]; ring
  have hid : 4 * quadXX s ν * machineQuad e s ν x t = (2 * quadXX s ν * x + quadXT e s ν * t) ^ 2 -
      ((quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 -
        4 * quadXX s ν * quadOne s ν) := by
    rw [hexp]; ring
  have h4 : 0 < 4 * quadXX s ν := by positivity
  refine ⟨ha, hq, hexp, hid, ?_, ?_, fun h => ?_⟩
  · constructor
    · intro h
      have h' := mul_neg_of_pos_of_neg h4 h
      rw [hid] at h'
      linarith
    · intro h
      have h' : 4 * quadXX s ν * machineQuad e s ν x t < 0 := by rw [hid]; linarith
      exact neg_of_mul_neg_right h' h4.le
  · constructor
    · intro h
      have h' := hid
      rw [h, mul_zero] at h'
      linarith
    · intro h
      have h' : 4 * quadXX s ν * machineQuad e s ν x t = 0 := by rw [hid]; linarith
      exact (mul_eq_zero.1 h').resolve_left h4.ne'
  · have : 0 < 4 * quadXX s ν * machineQuad e s ν x t := by
      rw [hid]; nlinarith [sq_nonneg (2 * quadXX s ν * x + quadXT e s ν * t)]
    exact pos_of_mul_pos_right this h4.le

set_option maxRecDepth 20000 in
/-- The threshold sign polynomial `S` factors once the machine identities of the slopes hold:
`β = −ct`, `γ = −dt`, `β₂ = c`, `γ₂ = d` and `w c d = −(e + s)(e² + ν²)`. -/
@[tmio T, powerlib_foundation] private theorem sign_core {w c e s ν α β γ β₂ γ₂ t d : ℝ}
    (hD : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (hβ : β = -c * t) (hγ : γ = -d * t)
    (hβ₂ : β₂ = c) (hγ₂ : γ₂ = d) :
    6 * s * (e + s) * (ν ^ 2 - 3 * s ^ 2) * (4 * ν ^ 2 + s ^ 2) * (9 * ν ^ 2 + s ^ 2) *
        pumpPoly w c e s ν α β γ + thresholdPoly w c e s ν α β γ β₂ γ₂ =
      c ^ 2 * (e + s) * (e ^ 2 + ν ^ 2) * (ν ^ 2 + s ^ 2) ^ 2 * machineQuad e s ν (w * α) t := by
  rw [hβ, hγ, hβ₂, hγ₂]
  rw [pumpPoly, thresholdPoly, machineQuad]
  linear_combination (-c^2*(ν^2 + s^2)^2*(-648*α*e^2*ν^2*s*t*w - 82*α*e^2*s^3*t*w -
      864*α*e*ν^4*t*w - 912*α*e*ν^2*s^2*t*w - 94*α*e*s^4*t*w - 144*α*ν^4*s*t*w - 36*α*ν^2*s^3*t*w -
      324*c*d*e*ν^2*s*t^2*w - 41*c*d*e*s^3*t^2*w - 864*c*d*ν^4*t^2*w - 588*c*d*ν^2*s^2*t^2*w -
      53*c*d*s^4*t^2*w + 1620*e^4*ν^2*s*t^2 + 205*e^4*s^3*t^2 + 3456*e^3*ν^4*t^2 +
      4296*e^3*ν^2*s^2*t^2 + 458*e^3*s^4*t^2 + 2628*e^2*ν^4*s*t^2 + 2589*e^2*ν^2*s^3*t^2 +
      253*e^2*s^5*t^2 - 3456*e*ν^6*t^2 - 912*e*ν^4*s^2*t^2 - 12*e*ν^2*s^4*t^2 + 144*ν^6*s*t^2 +
      864*ν^6*s + 864*ν^4*s^3*t^2 + 312*ν^4*s^3 + 87*ν^2*s^5*t^2 + 24*ν^2*s^5)) * hD

/-- The pump quadratic form `M` is a sum of two squares once the machine identities of the slopes
hold: `M = c²(e² + ν²)((wα − 3t(e² + es − ν²))² + 4ν²(e + s)²t²)`. -/
@[tmio T, powerlib_foundation] private theorem pump_core {w c e s ν α β γ t d : ℝ}
    (hD : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (hβ : β = -c * t) (hγ : γ = -d * t) :
    pumpPoly w c e s ν α β γ = c ^ 2 * (e ^ 2 + ν ^ 2) *
      ((w * α - 3 * t * (e ^ 2 + e * s - ν ^ 2)) ^ 2 + 4 * ν ^ 2 * (e + s) ^ 2 * t ^ 2) := by
  rw [hβ, hγ, pumpPoly]
  linear_combination (-c ^ 2 * t * (-2 * α * e * w - c * d * t * w + 5 * e ^ 3 * t +
    5 * e ^ 2 * s * t - 3 * e * ν ^ 2 * t + 3 * ν ^ 2 * s * t)) * hD

/-- The quadratic of the loaded threshold, `Q = machineQuad (−1/τ) σ ν (ω₀K₁δ/(2H)) (cot δ₀)`, in
the machine data: `K₁δ = ∂K₁/∂δ`, `cot δ₀ = cos δ₀/sin δ₀`, `τ = K₃T'_{d0}`, `σ`, `ν`
(`thresholdSign_eq`). -/
def thresholdQuad : ℝ :=
  machineQuad (-1 / m.tau) m.sigma m.ν (m.ω₀ * (m.K1δ / (2 * m.H)))
    (Real.cos m.δ0 / Real.sin m.δ0)

/-- **The threshold sign in the machine data.** At the Hopf point `K₂ ≠ 0` and
`S = (K₂/(2H))² (D₀/(2H)) (1/τ² + ν²)(ν² + σ²)² Q`, `Q = thresholdQuad`: the slopes and
curvatures of the one-axis machine satisfy `K₁δE = −K₂`, `K₄δδ = −K₄`, `K₁E = K₂ cot δ₀`,
`K₄δ = K₄ cot δ₀`, and with the Hopf condition `ω₀K₂K₄/(2HT'_{d0}) = (σ − 1/τ)(1/τ² + ν²)` the
`D̂`- and `V̂`-free sign polynomial `S` of `thresholdMixed_eq` collapses to the quadratic `Q` in
`(ω₀K₁δ/(2H), cot δ₀)` (`sign_core`). So on the threshold the verdict is the sign of `D₀ Q`.
The pump form `M` of `pump_norm_sq` becomes a sum of two squares (`pump_core`),
`M = (K₂/(2H))² (1/τ² + ν²) ((ω₀K₁δ/(2H) − 3 cot δ₀ (1/τ² − σ/τ − ν²))² + 4ν²(D₀/(2H))² cot²δ₀)`,
so the threshold `|g/2|² = |λ₁|²` reads `(V̂/T'_{d0})² ω₀² (K₂/(2H))² ((ω₀K₁δ/(2H) −
3 cot δ₀ (1/τ² − σ/τ − ν²))² + 4ν²(D₀/(2H))² cot²δ₀) = 36 ν⁶ (4ν² + σ²)(D̂/(2H))²`. -/
@[tmio M, powerlib_domain] theorem thresholdSign_eq (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    m.K2 ≠ 0 ∧ m.thresholdSign = (m.K2 / (2 * m.H)) ^ 2 * (m.D0 / (2 * m.H)) *
      (1 / m.tau ^ 2 + m.ν ^ 2) * (m.ν ^ 2 + m.sigma ^ 2) ^ 2 * m.thresholdQuad ∧
    pumpPoly m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
        (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) =
      (m.K2 / (2 * m.H)) ^ 2 * (1 / m.tau ^ 2 + m.ν ^ 2) *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  obtain ⟨h1, h2⟩ := m.hopf_entries hH.ne' hT.ne' hK hβ hγ
  have hes : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [sigma]; ring
  have hD : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / m.tau + m.sigma) * ((-1 / m.tau) ^ 2 + m.ν ^ 2) := by
    simp only [tau, sigma] at h1 h2 ⊢
    linear_combination (-1 / (m.K3 * m.Td0)) * h1 - h2
  have hK2 : m.K2 ≠ 0 := by
    intro h0
    rw [h0, hes] at hD
    have : 0 < (-1 / m.tau) ^ 2 + m.ν ^ 2 := by positivity
    have hD2 : m.D0 / (2 * m.H) ≠ 0 := div_ne_zero hD0 (by positivity)
    have := mul_ne_zero (neg_ne_zero.2 hD2) this.ne'
    apply this; rw [← hD]; ring
  have hs : Real.sin m.δ0 ≠ 0 := by
    intro h0; apply hK2; simp [K2, base, OneAxis.Machine.K₂, h0]
  have hV : m.V ≠ 0 := by
    intro h0; apply hK2; simp [K2, base, OneAxis.Machine.K₂, h0]
  have hβi : m.K1E / (2 * m.H) = -(-m.K2 / (2 * m.H)) * (Real.cos m.δ0 / Real.sin m.δ0) := by
    simp only [K1E, K2, base, OneAxis.Machine.K₂]
    field_simp
  have hγi : m.K4δ / m.Td0 = -(-m.K4 / m.Td0) * (Real.cos m.δ0 / Real.sin m.δ0) := by
    simp only [K4δ, K4, base, OneAxis.Machine.K₄]
    field_simp
  have hβ₂i : m.K1δE / (2 * m.H) = -m.K2 / (2 * m.H) := by
    simp only [K1δE, K2, base, OneAxis.Machine.K₂]
  have hγ₂i : m.K4δδ / m.Td0 = -m.K4 / m.Td0 := by
    simp only [K4δδ, K4, base, OneAxis.Machine.K₄]
  have hcore := sign_core (w := m.ω₀) (c := -m.K2 / (2 * m.H)) (e := -1 / m.tau) (s := m.sigma)
    (ν := m.ν) (α := m.K1δ / (2 * m.H)) (β := m.K1E / (2 * m.H)) (γ := m.K4δ / m.Td0)
    (β₂ := m.K1δE / (2 * m.H)) (γ₂ := m.K4δδ / m.Td0) (t := Real.cos m.δ0 / Real.sin m.δ0)
    (d := -m.K4 / m.Td0) hD hβi hγi hβ₂i hγ₂i
  have hpump := pump_core (w := m.ω₀) (c := -m.K2 / (2 * m.H)) (e := -1 / m.tau)
    (s := m.sigma) (ν := m.ν) (α := m.K1δ / (2 * m.H)) (β := m.K1E / (2 * m.H))
    (γ := m.K4δ / m.Td0) (t := Real.cos m.δ0 / Real.sin m.δ0) (d := -m.K4 / m.Td0) hD hβi hγi
  refine ⟨hK2, ?_, ?_⟩
  · rw [thresholdSign, thresholdQuad, hcore, hes]
    have : (1 / m.tau ^ 2 + m.ν ^ 2) = ((-1 / m.tau) ^ 2 + m.ν ^ 2) := by ring
    rw [this]; ring
  · rw [hpump, hes]
    ring

/-- The threshold in closed form: `|g/2|² − |λ₁|²` is the positive factor
`(1/τ² + ν²)/(144 ν⁶ (ν² + σ²)(4ν² + σ²))` times
`(V̂/T'_{d0})² ω₀² (K₂/(2H))² ((ω₀K₁δ/(2H) − 3 cot δ₀ (1/τ² − σ/τ − ν²))² +
4ν²(D₀/(2H))² cot²δ₀) − 36 ν⁶ (4ν² + σ²)(D̂/(2H))²` (`pump_norm_sq`, `thresholdSign_eq`,
`shift_norm_sq`). -/
@[tmio M, powerlib_domain] private theorem threshold_gap (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    ‖m.pump / 2‖ ^ 2 -
        (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) =
      (1 / m.tau ^ 2 + m.ν ^ 2) /
          (144 * m.ν ^ 6 * (m.ν ^ 2 + m.sigma ^ 2) * (4 * m.ν ^ 2 + m.sigma ^ 2)) *
        ((m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
            ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
              (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
              4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) -
          36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) := by
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  obtain ⟨-, -, hM⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by simp
  rw [norm_div, div_pow, m.pump_norm_sq hH hT ha hd hω hν hD0 hβ hγ hσ, hM, h2]
  have hν0 : m.ν ≠ 0 := hν.ne'
  have hH0 : m.H ≠ 0 := hH.ne'
  have h1 : m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
  have h3 : m.sigma ^ 2 + m.ν ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Below the threshold the nonlinear forced orbit is locally exponentially stable.** At the
Hopf point, for `D̂ > 0` below the threshold in closed form,
`(V̂/T'_{d0})² ω₀² (K₂/(2H))² W < 36 ν⁶ (4ν² + σ²)(D̂/(2H))²` with
`W = (ω₀K₁δ/(2H) − 3 cot δ₀ (1/τ² − σ/τ − ν²))² + 4ν²(D₀/(2H))² cot²δ₀` (equivalent to
`|g/2|² < |λ₁|² = (D̂/(4H))²(1/τ² + ν²)/(σ² + ν²)` by `pump_norm_sq`, `thresholdSign_eq` and
`shift_norm_sq`), for all small `ε > 0` the driven loaded machine has a periodic solution `y`
(deviation from the operating point, period `π/ν`, `‖y‖ ≤ cε`), and every solution starting
close to it converges to it exponentially (`ForcedOrbit.smooth_orbit_exp_three_stable`). -/
@[tmio M, powerlib_domain] theorem orbit_exp_stable (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) <
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) :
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
  · have hlt : ‖m.pump / 2‖ ^ 2 <
        (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
      rw [← sub_neg, m.threshold_gap hH hT ha hd hω hν hD0 hβ hγ hσ]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hthr)
    rw [hnorm, m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne']
    exact hlt

/-- **Above the threshold, or with negative residual damping, the nonlinear forced orbit is
unstable.** At the Hopf point, above the threshold in closed form,
`36 ν⁶ (4ν² + σ²)(D̂/(2H))² < (V̂/T'_{d0})² ω₀² (K₂/(2H))² W` with `W` as in `orbit_exp_stable`
(equivalently `|λ₁|² < |g/2|²`, parametric resonance), or `D̂ < 0`, for all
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
    (h : 36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 <
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) ∨ m.Dh < 0) :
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
      have hlt : (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) <
          ‖m.pump / 2‖ ^ 2 := by
        rw [← sub_pos, m.threshold_gap hH hT ha hd hω hν hD0 hβ hγ hσ]
        exact mul_pos (by positivity) (sub_pos.2 hthr)
      rw [hnorm, m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne']
      exact hlt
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

/-- **On the threshold the nonlinear forced orbit is decided at second order, with the
second-order data in closed form.** At the Hopf point, for `D̂ > 0` on the threshold in closed
form, `(V̂/T'_{d0})² ω₀² (K₂/(2H))² W = 36 ν⁶ (4ν² + σ²)(D̂/(2H))²` with `W` as in
`orbit_exp_stable` (equivalently `|g/2|² = |λ₁|²`): the
second-order response is `y₂ = w₀ + Re{w₁ e^{2jνt}} + Re{w₂ e^{4jνt}}` (`second_order_response`;
it is the only `π/ν`-periodic solution of `ẏ₂ = ∂ₓF(q₀) y₂ + h₂`), the second-order part of the
variational matrix is `A₂ = R2` (`R2_eq`), and the decisive quantity
`Δ = orbitMixed P Q (−σ) 2ν A₀' A₁ A₂` of the machine's modal coordinates
`P = [Re r, −Im r, r₃]`, `Q = [2 Re u; 2 Im u; u₃]` is `(π/ν) Φ` with the closed form
`Φ = thresholdMixed` (`orbitMixed_eq`), and `Φ` has the sign of `N = thresholdNum`
(`thresholdMixed_eq`); on the threshold `N = (V̂/T'_{d0})² ω₀² S` with `V̂ ≠ 0`, so `Φ` has the
sign of `S = thresholdSign = 6σ(σ − 1/τ)(ν² − 3σ²)(4ν² + σ²)(9ν² + σ²) M + P`, free of `D̂` and
`V̂` (`pump_norm_sq`); in the machine data `S = (K₂/(2H))² (D₀/(2H)) (1/τ² + ν²)(ν² + σ²)² Q`
with the quadratic `Q = thresholdQuad` in `(ω₀K₁δ/(2H), cot δ₀)` (`thresholdSign_eq`):
`D₀ Q > 0` gives for all small `ε > 0` a locally exponentially stable forced orbit, `D₀ Q < 0`
an unstable one (`ForcedOrbitSecond.smooth_orbit_boundary`); for the generic `D₀ < 0` the
orbit on the threshold is stable exactly when `Q < 0`. -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) :
    (∀ t, m.y2 (t + 2 * Real.pi / (2 * m.ν)) = m.y2 t) ∧
    (∀ t, HasDerivAt m.y2 (matX m.field m.point *ᵥ m.y2 t +
        smH2 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z t) t) ∧
    (∀ y₂ : ℝ → Fin 3 → ℝ, (∀ t, y₂ (t + 2 * Real.pi / (2 * m.ν)) = y₂ t) →
      (∀ t, HasDerivAt y₂ (matX m.field m.point *ᵥ y₂ t +
        smH2 m.field m.point m.Vh (2 * m.ν) m.shiftMatrix m.z t) t) → y₂ = m.y2) ∧
    ∃ c, 0 ≤ c ∧
      (0 < m.D0 * m.thresholdQuad →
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
      (m.D0 * m.thresholdQuad < 0 →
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
  have hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
    rw [← sub_eq_zero, m.threshold_gap hH hT ha hd hω hν hD0 hβ hγ hσ, hthr', sub_self,
      mul_zero]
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
  obtain ⟨hN, hNS⟩ := m.thresholdMixed_eq hH hT ha hd hω hν hD0 hβ hγ hσ
  have hden : 0 < 1728 * m.ν ^ 6 * m.sigma * (m.ν ^ 2 + m.sigma ^ 2) ^ 3 *
      (4 * m.ν ^ 2 + m.sigma ^ 2) ^ 2 * (9 * m.ν ^ 2 + m.sigma ^ 2) := by positivity
  have hk : 0 < m.Dh / (2 * m.H) := by positivity
  have hV : 0 < (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 := by
    rcases (by positivity : (0 : ℝ) ≤ (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hp := m.pump_norm_sq hH hT ha hd hω hν hD0 hβ hγ hσ
      rw [← h0, zero_mul, zero_div] at hp
      have hl : 0 < m.Dh / (4 * m.H) := by positivity
      have hpos : 0 < (m.Dh / (4 * m.H)) ^ 2 *
          ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by positivity
      rw [← hthr, norm_div, div_pow, hp, zero_div] at hpos
      exact lt_irrefl _ hpos
  obtain ⟨hK2, hS, -⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have hk2 : 0 < (m.K2 / (2 * m.H)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (div_ne_zero hK2 (by positivity))))
  have hc2 : 0 < 1 / m.tau ^ 2 + m.ν ^ 2 := by positivity
  have hc3 : 0 < (m.ν ^ 2 + m.sigma ^ 2) ^ 2 := by positivity
  have hF : 0 < (m.K2 / (2 * m.H)) ^ 2 * (1 / m.tau ^ 2 + m.ν ^ 2) *
      (m.ν ^ 2 + m.sigma ^ 2) ^ 2 / (2 * m.H) :=
    div_pos (mul_pos (mul_pos hk2 hc2) hc3) (by positivity)
  have hSF : m.thresholdSign = (m.K2 / (2 * m.H)) ^ 2 * (1 / m.tau ^ 2 + m.ν ^ 2) *
      (m.ν ^ 2 + m.sigma ^ 2) ^ 2 / (2 * m.H) * (m.D0 * m.thresholdQuad) := by
    rw [hS]; ring
  rw [hNS hthr, hSF] at hN
  refine ⟨c, hc, fun hp => h1 (mul_pos hT2 ?_), fun hn => h2 (mul_neg_of_pos_of_neg hT2 ?_)⟩
  · rw [hN]; exact div_pos (mul_pos hk (mul_pos hV (mul_pos hF hp))) hden
  · rw [hN]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk
      (mul_neg_of_pos_of_neg hV (mul_neg_of_pos_of_neg hF hn))) hden

/-- **On `Q = 0` the threshold orbit is decided at third order.** At the Hopf point, for `D̂ > 0`
on the threshold of `orbit_at_threshold`, with `Q = thresholdQuad = 0` (where
`orbit_at_threshold` is silent): the second-order quantity vanishes,
`Δ = orbitMixed P Q (−σ) 2ν A₀' A₁ R2 = 0` (`Δ = (π/ν) Φ`, `Φ ∝ D₀ Q`, `orbitMixed_eq`,
`thresholdMixed_eq`, `thresholdSign_eq`); the third-order response `y₃`, the `π/ν`-periodic
solution of `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` with `h₃ = ForcedOrbitThird.smH3` along `y₂ = m.y2`, exists
and is unique (`ForcedOrbitThird.third_response`); and the sign of
`Δ₃ = RemainderThird.physThird P Q (−σ) 2ν A₀' A₁ R2 A₃`,
`A₃ = D_x(∂ₓF)(q₀)[y₃] + ForcedOrbitThird.smB3`, decides: `Δ₃ > 0` gives for all small `ε > 0`
a locally exponentially stable forced orbit, `Δ₃ < 0` an unstable one
(`ForcedOrbitThird.smooth_orbit_boundary_third`; the field is `C⁵`, `contDiff_field`). `Δ₃` is
not reduced to closed form in the machine data here. -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold_third (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    orbitMixed (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft) !![-m.sigma]
        (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2 = 0 ∧
    (∃ y₃ : ℝ → Fin 3 → ℝ, (∀ t, y₃ (t + 2 * Real.pi / (2 * m.ν)) = y₃ t) ∧
      ∀ t, HasDerivAt y₃ (matX m.field m.point *ᵥ y₃ t + ForcedOrbitThird.smH3 m.field m.point
        m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t) ∧
    ∀ y₃ : ℝ → Fin 3 → ℝ, (∀ t, y₃ (t + 2 * Real.pi / (2 * m.ν)) = y₃ t) →
      (∀ t, HasDerivAt y₃ (matX m.field m.point *ᵥ y₃ t + ForcedOrbitThird.smH3 m.field m.point
        m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t) →
      (∀ y₃' : ℝ → Fin 3 → ℝ, (∀ t, y₃' (t + 2 * Real.pi / (2 * m.ν)) = y₃' t) →
        (∀ t, HasDerivAt y₃' (matX m.field m.point *ᵥ y₃' t + ForcedOrbitThird.smH3 m.field
          m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t) → y₃' = y₃) ∧
      ∃ c, 0 ≤ c ∧
        (0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight)
            (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
            (smA1 m.field m.point m.Vh m.z) m.R2
            (fun t => smDx m.field m.point (y₃ t) +
              ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) →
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
        (RemainderThird.physThird (modalP m.rightVec m.fieldRight)
            (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
            (smA1 m.field m.point m.Vh m.z) m.R2
            (fun t => smDx m.field m.point (y₃ t) +
              ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) < 0 →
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
  have hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
    rw [← sub_eq_zero, m.threshold_gap hH hT ha hd hω hν hD0 hβ hγ hσ, hthr', sub_self,
      mul_zero]
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
  obtain ⟨Minv, hML, hMR⟩ := ForcedOrbit.exists_minv_of_modal hω2 hQP hPQ _ hA0 hsr
  obtain ⟨hyp, hyd⟩ := m.second_order_response hH hT ha hq hd hν hβ hγ hσ
  have hyc : Continuous m.y2 := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  obtain ⟨g1, g2, g3⟩ := ForcedOrbitThird.third_response (F := m.field) (q0 := m.point)
    (Vh := m.Vh) hω2 hML hMR m.shiftMatrix m.z hyc hyp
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
  have hR2 : (fun t => smDx m.field m.point (m.y2 t) +
      smB2 m.field m.point m.Vh (2 * m.ν) m.z t) = m.R2 :=
    funext (m.R2_eq ha.ne' hq.ne' hH.ne' hT.ne')
  have hE : orbitMixed (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
      !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2 =
      2 * Real.pi / (2 * m.ν) * m.thresholdMixed := by
    rw [hA1]; exact m.orbitMixed_eq hH hT ha hq hd hω hν hD0 hβ hγ hσ hthr
  obtain ⟨hN, hNS⟩ := m.thresholdMixed_eq hH hT ha hd hω hν hD0 hβ hγ hσ
  obtain ⟨-, hS, -⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have hΔ : orbitMixed (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
      !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2 = 0 := by
    rw [hE, hN, hNS hthr, hS, hQ]
    simp
  refine ⟨hΔ, ⟨_, g1, g2⟩, fun y₃ h3p h3d =>
    ⟨fun y' hp hd' => (g3 y' hp hd').trans (g3 y₃ h3p h3d).symm, ?_⟩⟩
  have h := ForcedOrbitThird.smooth_orbit_boundary_third
    ((m.contDiff_field ha.ne' hq.ne' (n := 5)).contDiffAt) m.field_point hω2 hQP hPQ _ hA0 hsr
    hz m.shiftMatrix hyp hyd h3p h3d hs hbd (by rw [hR2]; exact hΔ)
  rw [hR2] at h
  exact h

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
