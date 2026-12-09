import theorem.ParametricResonance.BlockCoreClosedForm
import theorem.ParametricResonance.PhysicalBoundary
import theorem.SpecialFunctions.ComplexRectangular

/-! # The flux-decay machine under a pumped synchronizing coefficient: the field mode at 2:1

The linearized one-axis (flux-decay) machine of Heffron–Phillips with constant field voltage,
`Δδ̇ = ω₀Δω`, `2HΔω̇ = −K₁Δδ − K₂ΔE'_q − DΔω`, `T'_{d0}K₃ΔĖ'_q = −ΔE'_q − K₃K₄Δδ`
(`Params.stateMatrix`, `Params.stateMatrix_mulVec_iff`), with the synchronizing coefficient pumped,
`K₁(t) = K₁ + κ cos 2νt` (`Params.pumped`). Near the 2:1 resonance the averaging theory applies
in a distinguished limit (`Limit`): damping `D = εD̂`, detuning `K₁ = (2H/ω₀)ν²(1 − 2εd̂)` and
pump amplitude `κ = (2H/ω₀)ν²εη̂` of order `ε`, and the flux-decay torque `K₂K₃K₄` small. Two
limits are treated; in both the state matrix is exactly `A₀c + ε(A₀' + Re{A₁ e^{j2νt}})` and the
modal coordinates are explicit (`BlockAveraging.modal_three`), so the field mode is a three-state
block core with one real stable mode `λ₃ = −1/τ`, `τ = K₃T'_{d0}`, decided on the first-order
boundary by `BlockCoreClosedForm.mixedDet_effSecond` through `PhysicalBoundary.physical_boundary`.

* Weak field coupling (`Weak`: `K₂ = εK̂₂`, `K₄ = εK̂₄`, flux-decay torque of order `ε²`). The
  first-order shift `λ₁ = −D̂/(4H) − jd̂ν` and pump `g = jη̂ν/2` do not see the field
  (`Weak.firstOrder_stable`, `Weak.firstOrder_unstable`: `H²η̂²ν² ≶ D̂² + 16H²d̂²ν²`). On the
  boundary `D̂² + 16H²d̂²ν² = H²η̂²ν²`, `D̂ > 0`, the verdict is the sign of
  `fieldMixed = −d̂η̂²ν²/32 + ω₀K₃K̂₂K̂₄(D̂τ + 4Hd̂)/(8H²(1 + ν²τ²))` (`Weak.secondOrder_boundary`,
  `Weak.blockMixed_eq`): the swing pair alone plus the field mode through its resolvent
  `(λ₃ − jν)⁻¹ = −τ/(1 + jντ)`, i.e. the flux-decay transfer function `K₃/(1 + jνK₃T'_{d0})` at
  the oscillation frequency, `(uβ)(λ₃ − jν)⁻¹(γr) = ω₀K₃K̂₂K̂₄(ντ + j)/(4Hν(1 + ν²τ²))`: the
  damping and synchronizing torque coefficients of the flux decay, weighted by the slow-flow
  damping `D̂/(4H)` and detuning `d̂ν`. `fieldMixed` is homogeneous of degree three in the
  first-order data, so in the machine's own coefficients (`δ = εd̂`, `η = εη̂`, `D`, `K₂K₄`) the
  sign is that of `−δη²ν²/32 + ω₀K₃K₂K₄(Dτ + 4Hδ)/(8H²(1 + ν²τ²))`.
* Driven field (`Driven`: `K₄` fixed, `K₂ = εK̂₂`; the rotor angle drives the flux at order one,
  the flux acts on the torque at order `ε`). The first-order shift already contains the
  flux-decay torque, `λ₁ = −s' − jd'`, `s' = D̂/(4H) + ω₀K₃K₄K̂₂τ/(4Hm)`,
  `d' = d̂ν + ω₀K₃K₄K̂₂/(4Hνm)`, `m = 1 + ν²τ²` (`Driven.shift_eq`, `Driven.firstOrder_stable`,
  `Driven.firstOrder_unstable`: `(η̂ν)²/16 ≶ s'² + d'²`). On the boundary `s'² + d'² = (η̂ν)²/16`,
  `s' > 0`, the field's second-order terms — the constant couplings `β`, `γ` and the modulated
  coupling `A₂₁` that the pump induces in the field through the modal coordinates, all through
  `(λ₃ − jν)⁻¹` — are proportional to `s'² + d'² − |g/2|²` and cancel exactly, because `A₀'` and
  `A₁` act through the same (torque) equation (`BlockCoreClosedForm.sameRow_blockMixed`); the
  verdict is the sign of `−d'` (`Driven.secondOrder_boundary`).

Model boundary.
* One synchronous machine, the linearized one-axis model at an operating point in the state
  `(Δδ, Δω, ΔE'_q)` (rotor angle, per-unit speed, transient q-axis voltage), continuous time,
  constant field voltage: no AVR, exciter or PSS (`K₅`, `K₆` absent), no damper windings, no
  network or multi-machine dynamics, no saturation; `K₁ … K₄`, `H`, `D`, `T'_{d0}`, `ω₀` constant
  except the prescribed external modulation of `K₁` (a periodic variation of the operating point,
  as in `theorem/PowerSystem/Synchronous/ParametricSwing.lean`).
* The families `Weak`, `Driven` at the pump frequency `2ν`: `H > 0`, `ν > 0`, `ω₀ ≠ 0`,
  `K₃T'_{d0} > 0`; Floquet statements for the periodic state matrix `(machine ε t).stateMatrix`,
  period `2π/(2ν)`, for all sufficiently small `ε > 0`; linearization about the equilibrium of
  the unpumped machine (the variational equation is exact for the linear model).
* Not covered here: the converse limit `K₂` fixed, `K₄ = εK̂₄` (the pump then reaches the pair as
  a modulated coupling `A₁₂` through the angle component of the field mode's right eigenvector;
  the field's left eigenvector is `e₃ᵀ` there) — it is
  `theorem/PowerSystem/Synchronous/FluxDecayConverse.lean`, with the same boundary verdict
  (the sign of `−d'`); `fieldMixed = 0` and `d' = 0` are decided at third order in
  `theorem/PowerSystem/Synchronous/FluxDecayThirdOrder.lean` (`weak_thirdOrder_boundary`: always
  Schur stable; `driven_thirdOrder_boundary`: the sign of `7s'(1 + 9ν²τ²) − 48κν²τ³`).
* The machine is the data model of the flux-decay family `Synchronous.FluxDecay.family`
  (`theorem/PowerSystem/Synchronous/FluxDecay.lean`: a `Params` with `H, ω₀, K₃, T'_{d0} > 0`),
  whose members include the frozen machines `machine ε t` and the unpumped machines `params ε`
  of `Weak` and `Driven` (`FluxDecay.weakModel`, `FluxDecay.drivenModel`,
  `FluxDecay.weakUnpumped`, `FluxDecay.drivenUnpumped`); the statements here are Floquet
  statements about the periodic state matrix; they are read as sentences of the pumped family
  `Synchronous.FluxDecayPumped.family` in `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean`
  (`weak_mem_den_iff`, `driven_mem_den_iff`), which also states their connection with
  `Synchronous.FluxDecay.family`; this module states no connection itself, so no scaffold is
  involved.

Source: W. G. Heffron, R. A. Phillips, "Effect of a modern amplidyne voltage regulator on
underexcited operation of large turbine generators", AIEE Trans. PAS-71 (1952); F. P. deMello,
C. Concordia, "Concepts of synchronous machine stability as affected by excitation control", IEEE
Trans. PAS-88 (1969) (the coefficients `K₁ … K₄`, the flux-decay block `K₃/(1 + sK₃T'_{d0})`);
P. Kundur, *Power System Stability and Control* (1994) §12.3; the 2:1 theory of
`theorem/ParametricResonance/BlockCoreClosedForm.lean`, `PhysicalBoundary.physical_boundary`,
`BlockAveraging.three_stable`, `BlockAveraging.three_unstable`, `BlockAveraging.modal_three`.

Results.
* `Params`, `Params.stateMatrix`, `Params.stateMatrix_mulVec_iff`, `Params.pumped` — the model.
* `Limit`, `Limit.K1`, `Limit.amp`, `Limit.tau`, `Limit.mden`, `Limit.mden_pos`,
  `Limit.fieldPole`, `Limit.fieldPole_neg`, `Limit.pumpMatrix`, `Limit.rightVec`,
  `Limit.leftVec`, `Limit.fieldVec`, `Limit.rightVec_parts`, `Limit.leftVec_parts`,
  `Limit.pump_eq` — the data shared by the three distinguished limits (`Weak`, `Driven`,
  `FluxDecayConverse.Converse` extend `Limit`), the pump `A₁` and its coefficient `g = jη̂ν/2`;
  `Limit.firstOrder_stable_of_eigen`, `Limit.firstOrder_unstable_of_eigen` — the first-order
  threshold `(η̂ν)²/16 ≶ s² + d²` of a member from its eigen-data and shift `λ₁ = −s − jd`.
* `Weak`, `Weak.params`, `Weak.machine`, `Weak.critMatrix`, `Weak.shiftMatrix`,
  `Weak.machine_stateMatrix` — the weak-coupling family and its form
  `A₀c + ε(A₀' + Re{A₁ e^{j2νt}})`.
* `Weak.eigen`, `Weak.modal`, `Weak.shift_eq` — modal coordinates, `λ₁ = −D̂/(4H) − jd̂ν`.
* `Weak.firstOrder_stable`, `Weak.firstOrder_unstable` — the first-order threshold.
* `Weak.modalB`, `Weak.modalA`, `Weak.modalB_eq`, `Weak.modalA_eq`, `Weak.pump_modalA`,
  `Weak.blockMixed_eq` — the modal core and its decisive quantity in closed form.
* `Weak.fieldMixed`, `Weak.secondOrder_boundary` — the boundary decided at second order.
* `Driven`, `Driven.params`, `Driven.machine`, `Driven.critMatrix`, `Driven.shiftMatrix`,
  `Driven.machine_stateMatrix`, `Driven.rightVec`, `Driven.fieldLeft`, `Driven.sD`, `Driven.dD`,
  `Driven.eigen`, `Driven.modal`, `Driven.shift_eq`, `Driven.firstOrder_stable`,
  `Driven.firstOrder_unstable`, `Driven.coupB`, `Driven.coupRho`, `Driven.modalB_eq`,
  `Driven.modalA_eq`, `Driven.secondOrder_boundary` — the driven-field family: the flux-decay
  torque at first order, the cancellation of its resolvent terms on the boundary.

Corrections and sharpenings.
* Without the field (`K̂₂K̂₄ = 0`) the verdict on the boundary is the sign of `−d̂`: the boundary
  point with the natural frequency below half the pump frequency is unstable, the tongue bends
  toward lower stiffness, as Mathieu's transition curves
  `δ = 1/4 ± ε/2 − ε²/8` do. This is the
  opposite of the sign of `d|g'|²` in `SecondOrder.full_boundary_closed_form`, which concerns a
  modal pair detuned by a perturbation commuting with `J`; here the detuning (in `K₁`) and the
  damping (in `D`) act on one equation only, and their anticommuting part
  `n = D̂/(4H) − jd̂ν` (`BlockCoreClosedForm.critMixed`) reverses the verdict.
* With `ω₀K₂K₃K₄ > 0` the weakly coupled flux decay is stabilizing on the boundary wherever
  `D̂τ + 4Hd̂ > 0`; for `ω₀K₂K₃K₄ < 0` it is destabilizing there.
* The field mode does not change the parametric boundary at second order through the resolvent
  terms when it is driven at order one (`Driven`): its whole effect is its first-order damping
  and synchronizing torque in `s'`, `d'`. When both couplings are weak (`Weak`) its effect is
  only at second order, through the resolvent. The second-order effect of the flux decay
  therefore depends on the distinguished limit, not on the first-order data alone.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers) of the selected machine
model.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayParametric

open Complex Matrix Filter Topology
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open powerlib.ParametricResonance
open powerlib.ParametricResonance.BlockAveraging (physJ physLeft physRight expS modalP modalQ Fzc
  shiftRe shiftIm)
open powerlib.ParametricResonance.TwoToOne (modReal)
open powerlib.ParametricResonance.BlockCoreClosedForm
open powerlib.SpecialFunctions (re_neg_ofReal_sub_ofReal_mul_I norm_neg_ofReal_sub_ofReal_mul_I_sq
  norm_ofReal_mul_I_div_two_div_two_sq)

/-! ## The linearized one-axis machine -/

/-- The linearized one-axis (flux-decay) machine of Heffron–Phillips with constant field voltage:
the coefficients `K₁ … K₄`, inertia `H`, damping `D`, open-circuit field time constant `T'_{d0}`
and synchronous frequency `ω₀`. -/
structure Params where
  /-- Synchronizing torque coefficient `K₁ = ∂T_e/∂δ` at constant `E'_q`. -/
  K₁ : ℝ
  /-- Torque coefficient `K₂ = ∂T_e/∂E'_q` of the field flux. -/
  K₂ : ℝ
  /-- Impedance factor `K₃` of the field circuit. -/
  K₃ : ℝ
  /-- Demagnetizing coefficient `K₄` of a rotor-angle change. -/
  K₄ : ℝ
  /-- Inertia constant `H`. -/
  H : ℝ
  /-- Damping coefficient `D`. -/
  D : ℝ
  /-- Open-circuit transient time constant `T'_{d0}` of the field. -/
  Td0 : ℝ
  /-- Synchronous angular frequency `ω₀`. -/
  ω₀ : ℝ

namespace Params

/-- The state matrix in the state `(Δδ, Δω, ΔE'_q)`. -/
def stateMatrix (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, p.ω₀, 0;
     -p.K₁ / (2 * p.H), -p.D / (2 * p.H), -p.K₂ / (2 * p.H);
     -p.K₄ / p.Td0, 0, -1 / (p.K₃ * p.Td0)]

/-- **The state matrix is the model.** `ẋ = A x` in the state `x = (Δδ, Δω, ΔE'_q)` exactly when
`Δδ̇ = ω₀ Δω`, `2H Δω̇ = −K₁ Δδ − K₂ ΔE'_q − D Δω`, `T'_{d0} K₃ ΔĖ'_q = −ΔE'_q − K₃ K₄ Δδ`. -/
@[tmio M, powerlib_domain] theorem stateMatrix_mulVec_iff (p : Params) (hH : p.H ≠ 0)
    (hT : p.Td0 ≠ 0) (hK : p.K₃ ≠ 0) (x dx : Fin 3 → ℝ) :
    dx = p.stateMatrix *ᵥ x ↔
      dx 0 = p.ω₀ * x 1 ∧ 2 * p.H * dx 1 = -p.K₁ * x 0 - p.K₂ * x 2 - p.D * x 1 ∧
        p.Td0 * p.K₃ * dx 2 = -x 2 - p.K₃ * p.K₄ * x 0 := by
  have e0 : (p.stateMatrix *ᵥ x) 0 = p.ω₀ * x 1 := by
    simp [stateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e1 : 2 * p.H * (p.stateMatrix *ᵥ x) 1 = -p.K₁ * x 0 - p.K₂ * x 2 - p.D * x 1 := by
    simp [stateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  have e2 : p.Td0 * p.K₃ * (p.stateMatrix *ᵥ x) 2 = -x 2 - p.K₃ * p.K₄ * x 0 := by
    simp [stateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  constructor
  · rintro rfl
    exact ⟨e0, e1, e2⟩
  · rintro ⟨h0, h1, h2⟩
    have hH2 : 2 * p.H ≠ 0 := mul_ne_zero two_ne_zero hH
    have hTK : p.Td0 * p.K₃ ≠ 0 := mul_ne_zero hT hK
    funext i
    fin_cases i
    · exact h0.trans e0.symm
    · exact mul_left_cancel₀ hH2 (h1.trans e1.symm)
    · exact mul_left_cancel₀ hTK (h2.trans e2.symm)

/-- The machine with the synchronizing coefficient pumped: `K₁(t) = K₁ + κ cos Ωt`, every other
coefficient constant. -/
def pumped (p : Params) (κ Ω t : ℝ) : Params := { p with K₁ := p.K₁ + κ * Real.cos (Ω * t) }

end Params

/-! ## The distinguished limits at the 2:1 resonance -/

/-- The data shared by the distinguished limits `Weak`, `Driven` and
`FluxDecayConverse.Converse` at the 2:1 resonance: inertia `H`, frequency `ω₀`, half pump
frequency `ν`, the field constants `K₃`, `T'_{d0}`, and the first-order damping `D̂`, detuning `d̂`
and pump depth `η̂` (each multiplied by `ε` in the machine). -/
structure Limit where
  H : ℝ
  ω₀ : ℝ
  ν : ℝ
  K₃ : ℝ
  Td0 : ℝ
  Dh : ℝ
  dh : ℝ
  ηh : ℝ

namespace Limit

variable (f : Limit)

/-- The unpumped synchronizing coefficient at `ε`, `K₁ = (2H/ω₀) ν² (1 − 2εd̂)`. -/
def K1 (ε : ℝ) : ℝ := 2 * f.H / f.ω₀ * f.ν ^ 2 * (1 - 2 * ε * f.dh)

/-- The pump amplitude of the synchronizing coefficient at `ε`, `κ = (2H/ω₀) ν² εη̂`. -/
def amp (ε : ℝ) : ℝ := 2 * f.H / f.ω₀ * f.ν ^ 2 * (ε * f.ηh)

/-- The field time constant `τ = K₃T'_{d0}`. -/
def tau : ℝ := f.K₃ * f.Td0

/-- `m = 1 + ν²τ² = |1 + jντ|²`. -/
def mden : ℝ := 1 + f.ν ^ 2 * f.tau ^ 2

/-- The denominator `m` is positive. -/
@[tmio M, powerlib_domain] theorem mden_pos : 0 < f.mden := by
  rw [mden]; positivity

/-- The field pole `λ₃ = −1/(K₃ T'_{d0})`. -/
def fieldPole : ℝ := -1 / (f.K₃ * f.Td0)

/-- The field pole `λ₃ = −1/(K₃ T'_{d0})` is negative for `K₃ T'_{d0} > 0`. -/
@[tmio M, powerlib_domain] theorem fieldPole_neg (hτ : 0 < f.K₃ * f.Td0) :
    f.fieldPole < 0 := by
  rw [fieldPole, neg_div]
  exact neg_neg_of_pos (one_div_pos.mpr hτ)

/-- The modulation `A₁`, `Re{A₁ e^{j2νt}} = A₁ cos 2νt`: the pumped `K₁` in the torque equation. -/
def pumpMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; -((f.ηh * f.ν ^ 2 / f.ω₀ : ℝ) : ℂ), 0, 0; 0, 0, 0]

/-- The right eigenvector `r = (1, jν/ω₀, 0)` of the swing pair `jν` when the swing does not
reach the field at order one (`Weak`, `FluxDecayConverse.Converse`). -/
def rightVec : Fin 3 → ℂ := ![1, ((f.ν / f.ω₀ : ℝ) : ℂ) * I, 0]

/-- The left eigenvector `u = (1/2, −jω₀/(2ν), 0)` of the swing pair when the field does not reach
the torque at order one (`Weak`, `Driven`), `u r = 1`. -/
def leftVec : Fin 3 → ℂ := ![1 / 2, -(((f.ω₀ / (2 * f.ν) : ℝ) : ℂ) * I), 0]

/-- The field direction `e₃`. -/
def fieldVec : Fin 3 → ℝ := ![0, 0, 1]

/-- The components of `rightVec`. -/
@[tmio M, powerlib_domain] theorem rightVec_parts :
    ((f.rightVec 0).re = 1 ∧ (f.rightVec 0).im = 0) ∧
      ((f.rightVec 1).re = 0 ∧ (f.rightVec 1).im = f.ν / f.ω₀) ∧
      ((f.rightVec 2).re = 0 ∧ (f.rightVec 2).im = 0) := by
  simp [rightVec, -Complex.ofReal_div]

/-- The components of `leftVec`. -/
@[tmio M, powerlib_domain] theorem leftVec_parts :
    ((f.leftVec 0).re = 1 / 2 ∧ (f.leftVec 0).im = 0) ∧
      ((f.leftVec 1).re = 0 ∧ (f.leftVec 1).im = -(f.ω₀ / (2 * f.ν))) ∧
      ((f.leftVec 2).re = 0 ∧ (f.leftVec 2).im = 0) := by
  simp [leftVec, -Complex.ofReal_div]

/-- **The pump coefficient** `g = u A₁ r̄ = jη̂ν/2` of every pair of vectors with the swing
components `u₁ = −jω₀/(2ν)` and `r₀ = 1`: the pump acts on the angle in the torque equation. -/
@[tmio M, powerlib_domain] theorem pump_eq (u r : Fin 3 → ℂ) (hu : u 1 = f.leftVec 1)
    (hr : r 0 = 1) (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    u ⬝ᵥ (f.pumpMatrix *ᵥ star r) = ((f.ηh * f.ν / 2 : ℝ) : ℂ) * I := by
  have hν' : (f.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (f.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  simp [pumpMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu, hr, leftVec]
  field_simp

/-- **First-order threshold, stability.** A member of a limit whose critical matrix `A₀` has the
pair `±jν` (eigenvectors `u`, `r` with the swing components of `leftVec`, `rightVec`) and the field
pole `λ₃` (eigenvectors `w`, `v`), and whose first-order change `A₀'` shifts the pair by
`λ₁ = u A₀' r = −s − jd`, `s > 0`: below the threshold `(η̂ν)²/16 < s² + d²` every Floquet
multiplier of `A₀ + ε(A₀' + Re{A₁ e^{j2νt}})` lies inside the unit circle for all small `ε > 0`
(`BlockAveraging.three_stable`, `pump_eq`). -/
@[tmio M, powerlib_domain] theorem firstOrder_stable_of_eigen (hν : 0 < f.ν) (hω : f.ω₀ ≠ 0)
    (hτ : 0 < f.K₃ * f.Td0) {A₀ A₀' : Matrix (Fin 3) (Fin 3) ℝ} {u r : Fin 3 → ℂ}
    {w v : Fin 3 → ℝ} (h1 : A₀.map (algebraMap ℝ ℂ) *ᵥ r = ((f.ν : ℂ) * I) • r)
    (h2 : u ᵥ* A₀.map (algebraMap ℝ ℂ) = ((f.ν : ℂ) * I) • u) (h3 : u ⬝ᵥ r = 1)
    (h4 : A₀ *ᵥ v = f.fieldPole • v) (h5 : w ᵥ* A₀ = f.fieldPole • w) (h6 : w ⬝ᵥ v = 1)
    (hu : u 1 = f.leftVec 1) (hr : r 0 = 1) {s d : ℝ}
    (hsh : u ⬝ᵥ (A₀'.map (algebraMap ℝ ℂ) *ᵥ r) = -(s : ℂ) - (d : ℂ) * I) (hs : 0 < s)
    (hg : (f.ηh * f.ν) ^ 2 / 16 < s ^ 2 + d ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (x : Fin 3 → ℂ), x ≠ 0 →
      (Periodic.monodromy (physJ A₀ A₀' f.pumpMatrix 0 (2 * f.ν) ε) (2 * Real.pi / (2 * f.ν))
          0).map (algebraMap ℝ ℂ) *ᵥ x = μ • x → ‖μ‖ < 1 := by
  refine BlockAveraging.three_stable hν (f.fieldPole_neg hτ) h1 h2 h3 h4 h5 h6 A₀' f.pumpMatrix 0
    (CR := 0) one_pos (fun _ _ _ => continuous_const) (fun _ _ _ _ => by simp) ?_ ?_
  · rw [hsh, re_neg_ofReal_sub_ofReal_mul_I]; linarith
  · rw [hsh, f.pump_eq u r hu hr hν.ne' hω, norm_neg_ofReal_sub_ofReal_mul_I_sq,
      norm_ofReal_mul_I_div_two_sq]
    have : (f.ηh * f.ν / 2) ^ 2 / 4 = (f.ηh * f.ν) ^ 2 / 16 := by ring
    linarith

/-- **First-order threshold, parametric instability.** For a member as in
`firstOrder_stable_of_eigen` (any first-order damping `s`), `s² + d² < (η̂ν)²/16` gives Floquet
instability for all small `ε > 0` (`BlockAveraging.three_unstable`). -/
@[tmio M, powerlib_domain] theorem firstOrder_unstable_of_eigen (hν : 0 < f.ν) (hω : f.ω₀ ≠ 0)
    (hτ : 0 < f.K₃ * f.Td0) {A₀ A₀' : Matrix (Fin 3) (Fin 3) ℝ} {u r : Fin 3 → ℂ}
    {w v : Fin 3 → ℝ} (h1 : A₀.map (algebraMap ℝ ℂ) *ᵥ r = ((f.ν : ℂ) * I) • r)
    (h2 : u ᵥ* A₀.map (algebraMap ℝ ℂ) = ((f.ν : ℂ) * I) • u) (h3 : u ⬝ᵥ r = 1)
    (h4 : A₀ *ᵥ v = f.fieldPole • v) (h5 : w ᵥ* A₀ = f.fieldPole • w) (h6 : w ⬝ᵥ v = 1)
    (hu : u 1 = f.leftVec 1) (hr : r 0 = 1) {s d : ℝ}
    (hsh : u ⬝ᵥ (A₀'.map (algebraMap ℝ ℂ) *ᵥ r) = -(s : ℂ) - (d : ℂ) * I)
    (hg : s ^ 2 + d ^ 2 < (f.ηh * f.ν) ^ 2 / 16) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A₀ A₀' f.pumpMatrix 0 (2 * f.ν) ε)
        (2 * Real.pi / (2 * f.ν)) := by
  refine BlockAveraging.three_unstable hν (f.fieldPole_neg hτ) h1 h2 h3 h4 h5 h6 A₀' f.pumpMatrix
    0 (CR := 0) one_pos (fun _ _ _ => continuous_const) (fun _ _ _ _ => by simp) ?_
  rw [hsh, f.pump_eq u r hu hr hν.ne' hω, norm_neg_ofReal_sub_ofReal_mul_I_sq,
    norm_ofReal_mul_I_div_two_sq]
  have : (f.ηh * f.ν / 2) ^ 2 / 4 = (f.ηh * f.ν) ^ 2 / 16 := by ring
  linarith

end Limit

open Limit (fieldVec)

/-! ## The weak-coupling family at the 2:1 resonance -/

/-- The data of the weak-coupling family: the shared data of `Limit` and the two field couplings
`K̂₂`, `K̂₄` (multiplied by `ε` in the machine). -/
structure Weak extends Limit where
  K2h : ℝ
  K4h : ℝ

namespace Weak

variable (f : Weak)

/-- The machine at `ε`: `K₁ = (2H/ω₀) ν² (1 − 2εd̂)`, `K₂ = εK̂₂`, `K₄ = εK̂₄`, `D = εD̂`. -/
def params (ε : ℝ) : Params :=
  ⟨f.K1 ε, ε * f.K2h, f.K₃, ε * f.K4h, f.H, ε * f.Dh, f.Td0, f.ω₀⟩

/-- The machine of the family at `ε` and time `t`: `params ε` pumped,
`K₁(t) = (2H/ω₀) ν² (1 − 2εd̂ + εη̂ cos 2νt)`. -/
def machine (ε t : ℝ) : Params := (f.params ε).pumped (f.amp ε) (2 * f.ν) t

/-- The critical state matrix `A₀c` (pair `±jν`, field pole `−1/(K₃T'_{d0})`, no coupling). -/
def critMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, f.ω₀, 0; -(f.ν ^ 2 / f.ω₀), 0, 0; 0, 0, -1 / (f.K₃ * f.Td0)]

/-- The first-order change `A₀'`: detuning, damping and the two field couplings. -/
def shiftMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 2 * f.dh * f.ν ^ 2 / f.ω₀, -(f.Dh / (2 * f.H)), -(f.K2h / (2 * f.H));
    -(f.K4h / f.Td0), 0, 0]

/-- **The family's state matrix** is `A₀c + ε(A₀' + Re{A₁ e^{j2νt}})`. -/
@[tmio M, powerlib_domain] theorem machine_stateMatrix (hH : f.H ≠ 0) (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    (f.machine ε t).stateMatrix = physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε t :=
        by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.stateMatrix, machine, params, Params.pumped, Limit.K1, Limit.amp, physJ,
      modReal, ParametricResonance.NormalForm.pumpRe, critMatrix, shiftMatrix, Limit.pumpMatrix,
      -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_div] <;>
    field_simp <;> ring

/-! ## Modal coordinates and the first-order threshold -/

/-- **The eigen-data of `A₀c`**: the swing pair `jν` with `rightVec`, `leftVec` (`u r = 1`) and the
field pole with `e₃` as right and left eigenvector. -/
@[tmio M, powerlib_domain] theorem eigen (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    f.critMatrix.map (algebraMap ℝ ℂ) *ᵥ f.rightVec = ((f.ν : ℂ) * I) • f.rightVec ∧
      f.leftVec ᵥ* f.critMatrix.map (algebraMap ℝ ℂ) = ((f.ν : ℂ) * I) • f.leftVec ∧
      f.leftVec ⬝ᵥ f.rightVec = 1 ∧ f.critMatrix *ᵥ fieldVec = f.fieldPole • fieldVec ∧
      fieldVec ᵥ* f.critMatrix = f.fieldPole • fieldVec ∧ fieldVec ⬝ᵥ fieldVec = 1 := by
  have hν' : (f.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (f.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;>
      simp [critMatrix, Limit.rightVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring_nf <;> simp [I_sq]
  · funext i; fin_cases i <;>
      simp [critMatrix, Limit.leftVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring_nf <;> simp [I_sq]
  · simp [Limit.leftVec, Limit.rightVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring_nf
    simp [I_sq]
    ring
  · funext i; fin_cases i <;>
      simp [critMatrix, fieldVec, Limit.fieldPole, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i; fin_cases i <;>
      simp [critMatrix, fieldVec, Limit.fieldPole, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · simp [fieldVec, dotProduct, Fin.sum_univ_three]

/-- **The modal form of the family.** With `P = [Re r, −Im r, e₃]`, `Q = [2 Re u; 2 Im u; e₃ᵀ]`:
`Q P = P Q = I`, `Q A₀c P = diag(complexSymm(0, ν), λ₃)`, and the physical eigenvectors are `u`,
`r`. -/
@[tmio M, powerlib_domain] theorem modal (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    modalQ f.leftVec fieldVec * modalP f.rightVec fieldVec = 1 ∧
      modalP f.rightVec fieldVec * modalQ f.leftVec fieldVec = 1 ∧
      modalQ f.leftVec fieldVec * f.critMatrix * modalP f.rightVec fieldVec =
        fromBlocks (complexSymm 0 f.ν) 0 0 !![f.fieldPole] ∧
      physLeft (modalQ f.leftVec fieldVec) = f.leftVec ∧
      physRight (modalP f.rightVec fieldVec) = f.rightVec := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν hω
  exact BlockAveraging.modal_three hν h1 h2 h3 h4 h5 h6

/-- The first-order eigenvalue shift of the swing pair: `λ₁ = u A₀' r = −D̂/(4H) − j d̂ν`. The
field couplings do not enter at first order. -/
@[tmio M, powerlib_domain] theorem shift_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) (hH : f.H ≠ 0) :
    f.leftVec ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ f.rightVec) =
      -((f.Dh / (4 * f.H) : ℝ) : ℂ) - ((f.dh * f.ν : ℝ) : ℂ) * I := by
  have hν' : (f.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (f.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  have hH' : (f.H : ℂ) ≠ 0 := by exact_mod_cast hH
  simp [Limit.leftVec, Limit.rightVec, shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  field_simp
  ring_nf
  simp [I_sq]
  ring

/-- **First-order threshold, stability.** For `D̂ > 0` and `H²η̂²ν² < D̂² + 16H²d̂²ν²` every Floquet
multiplier of the family (state `(Δδ, Δω, ΔE'_q)`, period `2π/(2ν)`) lies inside the unit circle
for all small `ε > 0` (`Limit.firstOrder_stable_of_eigen` with `s = D̂/(4H)`, `d = d̂ν`). -/
@[tmio M, powerlib_domain] theorem firstOrder_stable (hH : 0 < f.H) (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν)
    (hτ : 0 < f.K₃ * f.Td0) (hD : 0 < f.Dh)
    (hg : f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 < f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν.ne' hω
  have hg' : (f.ηh * f.ν) ^ 2 / 16 < (f.Dh / (4 * f.H)) ^ 2 + (f.dh * f.ν) ^ 2 := by
    have e : (f.Dh / (4 * f.H)) ^ 2 + (f.dh * f.ν) ^ 2 - (f.ηh * f.ν) ^ 2 / 16 =
        (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 - f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) /
          (16 * f.H ^ 2) := by
      field_simp; ring
    have : 0 < (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 - f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) /
        (16 * f.H ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  filter_upwards [f.firstOrder_stable_of_eigen hν hω hτ h1 h2 h3 h4 h5 h6 rfl rfl
    (f.shift_eq hν.ne' hω hH.ne') (by positivity) hg'] with ε hε
  simpa only [f.machine_stateMatrix hH.ne' hω] using hε

/-- **First-order threshold, parametric instability.** For `D̂² + 16H²d̂²ν² < H²η̂²ν²` the family
is Floquet unstable for all small `ε > 0` (`Limit.firstOrder_unstable_of_eigen`). -/
@[tmio M, powerlib_domain] theorem firstOrder_unstable (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0)
    (hg : f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 < f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν.ne' hω
  have hg' : (f.Dh / (4 * f.H)) ^ 2 + (f.dh * f.ν) ^ 2 < (f.ηh * f.ν) ^ 2 / 16 := by
    have e : (f.Dh / (4 * f.H)) ^ 2 + (f.dh * f.ν) ^ 2 - (f.ηh * f.ν) ^ 2 / 16 =
        (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 - f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) /
          (16 * f.H ^ 2) := by
      field_simp; ring
    have : (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 - f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) /
        (16 * f.H ^ 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  filter_upwards [f.firstOrder_unstable_of_eigen hν hω hτ h1 h2 h3 h4 h5 h6 rfl rfl
    (f.shift_eq hν.ne' hω hH.ne') hg'] with ε hε
  simpa only [f.machine_stateMatrix hH.ne' hω] using hε

/-! ## The second-order boundary: the field mode through its resolvent -/

/-- The constant `O(ε)` part in modal coordinates, `Q A₀' P`: the critical block
`[[0, 0], [−2d̂ν, −D̂/(2H)]]` (detuning and damping, not commuting with `J`), the coupling
`β = (0, ω₀K̂₂/(2Hν))ᵀ` from the field into the pair and `γ = (−K̂₄/T'_{d0}, 0)` from the pair
into the field. -/
def modalB : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![0, 0; -(2 * f.dh * f.ν), -(f.Dh / (2 * f.H))]
    !![0; f.ω₀ * f.K2h / (2 * f.H * f.ν)] !![-(f.K4h / f.Td0), 0] 0

/-- The modulation in modal coordinates, `Q A₁ P`: only the critical block, `[[0, 0], [η̂ν, 0]]`. -/
def modalA : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] 0 0 0

@[tmio M, powerlib_domain] theorem modalB_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    modalQ f.leftVec fieldVec * f.shiftMatrix * modalP f.rightVec fieldVec = f.modalB := by
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modalQ, modalP, BlockAveraging.basisQ, BlockAveraging.basisP, BlockAveraging.critQ,
      BlockAveraging.critP, fieldVec, shiftMatrix, modalB, Matrix.mul_apply, Fin.sum_univ_three,
      r0, r0', r1, r1', r2, r2', l0, l0', l1, l1', l2, l2'] <;> field_simp

@[tmio M, powerlib_domain] theorem modalA_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    (modalQ f.leftVec fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec fieldVec).map (algebraMap ℝ ℂ) = f.modalA := by
  have hν' : (f.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (f.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modalQ, modalP, BlockAveraging.basisQ, BlockAveraging.basisP, BlockAveraging.critQ,
      BlockAveraging.critP, fieldVec, Limit.pumpMatrix, modalA, Matrix.mul_apply,
      Fin.sum_univ_three,
      r0, r0', r1, r1', r2, r2', l0, l0', l1, l1', l2, l2'] <;> field_simp

/-- The pump of the modal critical block: `g = u (Q A₁ P)₁₁ r̄ = j η̂ν/2`. -/
@[tmio M, powerlib_domain] theorem pump_modalA :
    Element.pump f.modalA.toBlocks₁₁ TwoToOne.left TwoToOne.right =
      ((f.ηh * f.ν : ℝ) : ℂ) * I / 2 := by
  rw [TwoToOne.pump_left_right]
  simp [modalA]
  try ring

@[tmio M, powerlib_domain] private theorem antiPump_modalA :
    ‖SecondOrder.antiPump f.modalA.toBlocks₁₁‖ ^ 2 = (f.ηh * f.ν) ^ 2 / 4 := by
  have h : SecondOrder.antiPump f.modalA.toBlocks₁₁ = -(((f.ηh * f.ν : ℝ) : ℂ) * I / 2) := by
    rw [SecondOrder.antiPump_eq]
    simp [modalA]
    try ring
  rw [h, norm_neg, norm_ofReal_mul_I_div_two_sq]

@[tmio M, powerlib_domain] private theorem fundSkew_modalA :
    fundSkew f.modalA.toBlocks₁₁ = ((f.ηh * f.ν / 2 : ℝ) : ℂ) := by
  simp [fundSkew, modalA]

@[tmio M, powerlib_domain] private theorem antiShift_modalB :
    antiShift f.modalB.toBlocks₁₁ = ⟨f.Dh / (4 * f.H), -(f.dh * f.ν)⟩ := by
  apply Complex.ext <;> simp [antiShift, modalB] <;> ring

@[tmio M, powerlib_domain] private theorem shift_modalB :
    shiftRe f.modalB = -(f.Dh / (4 * f.H)) ∧ shiftIm f.modalB = -(f.dh * f.ν) := by
  constructor <;> simp [shiftRe, shiftIm, modalB] <;> ring

@[tmio T, powerlib_foundation] private theorem antiShift_zero :
    antiShift (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  apply Complex.ext <;> simp [antiShift]

@[tmio M, powerlib_domain] private theorem projC_modal (hν : f.ν ≠ 0) (hH : f.H ≠ 0)
    (hT : f.Td0 ≠ 0) (hD : f.fieldPole ^ 2 + f.ν ^ 2 ≠ 0) :
    projC (f.modalB.toBlocks₁₂ * (f.modalB.toBlocks₂₁ * lamInv f.fieldPole f.ν)) =
      ⟨f.ω₀ * f.K2h * f.K4h / (4 * f.H * f.Td0 * (f.fieldPole ^ 2 + f.ν ^ 2)),
        -(f.ω₀ * f.K2h * f.K4h * f.fieldPole /
          (4 * f.H * f.ν * f.Td0 * (f.fieldPole ^ 2 + f.ν ^ 2)))⟩ := by
  apply Complex.ext <;> simp only [projC] <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one] <;>
    simp [modalB, lamInv, Transform.J] <;>
    field_simp <;> ring

set_option maxHeartbeats 1000000 in
/-- **The decisive quantity of the family in closed form**, with `τ = K₃T'_{d0}`:
`blockMixed = d̂(D̂²/(16H²) + d̂²ν² − 3η̂²ν²/32) + ω₀K₃K̂₂K̂₄(D̂τ + 4Hd̂)/(8H²(1 + ν²τ²))`.
The first term is the swing pair alone (`critMixed`: the anticommuting part of the damping and
detuning meets the pump); the second is the field mode through its resolvent
`(λ₃ − jν)⁻¹ = −τ/(1 + jντ)`: `(uβ)(λ₃ − jν)⁻¹(γr) = ω₀K₃K̂₂K̂₄(ντ + j)/(4Hν(1 + ν²τ²))`, the
damping and synchronizing torque of the flux decay at the oscillation frequency. -/
@[tmio M, powerlib_domain] theorem blockMixed_eq (hν : 0 < f.ν) (hH : f.H ≠ 0)
    (hτ : 0 < f.K₃ * f.Td0) :
    blockMixed 0 0 (2 * f.ν) !![f.fieldPole] f.modalA f.modalB =
      f.dh * (f.Dh ^ 2 / (16 * f.H ^ 2) + f.dh ^ 2 * f.ν ^ 2 - 3 * f.ηh ^ 2 * f.ν ^ 2 / 32) +
        f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.Dh * (f.K₃ * f.Td0) + 4 * f.H * f.dh) /
          (8 * f.H ^ 2 * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2)) := by
  have hK : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hA12 : f.modalA.toBlocks₁₂ = 0 := toBlocks_fromBlocks₁₂ _ _ _ _
  have hA21 : f.modalA.toBlocks₂₁ = 0 := toBlocks_fromBlocks₂₁ _ _ _ _
  have hup : upPlus f.modalA = 0 := by simp [upPlus, hA12]
  have hum : upMinus f.modalA = 0 := by simp [upMinus, hA12]
  have hlm : lowMinus f.modalA = 0 := by simp [lowMinus, hA21]
  have hl3 : lowThree f.modalA = 0 := by simp [lowThree, hA21]
  have hs0 : ∀ μ : ℝ, sylv !![f.fieldPole] μ 0 = 0 := fun μ => by simp [sylv]
  have h2 : 2 * f.ν / 2 = f.ν := by ring
  have hD : f.fieldPole ^ 2 + f.ν ^ 2 ≠ 0 := by
    have : 0 < f.ν ^ 2 := by positivity
    positivity
  have hP : couplingP !![f.fieldPole] f.modalA f.modalB (2 * f.ν) =
      f.modalB.toBlocks₁₂ * (f.modalB.toBlocks₂₁ * lamInv f.fieldPole f.ν) := by
    rw [couplingP, hup, hum, hlm, hl3, hs0, hs0, h2, sylv_fin_one hD]
    simp
  have hN : couplingN !![f.fieldPole] f.modalA f.modalB (2 * f.ν) = 0 := by
    rw [couplingN, hup, hlm, hs0]
    simp
  obtain ⟨hsr, hsi⟩ := f.shift_modalB
  rw [blockMixed, hP, hN, critMixed, f.projC_modal hν.ne' hH hT hD, re_sub_mul_I_mul_mk,
    antiShift_zero, star_zero, mul_zero, Complex.zero_re, mul_zero, add_zero, f.antiPump_modalA,
    f.pump_modalA, f.fundSkew_modalA, f.antiShift_modalB, re_mul_quarter_I_mul_star_mk, norm_mk_sq,
    hsr, hsi]
  simp only [Limit.fieldPole]
  field_simp
  ring

/-- The decisive second-order quantity of the family on its first-order boundary
(`τ = K₃T'_{d0}`): `−d̂η̂²ν²/32 + ω₀K₃K̂₂K̂₄(D̂τ + 4Hd̂)/(8H²(1 + ν²τ²))`. -/
def fieldMixed : ℝ :=
  -(f.dh * f.ηh ^ 2 * f.ν ^ 2 / 32) + f.ω₀ * f.K₃ * f.K2h * f.K4h *
    (f.Dh * (f.K₃ * f.Td0) + 4 * f.H * f.dh) / (8 * f.H ^ 2 * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2))

set_option maxHeartbeats 1000000 in
/-- **The flux-decay machine on its first-order boundary, decided at second order.** On the
boundary `D̂² + 16H²d̂²ν² = H²η̂²ν²` of the first-order threshold with `D̂ > 0`: for all small
`ε > 0`, `fieldMixed > 0` puts every Floquet multiplier of the family inside the unit circle and
`fieldMixed < 0` gives Floquet instability. Without the field (`K̂₂K̂₄ = 0`) the verdict is the sign
of `−d̂`: the boundary point with the natural frequency below half the pump frequency is unstable,
as for Mathieu's equation; the flux decay adds `ω₀K₃K̂₂K̂₄(D̂τ + 4Hd̂)/(8H²(1 + ν²τ²))`,
stabilizing for `ω₀K₂K₃K₄ > 0` wherever `D̂τ + 4Hd̂ > 0` (`τ = K₃T'_{d0}`). -/
@[tmio M, powerlib_domain] theorem secondOrder_boundary (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hD : 0 < f.Dh)
    (hb : f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) :
    (0 < f.fieldMixed →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (f.fieldMixed < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν))) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω
  have hω2 : 0 < 2 * f.ν := by linarith
  have hT : 0 < 2 * Real.pi / (2 * f.ν) := by positivity
  have hA0 : modalQ f.leftVec fieldVec * f.critMatrix * modalP f.rightVec fieldVec =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hρ := BlockAveraging.spectralRadius_expS_fin_one_lt_one (f.fieldPole_neg hτ) hT
  have hs : (physLeft (modalQ f.leftVec fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).re < 0 := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', re_neg_ofReal_sub_ofReal_mul_I]
    have : 0 < f.Dh / (4 * f.H) := by positivity
    linarith
  have hb' : ‖physLeft (modalQ f.leftVec fieldVec) ⬝ᵥ
        (f.pumpMatrix *ᵥ star (physRight (modalP f.rightVec fieldVec))) / 2‖ ^ 2 =
      ‖physLeft (modalQ f.leftVec fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP f.rightVec fieldVec))‖ ^ 2 := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', f.pump_eq f.leftVec f.rightVec rfl rfl hν.ne' hω,
      norm_neg_ofReal_sub_ofReal_mul_I_sq, norm_ofReal_mul_I_div_two_sq]
    have e : (f.ηh * f.ν / 2) ^ 2 / 4 - ((f.Dh / (4 * f.H)) ^ 2 + (f.dh * f.ν) ^ 2) =
        (f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 - (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2)) /
          (16 * f.H ^ 2) := by
      field_simp; ring
    rw [hb, sub_self, zero_div] at e
    linarith
  have h := PhysicalBoundary.physical_boundary hω2 hPQ hQP !![f.fieldPole] hA0 f.shiftMatrix
    f.pumpMatrix hs hb' hρ
  have hsh := BlockAveraging.shift_conj (modalP f.rightVec fieldVec)
    (modalQ f.leftVec fieldVec) f.shiftMatrix
  have hpu := BlockAveraging.pump_conj (modalP f.rightVec fieldVec)
    (modalQ f.leftVec fieldVec) f.pumpMatrix
  have e1 : -(physLeft (modalQ f.leftVec fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).re =
      0 - shiftRe (modalQ f.leftVec fieldVec * f.shiftMatrix * modalP f.rightVec fieldVec) := by
    rw [hsh]; simp
  have e2 : -(physLeft (modalQ f.leftVec fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).im =
      0 - shiftIm (modalQ f.leftVec fieldVec * f.shiftMatrix * modalP f.rightVec fieldVec) := by
    rw [hsh]; simp
  rw [e1, e2, ← hpu, mixedDet_effSecond 0 0 hω2 _ _ _ hρ, f.modalB_eq hν.ne' hω,
    f.modalA_eq hν.ne' hω] at h
  have hbt : (0 - shiftRe f.modalB) ^ 2 + (0 - shiftIm f.modalB) ^ 2 -
      ‖Element.pump f.modalA.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2 = 0 := by
    rw [f.pump_modalA, norm_ofReal_mul_I_div_two_div_two_sq, f.shift_modalB.1, f.shift_modalB.2]
    have e : (0 - -(f.Dh / (4 * f.H))) ^ 2 + (0 - -(f.dh * f.ν)) ^ 2 - (f.ηh * f.ν) ^ 2 / 16 =
        (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 - f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2) /
          (16 * f.H ^ 2) := by
      field_simp; ring
    rw [e, hb, sub_self, zero_div]
  have hfm : blockMixed 0 0 (2 * f.ν) !![f.fieldPole] f.modalA f.modalB = f.fieldMixed := by
    rw [f.blockMixed_eq hν hH.ne' hτ, fieldMixed]
    have hH2 : f.H ^ 2 ≠ 0 := by positivity
    have hd : f.Dh ^ 2 / (16 * f.H ^ 2) = f.ηh ^ 2 * f.ν ^ 2 / 16 - f.dh ^ 2 * f.ν ^ 2 := by
      field_simp
      linear_combination hb
    rw [hd]
    ring
  rw [hbt, mul_zero, neg_zero, zero_add, hfm] at h
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · filter_upwards [h.1 (mul_pos hT hpos)] with ε hε
    rw [show (fun t => (f.machine ε t).stateMatrix) =
        physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
      funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
    exact hε
  · filter_upwards [h.2 (mul_neg_of_pos_of_neg hT hneg)] with ε hε
    rw [show (fun t => (f.machine ε t).stateMatrix) =
        physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
      funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
    exact hε

end Weak

/-! ## The driven-field family: the flux-decay torque at first order -/

/-- The data of the driven-field family: the shared data of `Limit`; the angle drives the field at
order one (`K₄` fixed), the field acts on the torque at order `ε` (`K₂ = εK̂₂`). -/
structure Driven extends Limit where
  K₄ : ℝ
  K2h : ℝ

namespace Driven

variable (f : Driven)

/-- The machine at `ε`: `K₁ = (2H/ω₀) ν² (1 − 2εd̂)`, `K₂ = εK̂₂`, `D = εD̂`, `K₃`, `K₄` fixed. -/
def params (ε : ℝ) : Params :=
  ⟨f.K1 ε, ε * f.K2h, f.K₃, f.K₄, f.H, ε * f.Dh, f.Td0, f.ω₀⟩

/-- The machine of the family at `ε` and time `t`: `params ε` pumped,
`K₁(t) = (2H/ω₀) ν² (1 − 2εd̂ + εη̂ cos 2νt)`. -/
def machine (ε t : ℝ) : Params := (f.params ε).pumped (f.amp ε) (2 * f.ν) t

/-- The critical state matrix: the undamped swing pair `±jν` driving the field pole
`−1/(K₃T'_{d0})` through `K₄`. -/
def critMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, f.ω₀, 0; -(f.ν ^ 2 / f.ω₀), 0, 0; -(f.K₄ / f.Td0), 0, -1 / (f.K₃ * f.Td0)]

/-- The first-order change: detuning, damping and the torque of the field flux. -/
def shiftMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 2 * f.dh * f.ν ^ 2 / f.ω₀, -(f.Dh / (2 * f.H)), -(f.K2h / (2 * f.H)); 0, 0, 0]

/-- **The family's state matrix** is `A₀c + ε(A₀' + Re{A₁ e^{j2νt}})`. -/
@[tmio M, powerlib_domain] theorem machine_stateMatrix (hH : f.H ≠ 0) (hω : f.ω₀ ≠ 0)
    (ε t : ℝ) :
    (f.machine ε t).stateMatrix = physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε t :=
        by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Params.stateMatrix, machine, params, Params.pumped, Limit.K1, Limit.amp, physJ,
      modReal, ParametricResonance.NormalForm.pumpRe, critMatrix, shiftMatrix, Limit.pumpMatrix,
      -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_div] <;>
    field_simp <;> ring

/-- The right eigenvector of `jν`: `r = (1, jν/ω₀, −K₃K₄/(1 + jντ))`; the swing drives the field. -/
def rightVec : Fin 3 → ℂ :=
  ![1, ((f.ν / f.ω₀ : ℝ) : ℂ) * I,
    ((-(f.K₃ * f.K₄ / f.mden) : ℝ) : ℂ) + ((f.K₃ * f.K₄ * f.ν * f.tau / f.mden : ℝ) : ℂ) * I]

/-- The left eigenvector of the field pole, `ℓ = (K₃K₄/m, −ω₀τK₃K₄/m, 1)`, `ℓ e₃ = 1`. -/
def fieldLeft : Fin 3 → ℝ :=
  ![f.K₃ * f.K₄ / f.mden, -(f.ω₀ * f.tau * f.K₃ * f.K₄ / f.mden), 1]

/-- The first-order damping of the swing pair, `s' = D̂/(4H) + ω₀K₃K₄K̂₂τ/(4Hm)`: mechanical
damping plus the damping torque of the flux decay. -/
def sD : ℝ := f.Dh / (4 * f.H) + f.ω₀ * f.K₃ * f.K₄ * f.K2h * f.tau / (4 * f.H * f.mden)

/-- The first-order detuning `d' = d̂ν + ω₀K₃K₄K̂₂/(4Hνm)`: the detuning of `K₁` plus the
(negative) synchronizing torque of the flux decay. -/
def dD : ℝ := f.dh * f.ν + f.ω₀ * f.K₃ * f.K₄ * f.K2h / (4 * f.H * f.ν * f.mden)

@[tmio M, powerlib_domain] private theorem rightVec_parts :
    ((f.rightVec 0).re = 1 ∧ (f.rightVec 0).im = 0) ∧
      ((f.rightVec 1).re = 0 ∧ (f.rightVec 1).im = f.ν / f.ω₀) ∧
      ((f.rightVec 2).re = -(f.K₃ * f.K₄ / f.mden) ∧
        (f.rightVec 2).im = f.K₃ * f.K₄ * f.ν * f.tau / f.mden) := by
  simp [rightVec, -Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_neg]

/-- **The eigen-data of the critical matrix**: the swing pair `jν` with `rightVec`, `leftVec`
(`u r = 1`) and the field pole with `e₃` and `fieldLeft`. -/
@[tmio M, powerlib_domain] theorem eigen (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0)
    (hτ : 0 < f.K₃ * f.Td0) :
    f.critMatrix.map (algebraMap ℝ ℂ) *ᵥ f.rightVec = ((f.ν : ℂ) * I) • f.rightVec ∧
      f.leftVec ᵥ* f.critMatrix.map (algebraMap ℝ ℂ) = ((f.ν : ℂ) * I) • f.leftVec ∧
      f.leftVec ⬝ᵥ f.rightVec = 1 ∧ f.critMatrix *ᵥ fieldVec = f.fieldPole • fieldVec ∧
      f.fieldLeft ᵥ* f.critMatrix = f.fieldPole • f.fieldLeft ∧
      f.fieldLeft ⬝ᵥ fieldVec = 1 := by
  have hK : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hm := f.mden_pos.ne'
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> apply Complex.ext <;>
      simp [critMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re,
        Complex.mul_im, r0, r0', r1, r1', r2, r2', -Complex.ofReal_div, -Complex.ofReal_mul,
        -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_inv] <;>
      simp only [Limit.mden, Limit.tau] at * <;> field_simp <;> ring
  · funext i; fin_cases i <;> apply Complex.ext <;>
      simp [critMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Complex.mul_re,
        Complex.mul_im, l0, l0', l1, l1', l2, l2', -Complex.ofReal_div, -Complex.ofReal_mul,
        -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_inv] <;> field_simp
  · apply Complex.ext <;>
      simp [dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, r0, r0', r1, r1', r2,
        r2', l0, l0', l1, l1', l2, l2'] <;> field_simp <;> ring
  · funext i; fin_cases i <;>
      simp [critMatrix, fieldVec, Limit.fieldPole, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i; fin_cases i <;>
      simp [critMatrix, fieldLeft, Limit.fieldPole, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three] <;>
      simp only [Limit.mden, Limit.tau] at * <;> field_simp <;> ring
  · simp [fieldLeft, fieldVec, dotProduct, Fin.sum_univ_three]

/-- **The modal form of the driven-field family** (`P = [Re r, −Im r, e₃]`,
`Q = [2 Re u; 2 Im u; ℓ]`). -/
@[tmio M, powerlib_domain] theorem modal (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0)
    (hτ : 0 < f.K₃ * f.Td0) :
    modalQ f.leftVec f.fieldLeft * modalP f.rightVec fieldVec = 1 ∧
      modalP f.rightVec fieldVec * modalQ f.leftVec f.fieldLeft = 1 ∧
      modalQ f.leftVec f.fieldLeft * f.critMatrix * modalP f.rightVec fieldVec =
        fromBlocks (complexSymm 0 f.ν) 0 0 !![f.fieldPole] ∧
      physLeft (modalQ f.leftVec f.fieldLeft) = f.leftVec ∧
      physRight (modalP f.rightVec fieldVec) = f.rightVec := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν hω hτ
  exact BlockAveraging.modal_three hν h1 h2 h3 h4 h5 h6

/-- The first-order eigenvalue shift `λ₁ = −s' − j d'`: the damping and synchronizing torque of
the flux decay at the oscillation frequency enter at first order. -/
@[tmio M, powerlib_domain] theorem shift_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) (hH : f.H ≠ 0) :
    f.leftVec ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ f.rightVec) =
      -(f.sD : ℂ) - (f.dD : ℂ) * I := by
  have hm := f.mden_pos.ne'
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  apply Complex.ext <;>
    simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re,
      Complex.mul_im, r0, r0', r1, r1', r2, r2', l1, l1', sD, dD, -Complex.ofReal_div,
      -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_neg, -Complex.ofReal_inv] <;>
    field_simp <;> ring

/-- **First-order threshold of the driven-field family, stability.** For `s' > 0` and
`(η̂ν)²/16 < s'² + d'²` every Floquet multiplier lies inside the unit circle for all small
`ε > 0` (`Limit.firstOrder_stable_of_eigen`). -/
@[tmio M, powerlib_domain] theorem firstOrder_stable (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hg : (f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν.ne' hω hτ
  filter_upwards [f.firstOrder_stable_of_eigen hν hω hτ h1 h2 h3 h4 h5 h6 rfl rfl
    (f.shift_eq hν.ne' hω hH.ne') hs hg] with ε hε
  simpa only [f.machine_stateMatrix hH.ne' hω] using hε

/-- **First-order threshold of the driven-field family, parametric instability**:
`s'² + d'² < (η̂ν)²/16` gives Floquet instability for all small `ε > 0`
(`Limit.firstOrder_unstable_of_eigen`). -/
@[tmio M, powerlib_domain] theorem firstOrder_unstable (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hg : f.sD ^ 2 + f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f.eigen hν.ne' hω hτ
  filter_upwards [f.firstOrder_unstable_of_eigen hν hω hτ h1 h2 h3 h4 h5 h6 rfl rfl
    (f.shift_eq hν.ne' hω hH.ne') hg] with ε hε
  simpa only [f.machine_stateMatrix hH.ne' hω] using hε

/-- The field-to-pair coupling `b = ω₀K̂₂/(2Hν)` and the pair-to-field gain `ρ = K₃K₄ντ/m` in
modal coordinates. -/
def coupB : ℝ := f.ω₀ * f.K2h / (2 * f.H * f.ν)

/-- `ρ = K₃K₄ντ/m`. -/
def coupRho : ℝ := f.K₃ * f.K₄ * f.ν * f.tau / f.mden

@[tmio M, powerlib_domain] theorem modalB_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) (hH : f.H ≠ 0) :
    modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec fieldVec =
      fromBlocks !![0, 0; -(2 * f.dD), -(2 * f.sD)] !![0; f.coupB]
        !![-(2 * f.coupRho * f.dD), -(2 * f.coupRho * f.sD)] !![f.coupRho * f.coupB] := by
  have hm := f.mden_pos.ne'
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modalQ, modalP, BlockAveraging.basisQ, BlockAveraging.basisP, BlockAveraging.critQ,
      BlockAveraging.critP, fieldVec, fieldLeft, shiftMatrix, Matrix.mul_apply,
      Fin.sum_univ_three, r0, r0', r1, r1', r2, r2', l0, l0', l1, l1', l2, l2', sD, dD, coupB,
      coupRho] <;> field_simp <;> ring

@[tmio M, powerlib_domain] theorem modalA_eq (hν : f.ν ≠ 0) (hω : f.ω₀ ≠ 0) :
    (modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec fieldVec).map (algebraMap ℝ ℂ) =
      fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] 0
        !![((f.coupRho * (f.ηh * f.ν) : ℝ) : ℂ), 0] 0 := by
  have hm := f.mden_pos.ne'
  have hν' : (f.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hω' : (f.ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω
  obtain ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩⟩ := f.rightVec_parts
  obtain ⟨⟨l0, l0'⟩, ⟨l1, l1'⟩, ⟨l2, l2'⟩⟩ := f.leftVec_parts
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [modalQ, modalP, BlockAveraging.basisQ, BlockAveraging.basisP, BlockAveraging.critQ,
      BlockAveraging.critP, fieldVec, fieldLeft, Limit.pumpMatrix, Matrix.mul_apply,
      Fin.sum_univ_three, r0, r0', r1, r1', r2, r2', l0, l0', l1, l1', l2, l2', coupRho] <;>
    field_simp

set_option maxHeartbeats 1000000 in
/-- **The driven-field family on its first-order boundary, decided at second order.** On the
boundary `s'² + d'² = (η̂ν)²/16` with `s' > 0` (`s' = sD`, `d' = dD`, the slow-flow damping and
detuning with the flux-decay torque included): for all small `ε > 0`, `d' < 0` puts every Floquet
multiplier inside the unit circle and `d' > 0` gives Floquet instability. The resolvent terms of
the field mode (`(λ₃ ∓ jν)⁻¹`, through the constant and the modulated coupling of the field) are
proportional to `s'² + d'² − |g/2|²` and cancel exactly on the boundary: beyond its first-order
torque the field mode does not move the boundary at second order, and the verdict is the
Mathieu-type sign of `−d'` (`BlockCoreClosedForm.sameRow_blockMixed`). -/
@[tmio M, powerlib_domain] theorem secondOrder_boundary (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    (f.dD < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))
            0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (0 < f.dD →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
          (2 * Real.pi / (2 * f.ν))) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω hτ
  have hω2 : 0 < 2 * f.ν := by linarith
  have hT : 0 < 2 * Real.pi / (2 * f.ν) := by positivity
  have hA0 : modalQ f.leftVec f.fieldLeft * f.critMatrix * modalP f.rightVec fieldVec =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hρ := BlockAveraging.spectralRadius_expS_fin_one_lt_one (f.fieldPole_neg hτ) hT
  have hs' : (physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).re < 0 := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', re_neg_ofReal_sub_ofReal_mul_I]; linarith
  have hb' : ‖physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ
        (f.pumpMatrix *ᵥ star (physRight (modalP f.rightVec fieldVec))) / 2‖ ^ 2 =
      ‖physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP f.rightVec fieldVec))‖ ^ 2 := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', f.pump_eq f.leftVec f.rightVec rfl rfl hν.ne' hω,
      norm_neg_ofReal_sub_ofReal_mul_I_sq, norm_ofReal_mul_I_div_two_sq, hb]
    ring
  have h := PhysicalBoundary.physical_boundary hω2 hPQ hQP !![f.fieldPole] hA0 f.shiftMatrix
    f.pumpMatrix hs' hb' hρ
  have hsh := BlockAveraging.shift_conj (modalP f.rightVec fieldVec)
    (modalQ f.leftVec f.fieldLeft) f.shiftMatrix
  have hpu := BlockAveraging.pump_conj (modalP f.rightVec fieldVec)
    (modalQ f.leftVec f.fieldLeft) f.pumpMatrix
  have e1 : -(physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).re =
      0 - shiftRe (modalQ f.leftVec f.fieldLeft * f.shiftMatrix *
        modalP f.rightVec fieldVec) := by
    rw [hsh]; simp
  have e2 : -(physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP f.rightVec fieldVec))).im =
      0 - shiftIm (modalQ f.leftVec f.fieldLeft * f.shiftMatrix *
        modalP f.rightVec fieldVec) := by
    rw [hsh]; simp
  rw [e1, e2, ← hpu, mixedDet_effSecond 0 0 hω2 _ _ _ hρ, f.modalB_eq hν.ne' hω hH.ne',
    f.modalA_eq hν.ne' hω, sameRow_blockMixed _ _ _ _ _ _ _ hν] at h
  have hsr : shiftRe (fromBlocks !![0, 0; -(2 * f.dD), -(2 * f.sD)] !![0; f.coupB]
      !![-(2 * f.coupRho * f.dD), -(2 * f.coupRho * f.sD)] !![f.coupRho * f.coupB]) = -f.sD := by
    simp [shiftRe]; ring
  have hsi : shiftIm (fromBlocks !![0, 0; -(2 * f.dD), -(2 * f.sD)] !![0; f.coupB]
      !![-(2 * f.coupRho * f.dD), -(2 * f.coupRho * f.sD)] !![f.coupRho * f.coupB]) = -f.dD := by
    simp [shiftIm]; ring
  have hpump : Element.pump (fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] 0
      !![((f.coupRho * (f.ηh * f.ν) : ℝ) : ℂ), 0] 0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ
        ).toBlocks₁₁ TwoToOne.left TwoToOne.right = ((f.ηh * f.ν : ℝ) : ℂ) * I / 2 := by
    rw [TwoToOne.pump_left_right]; simp; try ring
  rw [hsr, hsi, hpump, norm_ofReal_mul_I_div_two_div_two_sq, sub_neg_eq_add, zero_add, zero_sub,
    neg_neg, hb, sub_self, mul_zero, neg_zero, zero_add] at h
  have hab : 0 < (f.ηh * f.ν) ^ 2 := by
    have : 0 < f.sD ^ 2 := by positivity
    nlinarith [sq_nonneg f.dD]
  have hval : f.dD * ((f.ηh * f.ν) ^ 2 / 16 - 3 * (f.ηh * f.ν) ^ 2 / 32) / f.ν -
      2 * f.coupB * f.coupRho * f.fieldPole * 0 / (f.fieldPole ^ 2 + f.ν ^ 2) =
        -(f.dD * (f.ηh * f.ν) ^ 2 / (32 * f.ν)) := by
    field_simp; ring
  rw [hval] at h
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · have hm : 0 < -(f.dD * (f.ηh * f.ν) ^ 2 / (32 * f.ν)) := by
      have : f.dD * (f.ηh * f.ν) ^ 2 / (32 * f.ν) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hab) (by positivity)
      linarith
    filter_upwards [h.1 (mul_pos hT hm)] with ε hε
    rw [show (fun t => (f.machine ε t).stateMatrix) =
        physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
      funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
    exact hε
  · have hm : -(f.dD * (f.ηh * f.ν) ^ 2 / (32 * f.ν)) < 0 := by
      have : 0 < f.dD * (f.ηh * f.ν) ^ 2 / (32 * f.ν) := by positivity
      linarith
    filter_upwards [h.2 (mul_neg_of_pos_of_neg hT hm)] with ε hε
    rw [show (fun t => (f.machine ε t).stateMatrix) =
        physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
      funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
    exact hε

end Driven

end powerlib.Synchronous.FluxDecayParametric
