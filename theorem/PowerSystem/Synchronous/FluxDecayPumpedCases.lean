import theorem.PowerSystem.Synchronous.FluxDecayPumped
import theorem.ParametricResonance.BlockNegativeDamping
import theorem.Periodic.FloquetLyapunov
import theorem.ParametricResonance.CoreAllOrdersClosedForm
import theorem.ParametricResonance.CriticalBranchFlat
import theorem.ParametricResonance.CoreZeroDamping

/-! # The pumped flux-decay machine: negative damping, the boundary at every order, the free rotor

`theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` reads the linearized one-axis
(flux-decay) machine with a pumped synchronizing coefficient through its Floquet semantics
(`Synchronous.FluxDecayPumped.family`) and decides the three distinguished limits of the data
models (`FluxDecayParametric.Weak`, `FluxDecayParametric.Driven`, `FluxDecayConverse.Converse`)
for positive first-order damping, away from the doubly degenerate points. This module adds the
cases it leaves open.

* Negative first-order damping (`D̂ < 0` for `Weak`, `s' < 0` for `Driven`, `Converse`;
  `s' = D̂/(4H) + κτ` contains the flux-decay damping torque). The first-order shift of the swing
  pair has positive real part, so the pumped machine is Floquet unstable for all small `ε > 0`
  whatever the pump depth and the detuning (`weak_floquetUnstable_of_damping`,
  `driven_floquetUnstable_of_damping`, `converse_floquetUnstable_of_damping`, through
  `NegativeDamping.physical_unstable_damping`): below the threshold the averaged slow flow is a
  source, on it a saddle-node, above it a saddle. The unpumped (averaged) machine and the frozen
  machines at every time are unstable as well (their Routh quantity is `ε(c₁ + O(ε))`, `c₁ < 0`,
  uniformly in time): the oscillatory small-signal instability is seen by every level
  (`weak_negDamping_mem_den_unstable`, `driven_negDamping_mem_den_unstable`,
  `converse_negDamping_mem_den_unstable`). With the positive case of
  `Synchronous.FluxDecayPumped`, every nonzero first-order damping is decided
  (`weak_mem_den_iff_of_ne`, `driven_mem_den_iff_of_ne`, `converse_mem_den_iff_of_ne`).
* The first-order boundary at every order (`Driven`, `Converse`). The state matrix is exactly
  `A₀c + ε(A₀' + A₁ cos 2νt)`, so the monodromy matrix is entire in `ε` and the verdict on the
  boundary `s'² + d'² = (η̂ν)²/16`, `s' > 0`, is the sign of the first nonvanishing Taylor
  coefficient `κₖ` of the critical exponent of the modal core (`drivenKappaCoeff`,
  `converseKappaCoeff`; `driven_boundary_all_orders`, `converse_boundary_all_orders`, through
  `CoreAllOrders.physical_all_orders`): `κₖ < 0` attractive, `κₖ > 0` unstable
  (`driven_boundary_mem_den_iff`, `converse_boundary_mem_den_iff`); if every `κₖ` vanishes, `−1`
  is a simple multiplier and the others lie inside the unit circle for all small `ε > 0`
  (`FlatBranch.physical_flat_powerBounded`): the pumped machine is Lyapunov stable and satisfies
  no attractive sentence (`driven_boundary_flat_mem_den_lyapunovStable`,
  `converse_boundary_flat_mem_den_lyapunovStable`). In closed form
  `κ₁ = −T secondM/s'` and `κ₂ = −T thirdK/(2s')` (`CoreAllOrders.core_kappa_low`): the
  second- and third-order verdicts of `Synchronous.FluxDecayPumped`. At the doubly degenerate
  points (`d' = 0`, `48κν²τ³ = 7s'(1 + 9ν²τ²)`) `κ₀ = κ₁ = κ₂ = 0`
  (`driven_doublyDegenerate_kappa`, `converse_doublyDegenerate_kappa`) and the first
  nonvanishing `κₖ`, `k ≥ 3`, decides (`driven_doublyDegenerate_mem_den_iff`,
  `converse_doublyDegenerate_mem_den_iff`); there `κ₃ = 0` and
  `κ₄ = 5πs'⁵(5 + 13ν²τ²)/(4608ν⁵(1 + 25ν²τ²)) > 0`, both machines unstable
  (`theorem/PowerSystem/Synchronous/FluxDecayDoublyDegenerate.lean`).
* Zero first-order damping (`D̂ = 0` for `Weak`, `s' = 0` for `Driven`, `Converse`). With
  `d'² < (η̂ν)²/16` the first-order verdict is instability; with `(η̂ν)²/16 < d'²` the averaged
  slow flow is a centre and the second-order damping `Re a₂` of the modal core decides
  (`ZeroDamping.physical_zero_damping`): in closed form `Re a₂ = −ω₀K₃K̂₂K̂₄τ/(4Hm)` (`Weak`, the
  flux-decay damping torque at order `ε²`) and `Re a₂ = −2κντ³d'/m` (`Driven`, `Converse`, with
  their flux-decay gains `κ`), `m = 1 + ν²τ²` (`weak_zeroDamping_data`,
  `driven_zeroDamping_data`, `converse_zeroDamping_data`). The machine is attractive for all small
  `ε > 0` exactly when `K̂₂K̂₄ > 0`, resp. `κd' > 0`, and unstable when it is negative
  (`weak_zeroDamping_floquet`, `driven_zeroDamping_floquet`, `converse_zeroDamping_floquet`;
  `weak_zeroDamping_mem_den_iff`, `driven_zeroDamping_mem_den_iff`,
  `converse_zeroDamping_mem_den_iff`).
* Multipliers on the unit circle. Lyapunov stability and instability of a pumped machine are
  decided by the Floquet multipliers in every case (`Periodic.floquet_den_lyapunovStable`,
  `Periodic.floquet_den_unstable` of `theorem/Periodic/FloquetLyapunov.lean`: the closed unit disk
  with semisimple unimodular multipliers, resp. a multiplier outside or a defective one on the
  circle), but the family's translation into its two requirements is exact on neither: not for
  Lyapunov stability (`Synchronous.FluxDecayPumped.not_exact_lyapunovStable`: semisimple
  multipliers `−1, −1`) and not for instability (`not_exact_unstable`): the free rotor
  `K₁ = K₂ = K₄ = D = 0` without pump has the monodromy matrix
  `[[1, 2π, 0], [0, 1, 0], [0, 0, e^{−2π}]]` (`Ω = 1`), a Jordan block at the multiplier `1` with
  every multiplier in the closed disk: unstable (the angle drifts as `Δδ(0) + tΔω(0)`) without a
  multiplier outside the circle.

Model boundary.
* One synchronous machine, the linearized one-axis model of Heffron–Phillips at an operating
  point in the state `(Δδ, Δω, ΔE'_q)`, in this order; continuous time, linear, periodic; constant
  field voltage and mechanical torque (no AVR, exciter, PSS, damper windings, stator transients,
  saturation, network or multi-machine dynamics); `K₁` pumped as `K₁ + κ cos Ωt`
  (`Synchronous.FluxDecayPumped.Model`, `H, ω₀, K₃, T'_{d0}, Ω > 0`), read stroboscopically over
  the pump period (discrete time, no ports); the frozen and unpumped machines are members of
  `Synchronous.FluxDecay.family` (continuous time).
* The verdicts concern the distinguished limits of the data models at `ε`, pump frequency `2ν`,
  for all sufficiently small `ε > 0`, with `H, ω₀, K₃, T'_{d0}, ν > 0`. The doubly degenerate
  points are decided in `theorem/PowerSystem/Synchronous/FluxDecayDoublyDegenerate.lean`
  (`κ₄ > 0`: unstable). Zero damping with a one-way field coupling (`D̂ = 0`, `K̂₂K̂₄ = 0`, resp.
  `s' = 0`, `κ = 0`, where `Re a₂ = 0`) never satisfies an attractive sentence, for every `ε`
  (`theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`). At `s' = 0`, `d' = 0` the machine
  is unstable for `η̂ν ≠ 0` (below the centre,
  `Synchronous.FluxDecayPumped.driven_mem_den_unstable`) and, without pump (`η̂ = 0`), Lyapunov
  stable and not attractive for every `κ`
  (`theorem/PowerSystem/Synchronous/FluxDecayCentreEdge.lean`). On the centre's edge
  `d'² = (η̂ν)²/16`, `d' ≠ 0`, at `s' = 0`, `κ ≠ 0`: attractive exactly when `d' < 0` and `κ < 0`,
  unstable otherwise; with `κ = 0`: Lyapunov stable for `d' < 0`, unstable for `d' > 0` (same
  file). Not covered: the nonlinear pumped machine (treated at no load,
  pumped through the field voltage, in `theorem/PowerSystem/Synchronous/OneAxisFieldPumped.lean`).
* The free rotor is the single witness of the inexact instability translation: `K₁ = K₂ = K₄ =
  D = 0`, `κ = 0`, `H = ω₀ = K₃ = T'_{d0} = 1`, `Ω = 1`.

Source: Agda scaffold `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.agda` (the levels at
negative damping and the obligations Lean proves); the open items of
`theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` (Model boundary: "negative first-order
damping below the threshold (no verdict of the data models), the doubly degenerate boundary
points of `Driven` and `Converse`") and the wave-10 report (exactness of the instability
translation); W. G. Heffron, R. A. Phillips, AIEE Trans. PAS-71 (1952); F. P. deMello,
C. Concordia, IEEE Trans. PAS-88 (1969); P. Kundur, *Power System Stability and Control* (1994)
§12.3; `NegativeDamping.physical_unstable_damping`, `CoreAllOrders.physical_all_orders`,
`CoreAllOrders.core_kappa_low`, `FlatBranch.physical_flat_powerBounded`,
`ZeroDamping.physical_zero_damping`, `ZeroDamping.three_state_re_a2`,
`Periodic.floquet_not_exact_unstable`, `Periodic.floquet_lyapunovStable_not_attractive`.

Results.
* `weak_floquetUnstable_of_damping`, `driven_floquetUnstable_of_damping`,
  `converse_floquetUnstable_of_damping` — negative first-order damping, every pump depth.
* `drivenKappaCoeff`, `converseKappaCoeff`; `driven_boundary_all_orders`,
  `converse_boundary_all_orders` — the first-order boundary at every order;
  `driven_doublyDegenerate_kappa`, `converse_doublyDegenerate_kappa` — `κ₀ = κ₁ = κ₂ = 0` at
  the doubly degenerate points.
* `weak_zeroDamping_data`, `driven_zeroDamping_data`, `converse_zeroDamping_data` — `Re a₂` at
  zero first-order damping in closed form; `weak_zeroDamping_floquet`,
  `driven_zeroDamping_floquet`, `converse_zeroDamping_floquet` — the second-order verdicts.

Family and connection conclusions.
* `weak_negDamping_mem_den_unstable`, `driven_negDamping_mem_den_unstable`,
  `converse_negDamping_mem_den_unstable` (two families): the pumped, the unpumped and the frozen
  machines are all unstable.
* `weak_mem_den_iff_of_ne`, `driven_mem_den_iff_of_ne`, `converse_mem_den_iff_of_ne`: the
  attractive sentences for every nonzero first-order damping.
* `driven_boundary_mem_den_iff`, `converse_boundary_mem_den_iff`,
  `driven_doublyDegenerate_mem_den_iff`, `converse_doublyDegenerate_mem_den_iff`: the boundary
  verdicts at every order as sentences; `driven_boundary_flat_mem_den_lyapunovStable`,
  `converse_boundary_flat_mem_den_lyapunovStable`: the flat case is Lyapunov stable and not
  attractive.
* `weak_zeroDamping_mem_den_iff`, `driven_zeroDamping_mem_den_iff`,
  `converse_zeroDamping_mem_den_iff`: zero first-order damping as sentences.
* `decide_of_eventually`: members decided by eventual Schur stability and eventual Floquet
  instability.
* `not_exact_unstable` (boundary witness): the instability translation is sound, not exact.
-/

noncomputable section
namespace powerlib.Synchronous.FluxDecayPumpedCases

open Matrix TMIO Filter Topology Complex
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open powerlib.Synchronous.FluxDecayParametric (Params Weak Driven)
open powerlib.Synchronous.FluxDecayConverse (Converse)
open powerlib.Synchronous.FluxDecay (routhQuantity)
open powerlib.Synchronous.FluxDecayPumped (family weakPumped drivenPumped conversePumped)
open powerlib.Synchronous.FluxDecayThirdOrder (drivenKappa)
open powerlib.ParametricResonance
open powerlib.ParametricResonance.BlockAveraging (physJ physLeft physRight modalP modalQ)
open powerlib.ParametricResonance.BlockThirdOrderClosedForm (coreData thirdK secondM)
open powerlib.ParametricResonance.ThreeStateThirdOrder (srA srB cvA cvB)
open powerlib.ParametricResonance.BlockCoreClosedForm (norm_ofReal_mul_I_div_two_sq)
open powerlib.ParametricResonance.ZeroDamping (add_fromBlocks_slowFlow_zero)
open powerlib.SpecialFunctions (re_neg_ofReal_sub_ofReal_mul_I norm_neg_ofReal_sub_ofReal_mul_I_sq)
open powerlib.Dynamics (exists_forall_of_eventually_nhdsGT_zero)

/-! ## Small-parameter helpers -/

/-- `ε(a + εb) < 0` for `a < 0`, `|b| ≤ B` and `0 < ε`, `εB < −a`. -/
@[tmio T, powerlib_foundation] private theorem mul_neg_of_small {a B ε b : ℝ}
    (hε : 0 < ε) (hεB : ε * B < -a) (hb : |b| ≤ B) : ε * (a + ε * b) < 0 := by
  have h1 : ε * b ≤ ε * B := by
    have := le_abs_self b
    nlinarith
  exact mul_neg_of_pos_of_neg hε (by linarith)

/-- A uniform bound for `|u + w cos θ|`. -/
@[tmio T, powerlib_foundation] private theorem abs_add_mul_cos_le (u w θ : ℝ) :
    |u + w * Real.cos θ| ≤ |u| + |w| := by
  have hc := Real.abs_cos_le_one θ
  calc |u + w * Real.cos θ| ≤ |u| + |w * Real.cos θ| := abs_add_le _ _
    _ ≤ |u| + |w| := by
      rw [abs_mul]
      nlinarith [abs_nonneg w]

/-- A negative Routh quantity `ε(a + εb)`, `a < 0`, uniformly bounded `b`, for small `ε > 0`. -/
@[tmio T, powerlib_foundation] private theorem exists_routh_neg {a : ℝ} (ha : a < 0) (u w : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ θ : ℝ,
      ε * (a + ε * (u + w * Real.cos θ)) < 0 := by
  refine ⟨-a / (|u| + |w| + 1), div_pos (by linarith) (by positivity), fun ε hε hlt θ => ?_⟩
  have hB : ε * (|u| + |w|) < -a := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [abs_nonneg u, abs_nonneg w]
  exact mul_neg_of_small hε hB (abs_add_mul_cos_le u w θ)

/-- A Routh quantity `ε(a + εc)` with `a < 0` places the machine in instability. -/
@[tmio TM, powerlib_domain] private theorem mem_den_unstable_of_routh (x : FluxDecay.Model)
    (h : routhQuantity x.p < 0) : x ∈ FluxDecay.family.den (.flow .unstable) :=
  (connection_proof% FluxDecay.mem_den_unstable x
    (Or.inr (Or.inr (by rw [← FluxDecay.routhQuantity_eq]; exact h))))

/-! ## The weak-coupling family -/

section WeakSec

variable (f : Weak)

/-- **Negative first-order damping of the weak-coupling family.** For `D̂ < 0` the pumped machine
(state `(Δδ, Δω, ΔE'_q)`, period `2π/(2ν)`) is Floquet unstable for all small `ε > 0`, for every
detuning, pump depth and field coupling: the first-order shift `λ₁ = −D̂/(4H) − jd̂ν`
(`FluxDecayParametric.Weak.shift_eq`) has positive real part
(`NegativeDamping.physical_unstable_damping`). -/
@[tmio M, powerlib_domain] theorem weak_floquetUnstable_of_damping (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hD : f.Dh < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν)) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω
  have hA0 : modalQ f.leftVec Weak.fieldVec * f.critMatrix * modalP f.rightVec Weak.fieldVec =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hl : f.fieldPole < 0 := by
    rw [Weak.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  have hq : ‖BlockAveraging.expS (!![f.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / (2 * f.ν))‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl
  have hs : 0 < (physLeft (modalQ f.leftVec Weak.fieldVec) ⬝ᵥ
      (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight (modalP f.rightVec Weak.fieldVec))).re := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', re_neg_ofReal_sub_ofReal_mul_I]
    have : f.Dh / (4 * f.H) < 0 := div_neg_of_neg_of_pos hD (by positivity)
    linarith
  have h := NegativeDamping.physical_unstable_damping (by positivity : (0 : ℝ) < 2 * f.ν) hPQ
    hQP _ hA0 f.shiftMatrix f.pumpMatrix 0 (CR := 0) one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) hs (BlockAveraging.spectralRadius_lt_one_of_norm _ hq)
  filter_upwards [h] with ε hε
  rw [show (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
  exact hε

/-- The Routh quantity of the frozen weak-coupling machine at `(ε, t)`. -/
@[tmio M, powerlib_domain] private theorem weak_frozen_routh (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (2 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2) * f.Dh +
      ε * ((f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
        2 * f.H * f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0)) +
        2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  rw [FluxDecay.routhQuantity_eq]
  simp only [Weak.machine, Weak.params, Weak.K1t]
  field_simp
  ring

end WeakSec

/-- **Negative first-order damping: the weak-coupling machine is unstable at every level.** For
`D̂ < 0` and all small `ε > 0` the pumped machine is unstable, and so are its unpumped
(averaged) machine `Synchronous.FluxDecay.weakUnpumped` and its frozen machines
`Synchronous.FluxDecay.weakModel` at every time (their Routh quantity is
`ε(2H(1 + ν²τ²)D̂ + O(ε)) < 0`, `Synchronous.FluxDecay.mem_den_unstable`): the oscillatory
small-signal instability is seen by every level, whatever the pump depth. -/
@[tmio TM, powerlib_domain] theorem weak_negDamping_mem_den_unstable (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh < 0) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      weakPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.weakUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow .unstable) ∧
        ∀ t : ℝ,
          FluxDecay.weakModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have ha : 2 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2) * f.Dh < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hD
  obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
    (weak_floquetUnstable_of_damping f hH hω.ne' hν hτ hD)
  obtain ⟨e2, he2, h2⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * f.K₃ * f.Td0 - 4 * f.H * f.Dh * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) ^ 2 +
      2 * f.H * f.ω₀ * f.K2h * f.K₃ ^ 2 * f.K4h * f.Td0) 0
  obtain ⟨e3, he3, h3⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh +
      2 * f.H * f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0))
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh)
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ⟨?_, ?_, fun t => ?_⟩⟩
  · have hu := h1 ε hε (lt_of_lt_of_le hlt (min_le_left _ _))
    refine (connection_proof% FluxDecayPumped.mem_den_unstable _ ?_)
    rw [show (weakPumped f hH hω hK hT hν ε).stateMatrix =
        fun t => (f.machine ε t).stateMatrix from
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.weakPumped_machine f hH hω hK hT hν ε t)]
    exact hu
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.params ε) < 0
    rw [FluxDecay.weak_routhQuantity f hω.ne']
    have := h2 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))) 0
    simpa using this
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.machine ε t) < 0
    rw [weak_frozen_routh f hω.ne']
    exact h3 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))) _

/-- **The weak-coupling machines at 2:1, decided for every nonzero first-order damping.** For
`D̂ ≠ 0` and all small `ε > 0` the pumped weak-coupling machine satisfies an attractive sentence
exactly when `D̂ > 0` and it lies strictly below the first-order threshold, or on it with
`fieldMixed ≥ 0` (`Synchronous.FluxDecayPumped.weak_mem_den_iff` for `D̂ > 0`,
`weak_floquetUnstable_of_damping` for `D̂ < 0`, at every pump depth). -/
@[tmio TM, powerlib_domain] theorem weak_mem_den_iff_of_ne (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (weakPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (0 < f.Dh ∧ (f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 < f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 ∨
          (f.Dh ^ 2 + 16 * f.H ^ 2 * f.dh ^ 2 * f.ν ^ 2 = f.H ^ 2 * f.ηh ^ 2 * f.ν ^ 2 ∧
            0 ≤ f.fieldMixed))))) := by
  unfold powerlib.TMIO.Statement
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
    obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
      (weak_floquetUnstable_of_damping f hH hω.ne' hν hτ hneg)
    refine ⟨e1, he1, fun ε hε hlt => iff_of_false ?_ (fun h => absurd h.1 (not_lt.2 hneg.le))⟩
    have hu := h1 ε hε hlt
    have e : (weakPumped f hH hω hK hT hν ε).stateMatrix = fun t => (f.machine ε t).stateMatrix :=
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.weakPumped_machine f hH hω hK hT hν ε t)
    have hu' : Periodic.FloquetUnstable (weakPumped f hH hω hK hT hν ε).stateMatrix
        (weakPumped f hH hω hK hT hν ε).period := by rw [e]; exact hu
    exact (connection_proof% Periodic.floquet_not_mem_den_of_floquetUnstable
      (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hu' hP)
  · obtain ⟨e1, he1, h1⟩ := FluxDecayPumped.weak_mem_den_iff f hH hω hK hT hν hpos hP
    exact ⟨e1, he1, fun ε hε hlt => (h1 ε hε hlt).trans (and_iff_right hpos).symm⟩

/-! ## The driven-field family -/

section DrivenSec

variable (f : Driven)

/-- **Negative first-order damping of the driven-field family.** For `s' < 0`
(`FluxDecayParametric.Driven.sD`: the mechanical damping and the flux-decay damping torque at the
oscillation frequency) the pumped machine is Floquet unstable for all small `ε > 0`, for every
detuning and pump depth (`NegativeDamping.physical_unstable_damping`,
`FluxDecayParametric.Driven.shift_eq`). -/
@[tmio M, powerlib_domain] theorem driven_floquetUnstable_of_damping (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν)) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω hτ
  have hA0 : modalQ f.leftVec f.fieldLeft * f.critMatrix * modalP f.rightVec Weak.fieldVec =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hl : f.fieldPole < 0 := by
    rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  have hq : ‖BlockAveraging.expS (!![f.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / (2 * f.ν))‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl
  have hs' : 0 < (physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ
      (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight (modalP f.rightVec Weak.fieldVec))).re := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', re_neg_ofReal_sub_ofReal_mul_I]
    linarith
  have h := NegativeDamping.physical_unstable_damping (by positivity : (0 : ℝ) < 2 * f.ν) hPQ
    hQP _ hA0 f.shiftMatrix f.pumpMatrix 0 (CR := 0) one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) hs' (BlockAveraging.spectralRadius_lt_one_of_norm _ hq)
  filter_upwards [h] with ε hε
  rw [show (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
  exact hε

/-- The Routh quantity of the frozen driven-field machine at `(ε, t)`. -/
@[tmio M, powerlib_domain] private theorem driven_frozen_routh (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (8 * f.H ^ 2 * f.mden * f.sD +
      ε * ((f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh) +
        2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  rw [FluxDecay.routhQuantity_eq]
  simp only [Driven.machine, Driven.params, Driven.sD, Driven.mden, Driven.tau]
  field_simp
  ring

end DrivenSec

/-- **Negative first-order damping: the driven-field machine is unstable at every level.** For
`s' < 0` and all small `ε > 0` the pumped machine, its unpumped (averaged) machine
`Synchronous.FluxDecay.drivenUnpumped` and its frozen machines `Synchronous.FluxDecay.drivenModel`
at every time are unstable (Routh quantity `ε(8H²(1 + ν²τ²)s' + O(ε)) < 0`). -/
@[tmio TM, powerlib_domain] theorem driven_negDamping_mem_den_unstable (f : Driven)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : f.sD < 0) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.drivenUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow .unstable) ∧
        ∀ t : ℝ,
          FluxDecay.drivenModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hm : 0 < 8 * f.H ^ 2 * f.mden := by
    have : 0 < f.mden := by unfold Driven.mden; positivity
    positivity
  have ha : 8 * f.H ^ 2 * f.mden * f.sD < 0 := mul_neg_of_pos_of_neg hm hs
  obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
    (driven_floquetUnstable_of_damping f hH hω.ne' hν hτ hs)
  obtain ⟨e2, he2, h2⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * f.K₃ * f.Td0 - 4 * f.H * f.Dh * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) ^ 2) 0
  obtain ⟨e3, he3, h3⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh)
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh)
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ⟨?_, ?_, fun t => ?_⟩⟩
  · have hu := h1 ε hε (lt_of_lt_of_le hlt (min_le_left _ _))
    refine (connection_proof% FluxDecayPumped.mem_den_unstable _ ?_)
    rw [show (drivenPumped f hH hω hK hT hν ε).stateMatrix =
        fun t => (f.machine ε t).stateMatrix from
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t)]
    exact hu
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.params ε) < 0
    rw [FluxDecay.driven_routhQuantity f hω.ne']
    have := h2 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))) 0
    simpa using this
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.machine ε t) < 0
    rw [driven_frozen_routh f hω.ne']
    exact h3 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))) _

/-- **The driven-field machines at 2:1, decided for every nonzero first-order damping.** For
`s' ≠ 0`, away from the doubly degenerate point, and all small `ε > 0`, the pumped driven-field
machine satisfies an attractive sentence exactly when `s' > 0` and it lies on the stable side of
the threshold of `Synchronous.FluxDecayPumped.driven_mem_den_iff` (`s' < 0`:
`driven_floquetUnstable_of_damping`, at every pump depth). -/
@[tmio TM, powerlib_domain] theorem driven_mem_den_iff_of_ne (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD ≠ 0)
    (hnd : 0 < f.sD → f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 ≠ 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (0 < f.sD ∧ ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)))))))) := by
  unfold powerlib.TMIO.Statement
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
    obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
      (driven_floquetUnstable_of_damping f hH hω.ne' hν hτ hneg)
    refine ⟨e1, he1, fun ε hε hlt => iff_of_false ?_ (fun h => absurd h.1 (not_lt.2 hneg.le))⟩
    have hu := h1 ε hε hlt
    have e : (drivenPumped f hH hω hK hT hν ε).stateMatrix =
        fun t => (f.machine ε t).stateMatrix :=
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t)
    have hu' : Periodic.FloquetUnstable (drivenPumped f hH hω hK hT hν ε).stateMatrix
        (drivenPumped f hH hω hK hT hν ε).period := by rw [e]; exact hu
    exact (connection_proof% Periodic.floquet_not_mem_den_of_floquetUnstable
      (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hu' hP)
  · obtain ⟨e1, he1, h1⟩ := FluxDecayPumped.driven_mem_den_iff f hH hω hK hT hν hpos (hnd hpos) hP
    exact ⟨e1, he1, fun ε hε hlt => (h1 ε hε hlt).trans (and_iff_right hpos).symm⟩

/-! ## The converse family -/

section ConverseSec

variable (f : Converse)

/-- **Negative first-order damping of the converse family.** For `s' < 0`
(`FluxDecayConverse.Converse.sD`) the pumped machine is Floquet unstable for all small `ε > 0`,
for every detuning and pump depth (`NegativeDamping.physical_unstable_damping`,
`FluxDecayConverse.Converse.shift_eq`). -/
@[tmio M, powerlib_domain] theorem converse_floquetUnstable_of_damping (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (fun t => (f.machine ε t).stateMatrix)
      (2 * Real.pi / (2 * f.ν)) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω hH.ne' hτ
  have hA0 : modalQ f.leftVec Weak.fieldVec * f.critMatrix * modalP f.rightVec f.fieldRight =
      fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hl : f.fieldPole < 0 := by
    rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  have hq : ‖BlockAveraging.expS (!![f.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / (2 * f.ν))‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl
  have hs' : 0 < (physLeft (modalQ f.leftVec Weak.fieldVec) ⬝ᵥ
      (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight (modalP f.rightVec f.fieldRight))).re := by
    rw [hL, hR, f.shift_eq hν.ne' hω hH.ne' hτ, re_neg_ofReal_sub_ofReal_mul_I]
    linarith
  have h := NegativeDamping.physical_unstable_damping (by positivity : (0 : ℝ) < 2 * f.ν) hPQ
    hQP _ hA0 f.shiftMatrix f.pumpMatrix 0 (CR := 0) one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) hs' (BlockAveraging.spectralRadius_lt_one_of_norm _ hq)
  filter_upwards [h] with ε hε
  rw [show (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε from
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t]
  exact hε

/-- The Routh quantity of the frozen converse machine at `(ε, t)`. -/
@[tmio M, powerlib_domain] private theorem converse_frozen_routh (hω : f.ω₀ ≠ 0) (ε t : ℝ) :
    routhQuantity (f.machine ε t) = ε * (8 * f.H ^ 2 * f.mden * f.sD +
      ε * ((f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh) +
        2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh * Real.cos (2 * f.ν * t))) := by
  have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
  rw [FluxDecay.routhQuantity_eq]
  simp only [Converse.machine, Converse.params, Converse.sD, Converse.mden, Converse.tau]
  field_simp
  ring

end ConverseSec

/-- **Negative first-order damping: the converse machine is unstable at every level.** For
`s' < 0` and all small `ε > 0` the pumped machine, its unpumped (averaged) machine
`Synchronous.FluxDecay.converseUnpumped` and its frozen machines
`Synchronous.FluxDecay.converseModel` at every time are unstable. -/
@[tmio TM, powerlib_domain] theorem converse_negDamping_mem_den_unstable (f : Converse)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : f.sD < 0) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable) ∧
        FluxDecay.converseUnpumped f hH hω hK hT ε ∈ FluxDecay.family.den (.flow .unstable) ∧
        ∀ t : ℝ,
          FluxDecay.converseModel f hH hω hK hT ε t ∈ FluxDecay.family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  have hm : 0 < 8 * f.H ^ 2 * f.mden := by
    have : 0 < f.mden := by unfold Converse.mden; positivity
    positivity
  have ha : 8 * f.H ^ 2 * f.mden * f.sD < 0 := mul_neg_of_pos_of_neg hm hs
  obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
    (converse_floquetUnstable_of_damping f hH hω.ne' hν hτ hs)
  obtain ⟨e2, he2, h2⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * f.K₃ * f.Td0 - 4 * f.H * f.Dh * f.ν ^ 2 * f.dh * (f.K₃ * f.Td0) ^ 2) 0
  obtain ⟨e3, he3, h3⟩ := exists_routh_neg ha
    (f.Dh ^ 2 * (f.K₃ * f.Td0) - 4 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.dh)
    (2 * f.H * f.Dh * f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 * f.ηh)
  refine ⟨min e1 (min e2 e3), lt_min he1 (lt_min he2 he3), fun ε hε hlt => ⟨?_, ?_, fun t => ?_⟩⟩
  · have hu := h1 ε hε (lt_of_lt_of_le hlt (min_le_left _ _))
    refine (connection_proof% FluxDecayPumped.mem_den_unstable _ ?_)
    rw [show (conversePumped f hH hω hK hT hν ε).stateMatrix =
        fun t => (f.machine ε t).stateMatrix from
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)]
    exact hu
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.params ε) < 0
    rw [FluxDecay.converse_routhQuantity f hω.ne']
    have := h2 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))) 0
    simpa using this
  · refine mem_den_unstable_of_routh _ ?_
    change routhQuantity (f.machine ε t) < 0
    rw [converse_frozen_routh f hω.ne']
    exact h3 ε hε (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))) _

/-- **The converse machines at 2:1, decided for every nonzero first-order damping.** For
`s' ≠ 0`, away from the doubly degenerate point, and all small `ε > 0`, the pumped converse
machine satisfies an attractive sentence exactly when `s' > 0` and it lies on the stable side of
the threshold of `Synchronous.FluxDecayPumped.converse_mem_den_iff` (`s' < 0`:
`converse_floquetUnstable_of_damping`). -/
@[tmio TM, powerlib_domain] theorem converse_mem_den_iff_of_ne (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD ≠ 0)
    (hnd : 0 < f.sD → f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 → f.dD = 0 →
      48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 ≠ 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (0 < f.sD ∧ ((f.ηh * f.ν) ^ 2 / 16 < f.sD ^ 2 + f.dD ^ 2 ∨
          (f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16 ∧ (f.dD < 0 ∨ (f.dD = 0 ∧
            48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 <
              7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)))))))) := by
  unfold powerlib.TMIO.Statement
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
    obtain ⟨e1, he1, h1⟩ := exists_forall_of_eventually_nhdsGT_zero
      (converse_floquetUnstable_of_damping f hH hω.ne' hν hτ hneg)
    refine ⟨e1, he1, fun ε hε hlt => iff_of_false ?_ (fun h => absurd h.1 (not_lt.2 hneg.le))⟩
    have hu := h1 ε hε hlt
    have e : (conversePumped f hH hω hK hT hν ε).stateMatrix =
        fun t => (f.machine ε t).stateMatrix :=
      funext fun t => congrArg Params.stateMatrix
        (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)
    have hu' : Periodic.FloquetUnstable (conversePumped f hH hω hK hT hν ε).stateMatrix
        (conversePumped f hH hω hK hT hν ε).period := by rw [e]; exact hu
    exact (connection_proof% Periodic.floquet_not_mem_den_of_floquetUnstable
      (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hu' hP)
  · obtain ⟨e1, he1, h1⟩ :=
      FluxDecayPumped.converse_mem_den_iff f hH hω hK hT hν hpos (hnd hpos) hP
    exact ⟨e1, he1, fun ε hε hlt => (h1 ε hε hlt).trans (and_iff_right hpos).symm⟩

/-! ## The free rotor: instability without a multiplier outside the unit circle -/

/-- `e^{τN} = I + τN` for a `3 × 3` matrix with `N² = 0`. -/
@[tmio T, powerlib_foundation] private theorem exp_smul_of_mul_self_eq_zero
    {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N * N = 0) (τ : ℝ) :
    NormedSpace.exp (τ • N) = 1 + τ • N := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (τ • N)]
  have hz : ∀ b ∉ Finset.range 2, ((b.factorial : ℝ)⁻¹) • (τ • N) ^ b = 0 := by
    intro b hb
    have h2 : 2 ≤ b := by simp at hb; omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, sq, smul_mul_smul_comm, hN, smul_zero, zero_mul, smul_zero]
  rw [tsum_eq_sum hz]
  simp [Finset.sum_range_succ]

/-- The flow of the free rotor with a decaying field: `e^{τA} = [[1, τ, 0], [0, 1, 0],
[0, 0, e^{−τ}]]` for `A = [[0, 1, 0], [0, 0, 0], [0, 0, −1]]`. -/
@[tmio T, powerlib_foundation] private theorem exp_smul_rotor (τ : ℝ) :
    NormedSpace.exp (τ • (!![0, 1, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ)) =
      !![1, τ, 0; 0, 1, 0; 0, 0, Real.exp (-τ)] := by
  set N : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  set D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, -1]
  have hsplit : (!![0, 1, 0; 0, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) = N + D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, D]
  have hNN : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_three]
  have hc : Commute (τ • N) (τ • D) := by
    refine (Commute.smul_left ?_ τ).smul_right τ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, D, Matrix.mul_apply, Fin.sum_univ_three]
  have hD : NormedSpace.exp (τ • D) = diagonal ![1, 1, Real.exp (-τ)] := by
    have e : τ • D = diagonal (fun i => τ * ![0, 0, -1] i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    rw [e, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
    fin_cases i <;> simp [← Real.exp_eq_exp_ℝ]
  rw [hsplit, smul_add, Matrix.exp_add_of_commute _ _ hc, exp_smul_of_mul_self_eq_zero hNN, hD]
  ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_three]

/-- A `3 × 3` Jordan block at `1` with a stable third mode: `M = [[1, τ, 0], [0, 1, 0],
[0, 0, c]]`, `τ ≠ 0`, `|c| ≤ 1`, has every eigenvalue in the closed unit disk, the eigenvalue `1`,
and the vector `e₂` with `(M − 1)² e₂ = 0 ≠ (M − 1) e₂`. -/
@[tmio T, powerlib_foundation] private theorem jordan_spectrum {τ c : ℝ} (hτ : τ ≠ 0)
    (hc : |c| ≤ 1) :
    (∀ μ ∈ spectrum ℂ ((!![1, τ, 0; 0, 1, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map
        (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (1 : ℂ) ∈ spectrum ℂ ((!![1, τ, 0; 0, 1, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map
        (algebraMap ℝ ℂ)) ∧
      (((!![1, τ, 0; 0, 1, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) -
          (1 : ℂ) • 1) ^ 2 *ᵥ ![0, 1, 0] = 0) ∧
      (((!![1, τ, 0; 0, 1, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) -
          (1 : ℂ) • 1) *ᵥ ![0, 1, 0] ≠ 0) := by
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    (!![1, τ, 0; 0, 1, 0; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) with hM
  have hMv : ∀ v : Fin 3 → ℂ, M *ᵥ v = ![v 0 + τ * v 1, v 1, c * v 2] := by
    intro v; funext i; fin_cases i <;>
      simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1v : (M - (1 : ℂ) • 1) *ᵥ ![0, 1, 0] = ![(τ : ℂ), 0, 0] := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv]
    funext i; fin_cases i <;> simp
  have h2v : (M - (1 : ℂ) • 1) *ᵥ ![(τ : ℂ), 0, 0] = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv]
    funext i; fin_cases i <;> simp
  refine ⟨fun μ hμ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, hMvμ⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
    rw [hMv] at hMvμ
    have e0 := congrFun hMvμ 0
    have e1 := congrFun hMvμ 1
    have e2 := congrFun hMvμ 2
    simp at e0 e1 e2
    by_cases hμ1 : μ = 1
    · rw [hμ1, norm_one]
    · have hv1 : v 1 = 0 := by
        have : (μ - 1) * v 1 = 0 := by linear_combination -e1
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hμ1)
      have hv0 : v 0 = 0 := by
        rw [hv1, mul_zero, add_zero] at e0
        have : (μ - 1) * v 0 = 0 := by linear_combination -e0
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hμ1)
      have hv2 : v 2 ≠ 0 := by
        intro h2; apply hv; funext i; fin_cases i <;> simp [hv0, hv1, h2]
      have hμc : μ = c := by
        rcases e2 with h | h
        exacts [h.symm, absurd h hv2]
      rw [hμc, Complex.norm_real, Real.norm_eq_abs]
      exact hc
  · refine LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨![1, 0, 0], ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · rw [hMv]; funext i; fin_cases i <;> simp
  · rw [sq, ← Matrix.mulVec_mulVec, h1v, h2v]
  · rw [h1v]; intro h; have := congrFun h 0; simp at this; exact hτ this

/-- **Instability is not translated exactly.** Its translation, a Floquet multiplier outside the
unit circle, misses the members with a defective multiplier on it: the free rotor without pump
(`K₁ = K₂ = K₄ = D = 0`, `κ = 0`, `H = ω₀ = K₃ = T'_{d0} = 1`, `Ω = 1`) has the monodromy matrix
`e^{2πA} = [[1, 2π, 0], [0, 1, 0], [0, 0, e^{−2π}]]` — a Jordan block at the multiplier `1` (the
angle drifts as `Δδ(t) = Δδ(0) + tΔω(0)`) — and every multiplier in the closed unit disk; it is
unstable (`Periodic.floquet_den_unstable`) without meeting the instability requirement
(`Periodic.floquet_not_exact_unstable`). -/
@[tmio TM, powerlib_domain] theorem not_exact_unstable :
    connection% (¬ family.Exact (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  set x : FluxDecayPumped.Model :=
    ⟨⟨0, 0, 1, 0, 1, 0, 1, 1⟩, 0, 1, one_pos, one_pos, one_pos, one_pos, one_pos⟩ with hx
  have hA : x.stateMatrix = fun _ => !![0, 1, 0; 0, 0, 0; 0, 0, -1] := by
    rw [x.stateMatrix_of_unpumped rfl]
    funext t; ext i j; fin_cases i <;> fin_cases j <;> simp [hx, Params.stateMatrix]
  have hT : x.period = 2 * Real.pi := by simp [hx, FluxDecayPumped.Model.period]
  have hM : Periodic.monodromy x.stateMatrix x.period 0 =
      !![1, 2 * Real.pi, 0; 0, 1, 0; 0, 0, Real.exp (-(2 * Real.pi))] := by
    rw [hA, hT, Periodic.monodromy_const _ (by positivity), exp_smul_rotor]
  have hc : |Real.exp (-(2 * Real.pi))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [Real.pi_pos]
  obtain ⟨hd, h1, h2, h3⟩ := jordan_spectrum (by positivity : (2 * Real.pi) ≠ 0) hc
  rw [← hM] at hd h1 h2 h3
  exact (connection_proof% Periodic.floquet_not_exact_unstable
    (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) (x := x) hd h1
    norm_one h2 h3)

/-! ## The first-order boundary at every order: the doubly degenerate points -/

/-- The Taylor coefficients `κₖ` of the critical exponent of the modal core of the driven-field
machine (`BlockAllOrders.frameKappa` of `fullN 0 0 2ν (λ₃) (Q A₁ P) (Q A₀' P) 0`, `λ₃ = −1/τ`,
with the modal coordinates of `FluxDecayParametric.Driven.modal`). -/
def drivenKappaCoeff (f : Driven) (k : ℕ) : ℝ :=
  BlockAllOrders.frameKappa (BlockAveraging.Fzc 0 0 (2 * f.ν) (2 * Real.pi / (2 * f.ν))
      !![f.fieldPole]
      ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec))
    (2 * Real.pi / (2 * f.ν)) (BlockAveraging.expS !![f.fieldPole] (2 * Real.pi / (2 * f.ν))) k

/-- The Taylor coefficients `κₖ` of the critical exponent of the modal core of the converse
machine (`FluxDecayConverse.Converse.modal`). -/
def converseKappaCoeff (f : Converse) (k : ℕ) : ℝ :=
  BlockAllOrders.frameKappa (BlockAveraging.Fzc 0 0 (2 * f.ν) (2 * Real.pi / (2 * f.ν))
      !![f.fieldPole]
      ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight))
    (2 * Real.pi / (2 * f.ν)) (BlockAveraging.expS !![f.fieldPole] (2 * Real.pi / (2 * f.ν))) k

section DrivenBoundary

variable (f : Driven)

/-- The modal data of the driven-field machine on its first-order boundary: the hypotheses of
`CoreAllOrders.physical_all_orders`. -/
@[tmio M, powerlib_domain] private theorem driven_boundary_data (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    modalQ f.leftVec f.fieldLeft * modalP f.rightVec Weak.fieldVec = 1 ∧
      modalP f.rightVec Weak.fieldVec * modalQ f.leftVec f.fieldLeft = 1 ∧
      modalQ f.leftVec f.fieldLeft * f.critMatrix * modalP f.rightVec Weak.fieldVec =
        fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] ∧
      (physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP f.rightVec Weak.fieldVec))).re < 0 ∧
      ‖physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
          physRight (modalP f.rightVec Weak.fieldVec))‖ =
        ‖physLeft (modalQ f.leftVec f.fieldLeft) ⬝ᵥ
          (f.pumpMatrix *ᵥ star (physRight (modalP f.rightVec Weak.fieldVec))) / 2‖ ∧
      spectralRadius ℂ ((BlockAveraging.expS (!![f.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
        (2 * Real.pi / (2 * f.ν))).map (algebraMap ℝ ℂ)) < 1 := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω hτ
  have hl : f.fieldPole < 0 := by
    rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  refine ⟨hQP, hPQ, by rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero], ?_, ?_,
    ThreeStateThirdOrder.rho_one hν hl⟩
  · rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', re_neg_ofReal_sub_ofReal_mul_I]; linarith
  · rw [hL, hR, f.shift_eq hν.ne' hω hH.ne', f.pump_eq hν.ne' hω]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_neg_ofReal_sub_ofReal_mul_I_sq, norm_ofReal_mul_I_div_two_sq, hb]
    ring

/-- **The driven-field machine on its first-order boundary, at every order.** On the boundary
`s'² + d'² = (η̂ν)²/16` with `s' > 0`, let `κₖ` be the first nonvanishing coefficient of the
critical exponent of the machine's modal core (`drivenKappaCoeff`): `κₖ < 0` puts every Floquet
multiplier inside the unit circle and `κₖ > 0` gives Floquet instability, for all small `ε > 0`;
if every `κₖ` vanishes, the monodromy matrix has a power-bounded spectrum with the multiplier
`−1` (`CoreAllOrders.physical_all_orders`, `FlatBranch.physical_flat_powerBounded`). -/
@[tmio M, powerlib_domain] theorem driven_boundary_all_orders (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    (∀ k : ℕ, (∀ j < k, drivenKappaCoeff f j = 0) →
      (drivenKappaCoeff f k < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) ∧
      (0 < drivenKappaCoeff f k → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)))) ∧
    ((∀ k : ℕ, drivenKappaCoeff f k = 0) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.PowerBoundedSpectrum (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
        (2 * Real.pi / (2 * f.ν)) 0) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
        (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ))) := by
  obtain ⟨hQP, hPQ, hA0, hs', hb', hρ⟩ := driven_boundary_data f hH hω hν hτ hs hb
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  simp only [hfun]
  refine ⟨fun k hk => ?_, fun hflat => ?_⟩
  · exact CoreAllOrders.physical_all_orders (by positivity) hPQ hQP _ hA0 f.shiftMatrix
      f.pumpMatrix hs' hb' hρ hk
  · exact FlatBranch.physical_flat_powerBounded (by positivity) hPQ hQP _ hA0 f.shiftMatrix
      f.pumpMatrix hs' hb' hρ hflat

/-- **The doubly degenerate point of the driven-field family: the first three coefficients
vanish.** On the first-order boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`
(`κ = FluxDecayThirdOrder.drivenKappa`), the coefficients `κ₀`, `κ₁ = −T secondM/s'` and
`κ₂ = −T thirdK/(2s')` of the modal core vanish (`CoreAllOrders.core_kappa_low`,
`BlockCoreClosedForm.sameRow_blockMixed`, `FluxDecayThirdOrder.driven_thirdOrder_boundary`): the
verdict is the first nonvanishing `κₖ` with `k ≥ 3`. -/
@[tmio M, powerlib_domain] theorem driven_doublyDegenerate_kappa (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) :
    drivenKappaCoeff f 0 = 0 ∧ drivenKappaCoeff f 1 = 0 ∧ drivenKappaCoeff f 2 = 0 := by
  obtain ⟨-, -, -, hs', hb', hρ⟩ := driven_boundary_data f hH hω hν hτ hs hb
  obtain ⟨hs'', hb''⟩ := CoreAllOrders.modal_boundary f.shiftMatrix f.pumpMatrix hs' hb'
  have hω2 : (0 : ℝ) < 2 * f.ν := by positivity
  obtain ⟨k0, k1, k2⟩ := CoreAllOrders.core_kappa_low hω2 _ _ _ hρ hs'' hb''
  rw [add_fromBlocks_slowFlow_zero] at k1 k2
  have hmB : modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec =
      srB f.sD f.coupB f.coupRho := by
    rw [f.modalB_eq hν.ne' hω hH.ne', hd, srB]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hmA : (modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ) = srA (f.ηh * f.ν) f.coupRho := by
    rw [f.modalA_eq hν.ne' hω]; rfl
  have hm : secondM (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)) = 0 := by
    have h := ThirdOrderIdentification.blockMixed_eq_secondM (s := 0) (d := 0) hω2
      !![f.fieldPole] ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec) hρ
    rw [add_fromBlocks_slowFlow_zero, f.modalB_eq hν.ne' hω hH.ne', f.modalA_eq hν.ne' hω,
      BlockCoreClosedForm.sameRow_blockMixed _ _ _ _ _ _ _ hν, hd] at h
    rw [f.modalB_eq hν.ne' hω hH.ne', f.modalA_eq hν.ne' hω, hd]
    have hz : (0 : ℝ) * (f.sD ^ 2 + 0 ^ 2 - 3 * (f.ηh * f.ν) ^ 2 / 32) / f.ν -
        2 * f.coupB * f.coupRho * f.fieldPole * (f.sD ^ 2 + 0 ^ 2 - (f.ηh * f.ν) ^ 2 / 16) /
          (f.fieldPole ^ 2 + f.ν ^ 2) = 0 := by
      rw [hd] at hb
      have : f.sD ^ 2 + 0 ^ 2 - (f.ηh * f.ν) ^ 2 / 16 = 0 := by linarith
      rw [this]; ring
    rw [hz] at h
    linarith
  have hK : thirdK (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)) = 0 := by
    rw [hmA, hmB, (FluxDecayThirdOrder.driven_thirdOrder_boundary f hH hω hν hτ hs hb hd).1, hk,
      sub_self, mul_zero, zero_div]
  exact ⟨k0, by rw [drivenKappaCoeff, k1, hm]; simp, by rw [drivenKappaCoeff, k2 hm, hK]; simp⟩

end DrivenBoundary

section ConverseBoundary

variable (f : Converse)

/-- The modal data of the converse machine on its first-order boundary: the hypotheses of
`CoreAllOrders.physical_all_orders`. -/
@[tmio M, powerlib_domain] private theorem converse_boundary_data (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    modalQ f.leftVec Weak.fieldVec * modalP f.rightVec f.fieldRight = 1 ∧
      modalP f.rightVec f.fieldRight * modalQ f.leftVec Weak.fieldVec = 1 ∧
      modalQ f.leftVec Weak.fieldVec * f.critMatrix * modalP f.rightVec f.fieldRight =
        fromBlocks (complexSymm 0 (2 * f.ν / 2)) 0 0 !![f.fieldPole] ∧
      (physLeft (modalQ f.leftVec Weak.fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
        physRight (modalP f.rightVec f.fieldRight))).re < 0 ∧
      ‖physLeft (modalQ f.leftVec Weak.fieldVec) ⬝ᵥ (f.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
          physRight (modalP f.rightVec f.fieldRight))‖ =
        ‖physLeft (modalQ f.leftVec Weak.fieldVec) ⬝ᵥ
          (f.pumpMatrix *ᵥ star (physRight (modalP f.rightVec f.fieldRight))) / 2‖ ∧
      spectralRadius ℂ ((BlockAveraging.expS (!![f.fieldPole] : Matrix (Fin 1) (Fin 1) ℝ)
        (2 * Real.pi / (2 * f.ν))).map (algebraMap ℝ ℂ)) < 1 := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := f.modal hν.ne' hω hH.ne' hτ
  have hl : f.fieldPole < 0 := by
    rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  refine ⟨hQP, hPQ, by rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero], ?_, ?_,
    ThreeStateThirdOrder.rho_one hν hl⟩
  · rw [hL, hR, f.shift_eq hν.ne' hω hH.ne' hτ, re_neg_ofReal_sub_ofReal_mul_I]; linarith
  · rw [hL, hR, f.shift_eq hν.ne' hω hH.ne' hτ, f.pump_eq hν.ne' hω]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_neg_ofReal_sub_ofReal_mul_I_sq, norm_ofReal_mul_I_div_two_sq, hb]
    ring

/-- **The converse machine on its first-order boundary, at every order.** On the boundary
`s'² + d'² = (η̂ν)²/16` with `s' > 0`, the first nonvanishing coefficient `κₖ` of the critical
exponent of the machine's modal core (`converseKappaCoeff`) decides: `κₖ < 0` every Floquet
multiplier inside the unit circle, `κₖ > 0` Floquet instability, for all small `ε > 0`; if every
`κₖ` vanishes, the monodromy matrix has a power-bounded spectrum with the multiplier `−1`. -/
@[tmio M, powerlib_domain] theorem converse_boundary_all_orders (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) :
    (∀ k : ℕ, (∀ j < k, converseKappaCoeff f j = 0) →
      (converseKappaCoeff f k < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) ∧
      (0 < converseKappaCoeff f k → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)))) ∧
    ((∀ k : ℕ, converseKappaCoeff f k = 0) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.PowerBoundedSpectrum (Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
        (2 * Real.pi / (2 * f.ν)) 0) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => (f.machine ε t).stateMatrix)
        (2 * Real.pi / (2 * f.ν)) 0).map (algebraMap ℝ ℂ))) := by
  obtain ⟨hQP, hPQ, hA0, hs', hb', hρ⟩ := converse_boundary_data f hH hω hν hτ hs hb
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  simp only [hfun]
  refine ⟨fun k hk => ?_, fun hflat => ?_⟩
  · exact CoreAllOrders.physical_all_orders (by positivity) hPQ hQP _ hA0 f.shiftMatrix
      f.pumpMatrix hs' hb' hρ hk
  · exact FlatBranch.physical_flat_powerBounded (by positivity) hPQ hQP _ hA0 f.shiftMatrix
      f.pumpMatrix hs' hb' hρ hflat

/-- **The doubly degenerate point of the converse family: the first three coefficients vanish.**
On the first-order boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`
(`κ = FluxDecayConverse.Converse.coupK`), the coefficients `κ₀`, `κ₁` and `κ₂` of the modal core
vanish (`CoreAllOrders.core_kappa_low`, `FluxDecayConverse.Converse.blockMixed_eq`,
`FluxDecayThirdOrder.converse_thirdOrder_boundary`): the verdict is the first nonvanishing `κₖ`
with `k ≥ 3`. -/
@[tmio M, powerlib_domain] theorem converse_doublyDegenerate_kappa (hH : 0 < f.H)
    (hω : f.ω₀ ≠ 0) (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2)) :
    converseKappaCoeff f 0 = 0 ∧ converseKappaCoeff f 1 = 0 ∧ converseKappaCoeff f 2 = 0 := by
  obtain ⟨-, -, -, hs', hb', hρ⟩ := converse_boundary_data f hH hω hν hτ hs hb
  obtain ⟨hs'', hb''⟩ := CoreAllOrders.modal_boundary f.shiftMatrix f.pumpMatrix hs' hb'
  have hω2 : (0 : ℝ) < 2 * f.ν := by positivity
  obtain ⟨k0, k1, k2⟩ := CoreAllOrders.core_kappa_low hω2 _ _ _ hρ hs'' hb''
  rw [add_fromBlocks_slowFlow_zero] at k1 k2
  have hmB : modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight =
      cvB (-(2 * f.coupK * f.tau)) (-(f.Dh / (2 * f.H)))
        (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
        (f.ω₀ * f.K₂ * f.tau * (f.sD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
        (-(f.K4h / f.Td0)) (2 * f.coupK * f.tau) := by
    rw [f.modalB_eq hν.ne' hω hH.ne' hτ, hd, cvB]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hmA : (modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ) = cvA (f.ηh * f.ν) f.fieldAngle := by
    rw [f.modalA_eq hν.ne' hω]; rfl
  have hm : secondM (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)) = 0 := by
    have h := ThirdOrderIdentification.blockMixed_eq_secondM (s := 0) (d := 0) hω2
      !![f.fieldPole] ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight) hρ
    rw [add_fromBlocks_slowFlow_zero, f.blockMixed_eq hν hω hH.ne' hτ, hd] at h
    have hz : (0 : ℝ) * (f.sD ^ 2 + 0 ^ 2 - 3 * (f.ηh * f.ν) ^ 2 / 32) / f.ν +
        f.ω₀ * f.K₂ * f.K₃ * f.K4h * f.tau ^ 2 * (f.sD ^ 2 + 0 ^ 2 - (f.ηh * f.ν) ^ 2 / 16) /
          (f.H * f.mden ^ 2) = 0 := by
      rw [hd] at hb
      have : f.sD ^ 2 + 0 ^ 2 - (f.ηh * f.ν) ^ 2 / 16 = 0 := by linarith
      rw [this]; ring
    rw [hz] at h
    linarith
  have hK : thirdK (coreData (2 * f.ν) !![f.fieldPole]
      ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
        (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
      (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)) = 0 := by
    rw [hmA, hmB, (FluxDecayThirdOrder.converse_thirdOrder_boundary f hH hω hν hτ hs hb hd).1,
      hk, sub_self, mul_zero, zero_div]
  exact ⟨k0, by rw [converseKappaCoeff, k1, hm]; simp, by rw [converseKappaCoeff, k2 hm, hK]; simp⟩

end ConverseBoundary

/-! ## The boundary verdicts as sentences -/

/-- A member whose periodic state matrix is `B` with period `τ` satisfies an attractive sentence
exactly when the monodromy of `B` over `τ` is Schur stable. -/
@[tmio TM, powerlib_domain] private theorem pumped_mem_den_iff_of_stateMatrix
    {x : FluxDecayPumped.Model} {B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ}
    (hB : ∀ t, x.stateMatrix t = B t) (hτ : x.period = τ) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    x ∈ family.den (.flow P) ↔ LTI.SchurStable (Periodic.monodromy B τ 0) := by
  rw [(connection_proof% FluxDecayPumped.den_attractive hP)]
  change LTI.SchurStable (Periodic.monodromy x.stateMatrix x.period 0) ↔ _
  rw [show x.stateMatrix = B from funext hB, hτ]

/-- A member whose periodic state matrix `B` has a Floquet multiplier outside the unit circle is
unstable and satisfies no attractive sentence. -/
@[tmio TM, powerlib_domain] private theorem pumped_unstable_of_stateMatrix
    {x : FluxDecayPumped.Model} {B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ}
    (hB : ∀ t, x.stateMatrix t = B t) (hτ : x.period = τ) (h : Periodic.FloquetUnstable B τ) :
    x ∈ family.den (.flow .unstable) ∧
      ∀ {P : Flow.Property}, (P.Attractive ∨ P = .contractive) → x ∉ family.den (.flow P) := by
  have h' : Periodic.FloquetUnstable x.stateMatrix x.period := by
    rw [show x.stateMatrix = B from funext hB, hτ]; exact h
  refine ⟨(connection_proof% FluxDecayPumped.mem_den_unstable x h'), fun hP => ?_⟩
  rw [pumped_mem_den_iff_of_stateMatrix hB hτ hP]
  exact Periodic.not_schurStable_of_floquetUnstable h

/-- **The driven-field machines on the first-order boundary, decided at every order.** On the
boundary `s'² + d'² = (η̂ν)²/16` with `s' > 0`, if `κₖ` (`drivenKappaCoeff`) is the first
nonvanishing coefficient of the critical exponent of the modal core, then for all small `ε > 0`
the pumped machine satisfies an attractive sentence exactly when `κₖ < 0`, and it is unstable
when `κₖ > 0` (`driven_boundary_all_orders`). With `κ₁ = −T secondM/s'` this is the second-order
verdict, the sign of `−d'`; with `κ₂ = −T thirdK/(2s')` the third-order one. -/
@[tmio TM, powerlib_domain] theorem driven_boundary_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) {k : ℕ}
    (hk : ∀ j < k, drivenKappaCoeff f j = 0) (hk0 : drivenKappaCoeff f k ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔ drivenKappaCoeff f k < 0) ∧
        (0 < drivenKappaCoeff f k →
          drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨h1, -⟩ := driven_boundary_all_orders f hH hω.ne' hν (mul_pos hK hT) hs hb
  obtain ⟨hst, hun⟩ := h1 k hk
  have hB : ∀ ε t, (drivenPumped f hH hω hK hT hν ε).stateMatrix t =
      (f.machine ε t).stateMatrix := fun ε t =>
    congrArg Params.stateMatrix (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t)
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hst hneg)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_true
      ((pumped_mem_den_iff_of_stateMatrix (hB ε) rfl hP).mpr (h ε hε hlt)) hneg,
      fun h' => absurd h' (not_lt.2 hneg.le)⟩⟩
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hun hpos)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_false
      ((pumped_unstable_of_stateMatrix (hB ε) rfl (h ε hε hlt)).2 hP) (not_lt.2 hpos.le),
      fun _ => (pumped_unstable_of_stateMatrix (hB ε) rfl (h ε hε hlt)).1⟩⟩

/-- **The driven-field machines at the doubly degenerate point, decided beyond third order.** On
the first-order boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`, where the
first-, second- and third-order verdicts are all silent (`κ₀ = κ₁ = κ₂ = 0`,
`driven_doublyDegenerate_kappa`), let `κₖ` (`k ≥ 3`) be the first nonvanishing coefficient: for
all small `ε > 0` the pumped machine satisfies an attractive sentence exactly when `κₖ < 0` and
is unstable when `κₖ > 0` (`κ₃ = frameFourth/(T tr F̄₁₁)`, `BlockAllOrders.frameKappa_low`). -/
@[tmio TM, powerlib_domain] theorem driven_doublyDegenerate_mem_den_iff (f : Driven)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * drivenKappa f * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {k : ℕ} (hk3 : ∀ j, 3 ≤ j → j < k → drivenKappaCoeff f j = 0)
    (hk0 : drivenKappaCoeff f k ≠ 0) {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔ drivenKappaCoeff f k < 0) ∧
        (0 < drivenKappaCoeff f k →
          drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  obtain ⟨k0, k1, k2⟩ := driven_doublyDegenerate_kappa f hH hω.ne' hν (mul_pos hK hT) hs hb hd hk
  refine driven_boundary_mem_den_iff f hH hω hK hT hν hs hb (fun j hj => ?_) hk0 hP
  rcases lt_or_ge j 3 with h3 | h3
  · interval_cases j
    exacts [k0, k1, k2]
  · exact hk3 j h3 hj

/-- **The flat case of the driven-field machines: Lyapunov stable, not attractive.** On the
first-order boundary with `s' > 0`, if every coefficient `κₖ` of the modal core vanishes, then for
all small `ε > 0` the pumped machine is Lyapunov stable and satisfies no attractive sentence: the
multiplier `−1` is simple and the others lie strictly inside the unit circle
(`FlatBranch.physical_flat_powerBounded`, `Periodic.floquet_lyapunovStable_not_attractive`). -/
@[tmio TM, powerlib_domain] theorem driven_boundary_flat_mem_den_lyapunovStable (f : Driven)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16)
    (hflat : ∀ k, drivenKappaCoeff f k = 0) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable) ∧
        drivenPumped f hH hω hK hT hν ε ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨-, h2⟩ := driven_boundary_all_orders f hH hω.ne' hν (mul_pos hK hT) hs hb
  obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (h2 hflat)
  refine ⟨e, he, fun ε hε hlt => ?_⟩
  obtain ⟨hpb, hm⟩ := h ε hε hlt
  have hB : (drivenPumped f hH hω hK hT hν ε).stateMatrix =
      fun t => (f.machine ε t).stateMatrix :=
    funext fun t => congrArg Params.stateMatrix
      (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t)
  have hpb' : LTI.PowerBoundedSpectrum (Periodic.monodromy
      (drivenPumped f hH hω hK hT hν ε).stateMatrix
        (drivenPumped f hH hω hK hT hν ε).period 0) := by
    rw [hB]; exact hpb
  have hm' : (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy
      (drivenPumped f hH hω hK hT hν ε).stateMatrix
        (drivenPumped f hH hω hK hT hν ε).period 0).map (algebraMap ℝ ℂ)) := by
    rw [hB]; exact hm
  have hn : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  exact (connection_proof% Periodic.floquet_lyapunovStable_not_attractive
    (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hpb' hm' hn hP)

/-- **The converse machines on the first-order boundary, decided at every order.** On the
boundary `s'² + d'² = (η̂ν)²/16` with `s' > 0`, if `κₖ` (`converseKappaCoeff`) is the first
nonvanishing coefficient of the critical exponent of the modal core, then for all small `ε > 0`
the pumped machine satisfies an attractive sentence exactly when `κₖ < 0`, and it is unstable
when `κₖ > 0` (`converse_boundary_all_orders`). -/
@[tmio TM, powerlib_domain] theorem converse_boundary_mem_den_iff (f : Converse) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : 0 < f.sD)
    (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) {k : ℕ}
    (hk : ∀ j < k, converseKappaCoeff f j = 0) (hk0 : converseKappaCoeff f k ≠ 0)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔ converseKappaCoeff f k < 0) ∧
        (0 < converseKappaCoeff f k →
          conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨h1, -⟩ := converse_boundary_all_orders f hH hω.ne' hν (mul_pos hK hT) hs hb
  obtain ⟨hst, hun⟩ := h1 k hk
  have hB : ∀ ε t, (conversePumped f hH hω hK hT hν ε).stateMatrix t =
      (f.machine ε t).stateMatrix := fun ε t =>
    congrArg Params.stateMatrix (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hst hneg)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_true
      ((pumped_mem_den_iff_of_stateMatrix (hB ε) rfl hP).mpr (h ε hε hlt)) hneg,
      fun h' => absurd h' (not_lt.2 hneg.le)⟩⟩
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hun hpos)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_false
      ((pumped_unstable_of_stateMatrix (hB ε) rfl (h ε hε hlt)).2 hP) (not_lt.2 hpos.le),
      fun _ => (pumped_unstable_of_stateMatrix (hB ε) rfl (h ε hε hlt)).1⟩⟩

/-- **The converse machines at the doubly degenerate point, decided beyond third order.** On the
first-order boundary with `s' > 0`, `d' = 0` and `48κν²τ³ = 7s'(1 + 9ν²τ²)`
(`converse_doublyDegenerate_kappa`: `κ₀ = κ₁ = κ₂ = 0`), let `κₖ` (`k ≥ 3`) be the first
nonvanishing coefficient: for all small `ε > 0` the pumped machine satisfies an attractive
sentence exactly when `κₖ < 0` and is unstable when `κₖ > 0`. -/
@[tmio TM, powerlib_domain] theorem converse_doublyDegenerate_mem_den_iff (f : Converse)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16) (hd : f.dD = 0)
    (hk : 48 * f.coupK * f.ν ^ 2 * f.tau ^ 3 = 7 * f.sD * (1 + 9 * f.ν ^ 2 * f.tau ^ 2))
    {k : ℕ} (hk3 : ∀ j, 3 ≤ j → j < k → converseKappaCoeff f j = 0)
    (hk0 : converseKappaCoeff f k ≠ 0) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔ converseKappaCoeff f k < 0) ∧
        (0 < converseKappaCoeff f k →
          conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  obtain ⟨k0, k1, k2⟩ :=
    converse_doublyDegenerate_kappa f hH hω.ne' hν (mul_pos hK hT) hs hb hd hk
  refine converse_boundary_mem_den_iff f hH hω hK hT hν hs hb (fun j hj => ?_) hk0 hP
  rcases lt_or_ge j 3 with h3 | h3
  · interval_cases j
    exacts [k0, k1, k2]
  · exact hk3 j h3 hj

/-- **The flat case of the converse machines: Lyapunov stable, not attractive.** On the
first-order boundary with `s' > 0`, if every coefficient `κₖ` of the modal core vanishes, then for
all small `ε > 0` the pumped machine is Lyapunov stable and satisfies no attractive sentence: the
multiplier `−1` is simple and the others lie strictly inside the unit circle
(`FlatBranch.physical_flat_powerBounded`, `Periodic.floquet_lyapunovStable_not_attractive`). -/
@[tmio TM, powerlib_domain] theorem converse_boundary_flat_mem_den_lyapunovStable (f : Converse)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : 0 < f.sD) (hb : f.sD ^ 2 + f.dD ^ 2 = (f.ηh * f.ν) ^ 2 / 16)
    (hflat : ∀ k, converseKappaCoeff f k = 0) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .lyapunovStable) ∧
        conversePumped f hH hω hK hT hν ε ∉ family.den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨-, h2⟩ := converse_boundary_all_orders f hH hω.ne' hν (mul_pos hK hT) hs hb
  obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (h2 hflat)
  refine ⟨e, he, fun ε hε hlt => ?_⟩
  obtain ⟨hpb, hm⟩ := h ε hε hlt
  have hB : (conversePumped f hH hω hK hT hν ε).stateMatrix =
      fun t => (f.machine ε t).stateMatrix :=
    funext fun t => congrArg Params.stateMatrix
      (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t)
  have hpb' : LTI.PowerBoundedSpectrum (Periodic.monodromy
      (conversePumped f hH hω hK hT hν ε).stateMatrix
        (conversePumped f hH hω hK hT hν ε).period 0) := by
    rw [hB]; exact hpb
  have hm' : (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy
      (conversePumped f hH hω hK hT hν ε).stateMatrix
        (conversePumped f hH hω hK hT hν ε).period 0).map (algebraMap ℝ ℂ)) := by
    rw [hB]; exact hm
  have hn : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  exact (connection_proof% Periodic.floquet_lyapunovStable_not_attractive
    (A := FluxDecayPumped.Model.stateMatrix) (T := FluxDecayPumped.Model.period) hpb' hm' hn hP)

/-! ## Zero first-order damping: the second-order damping decides -/

/-- The zero-damping verdict of a three-state system `physJ A₀c A₀' A₁ (2ν)` from closed-form
modal data: `a₁ = −jd`, `|b₁| = |c|/4`, `Re a₂ = r` (`ZeroDamping.physical_zero_damping`). -/
@[tmio T, powerlib_foundation] private theorem zeroDamping_of_data
    {A0c A0' : Matrix (Fin 3) (Fin 3) ℝ} {A1 : Matrix (Fin 3) (Fin 3) ℂ} {ν l d c r : ℝ}
    (hν : 0 < ν) (hl : l < 0) {P : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ}
    {Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 ν) 0 0 !![l])
    (ha2 : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a2.re = r)
    (ha1 : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1 = ⟨0, -d⟩)
    (hb1 : ‖(coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).b1‖ = |c| / 4) :
    (0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 0 (2 * ν) ε) (2 * Real.pi / (2 * ν))) ∧
    (r < 0 → c ^ 2 / 16 < d ^ 2 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.SchurStable (Periodic.monodromy (physJ A0c A0' A1 0 (2 * ν) ε)
        (2 * Real.pi / (2 * ν)) 0)) := by
  have hA0' : Q * A0c * P = fromBlocks (complexSymm 0 (2 * ν / 2)) 0 0 !![l] := by
    rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]
  have hre : (coreData (2 * ν) !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0 := by rw [ha1]
  obtain ⟨c1, c2⟩ := ZeroDamping.physical_zero_damping (by positivity : (0 : ℝ) < 2 * ν) hPQ
    hQP _ hA0' A0' A1 (ThreeStateThirdOrder.rho_one hν hl) hre
  refine ⟨fun h => c1 1 le_rfl (fun j h2 h1 => absurd (h2.trans h1) (by norm_num))
    (by rw [show (1 : ℕ) + 1 = 2 from rfl, (BlockAllOrdersHarmonic.cS_low _).2.2.2.2.1, ha2]
        exact h), fun h hc => c2 1 le_rfl (fun j h2 h1 => absurd (h2.trans h1) (by norm_num))
    (by rw [show (1 : ℕ) + 1 = 2 from rfl, (BlockAllOrdersHarmonic.cS_low _).2.2.2.2.1, ha2]
        exact h) ?_⟩
  rw [hb1, ha1]
  have hn : ‖(⟨0, -d⟩ : ℂ)‖ = |d| := by
    rw [show (⟨0, -d⟩ : ℂ) = ((-d : ℝ) : ℂ) * I from by apply Complex.ext <;> simp]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [hn]
  have h4 : (|c| / 4) ^ 2 < |d| ^ 2 := by
    rw [div_pow, sq_abs, sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h4

/-- A family of members decided by eventual Schur stability under `C` and eventual Floquet
instability under `¬C`. -/
@[tmio TM, powerlib_domain] theorem decide_of_eventually
    {x : ℝ → FluxDecayPumped.Model} {B : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {τ : ℝ}
    (hB : ∀ ε t, (x ε).stateMatrix t = B ε t) (hτ : ∀ ε, (x ε).period = τ) {C : Prop}
    (hs : C → ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy (B ε) τ 0))
    (hu : ¬C → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (B ε) τ) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (x ε ∈ family.den (.flow P) ↔ C) ∧ (¬C → x ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  by_cases hC : C
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hs hC)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_true
      ((pumped_mem_den_iff_of_stateMatrix (hB ε) (hτ ε) hP).mpr (h ε hε hlt)) hC,
      fun h' => absurd hC h'⟩⟩
  · obtain ⟨e, he, h⟩ := exists_forall_of_eventually_nhdsGT_zero (hu hC)
    exact ⟨e, he, fun ε hε hlt => ⟨iff_of_false
      ((pumped_unstable_of_stateMatrix (hB ε) (hτ ε) (h ε hε hlt)).2 hP) hC,
      fun _ => (pumped_unstable_of_stateMatrix (hB ε) (hτ ε) (h ε hε hlt)).1⟩⟩

/-- `0 ^ 2 + y < z` from `y < z`. -/
@[tmio T, powerlib_foundation] private theorem zero_sq_add_lt {y z : ℝ} (h : y < z) :
    (0 : ℝ) ^ 2 + y < z := by
  rw [zero_pow two_ne_zero, zero_add]; exact h

section DrivenZero

variable (f : Driven)

/-- **The second-order damping of the driven-field machine at zero first-order damping.** For
`s' = 0` (the mechanical damping compensating the flux-decay damping torque, `D̂ = −4Hκτ`) the
harmonic coefficient `a₂` of the machine's modal core has `Re a₂ = −2κντ³d'/(1 + ν²τ²)`
(`κ = FluxDecayThirdOrder.drivenKappa`, `ZeroDamping.three_state_re_a2`), and the first-order
data are `a₁ = −jd'`, `|b₁| = |η̂ν|/4`. -/
@[tmio M, powerlib_domain] theorem driven_zeroDamping_data (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0) :
    (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).a2.re =
        -(2 * drivenKappa f * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2)) ∧
      (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).a1 =
        ⟨0, -f.dD⟩ ∧
      ‖(coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).b1‖ =
        |f.ηh * f.ν| / 4 := by
  have hA : (modalQ f.leftVec f.fieldLeft).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ) =
      fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] !![0; (((f.ηh * f.ν) * 0 : ℝ) : ℂ)]
        !![(((f.ηh * f.ν) * f.coupRho : ℝ) : ℂ), 0] 0 := by
    rw [f.modalA_eq hν.ne' hω]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i; fin_cases j <;> simp [mul_comm]
  have hB : modalQ f.leftVec f.fieldLeft * f.shiftMatrix * modalP f.rightVec Weak.fieldVec =
      fromBlocks !![0, 0; -(2 * f.dD), -(2 * f.sD)] !![0; f.coupB]
        !![-(2 * f.coupRho * f.dD), -(2 * f.coupRho * f.sD)] !![f.coupRho * f.coupB] :=
    f.modalB_eq hν.ne' hω hH.ne'
  rw [hA, hB]
  obtain ⟨h1, h2⟩ := ZeroDamping.three_state_first_order (l := f.fieldPole) hν.ne' 0 0
    (-(2 * f.dD)) (-(2 * f.sD)) 0 f.coupB (-(2 * f.coupRho * f.dD)) (-(2 * f.coupRho * f.sD))
    (f.coupRho * f.coupB) (f.ηh * f.ν) 0 f.coupRho
  refine ⟨?_, ?_, h2⟩
  · rw [ZeroDamping.three_state_re_a2 hν.ne', hs]
    have htau : f.tau ≠ 0 := hτ.ne'
    have hm : 1 + f.ν ^ 2 * f.tau ^ 2 ≠ 0 := by positivity
    simp only [Driven.fieldPole, Driven.coupB, Driven.coupRho, drivenKappa, Driven.mden]
    rw [show f.K₃ * f.Td0 = f.tau from rfl]
    have hH0 := hH.ne'
    have hν0 := hν.ne'
    field_simp
    ring
  · rw [h1, hs]; apply Complex.ext <;> simp; ring

/-- **The driven-field machine at zero first-order damping, decided at second order.** For
`s' = 0` the Floquet multipliers of the machine (state `(Δδ, Δω, ΔE'_q)`, period `2π/(2ν)`) are
decided for all small `ε > 0` by the second-order damping `Re a₂ = −2κντ³d'/(1 + ν²τ²)`:
`κd' < 0` gives Floquet instability; `κd' > 0` with the first-order centre `(η̂ν)²/16 < d'²` puts
every multiplier inside the unit circle (`ZeroDamping.physical_zero_damping`). -/
@[tmio M, powerlib_domain] theorem driven_zeroDamping_floquet (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0) :
    (drivenKappa f * f.dD < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))) ∧
    (0 < drivenKappa f * f.dD → (f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) := by
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν.ne' hω hτ
  have hl : f.fieldPole < 0 := by
    rw [Driven.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  obtain ⟨ha2, ha1, hb1⟩ := driven_zeroDamping_data f hH hω hν hτ hs
  obtain ⟨c1, c2⟩ := zeroDamping_of_data hν hl hPQ hQP hQAP ha2 ha1 hb1
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  have hpos : 0 < 2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2) := by
    have : 0 < f.tau := hτ
    positivity
  have hrew : 2 * drivenKappa f * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2) =
      drivenKappa f * f.dD * (2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2)) := by ring
  simp only [hfun]
  refine ⟨fun hk => c1 ?_, fun hk hc => c2 ?_ hc⟩
  · rw [hrew]; have := mul_neg_of_neg_of_pos hk hpos; linarith
  · rw [hrew]; have := mul_pos hk hpos; linarith

end DrivenZero

/-- **The driven-field machines at zero first-order damping, as sentences.** For `s' = 0`,
`κd' ≠ 0` and `d'² ≠ (η̂ν)²/16`, for all small `ε > 0` the pumped machine satisfies an attractive
sentence exactly when `(η̂ν)²/16 < d'²` and `κd' > 0`, and it is unstable otherwise
(`driven_zeroDamping_floquet`; `FluxDecayParametric.Driven.firstOrder_unstable` below the
centre). -/
@[tmio TM, powerlib_domain] theorem driven_zeroDamping_mem_den_iff (f : Driven) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hs : f.sD = 0)
    (hκ : drivenKappa f * f.dD ≠ 0) (hc : f.dD ^ 2 ≠ (f.ηh * f.ν) ^ 2 / 16)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 ∧ 0 < drivenKappa f * f.dD)) ∧
      (¬((f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 ∧ 0 < drivenKappa f * f.dD) →
        drivenPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨z1, z2⟩ := driven_zeroDamping_floquet f hH hω.ne' hν hτ hs
  refine decide_of_eventually (x := drivenPumped f hH hω hK hT hν)
    (B := fun ε t => (f.machine ε t).stateMatrix)
    (fun ε t => congrArg Params.stateMatrix
      (FluxDecayPumped.drivenPumped_machine f hH hω hK hT hν ε t))
    (fun _ => rfl) (fun h => z2 h.2 h.1) (fun h => ?_) hP
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · exact z1 hneg
  · have h' : f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 :=
      lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h', hpos⟩) hc
    exact f.firstOrder_unstable hH hω.ne' hν hτ (by rw [hs]; exact zero_sq_add_lt h')

section ConverseZero

variable (f : Converse)

/-- **The second-order damping of the converse machine at zero first-order damping.** For
`s' = 0` (`D̂ = −4Hκτ`) the harmonic coefficient `a₂` of the machine's modal core has
`Re a₂ = −2κντ³d'/(1 + ν²τ²)` (`κ = FluxDecayConverse.Converse.coupK`,
`ZeroDamping.three_state_re_a2`), and the first-order data are `a₁ = −jd'`, `|b₁| = |η̂ν|/4`. -/
@[tmio M, powerlib_domain] theorem converse_zeroDamping_data (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0) :
    (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)).a2.re =
        -(2 * f.coupK * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2)) ∧
      (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)).a1 =
        ⟨0, -f.dD⟩ ∧
      ‖(coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec f.fieldRight)).b1‖ =
        |f.ηh * f.ν| / 4 := by
  have hK : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hA : (modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec f.fieldRight).map (algebraMap ℝ ℂ) =
      fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] !![0; ((f.ηh * f.ν * f.fieldAngle : ℝ) : ℂ)]
        !![(((f.ηh * f.ν) * 0 : ℝ) : ℂ), 0] 0 := by
    rw [f.modalA_eq hν.ne' hω]
    congr 1
    ext i j; fin_cases i; fin_cases j <;> simp
  rw [hA, f.modalB_eq hν.ne' hω hH.ne' hτ]
  obtain ⟨h1, h2⟩ := ZeroDamping.three_state_first_order (l := f.fieldPole) hν.ne'
    (-(2 * f.coupK * f.tau)) 0 (-(2 * f.dD)) (-(f.Dh / (2 * f.H)))
    (f.coupK * f.ω₀ * f.K₂ * f.tau ^ 3 / (f.H * f.mden))
    (f.ω₀ * f.K₂ * f.tau * (f.sD + f.ν * f.tau * f.dD - f.coupK * f.tau) / (f.H * f.ν * f.mden))
    (-(f.K4h / f.Td0)) 0 (2 * f.coupK * f.tau) (f.ηh * f.ν) f.fieldAngle 0
  have hD : f.Dh / (2 * f.H) = -(2 * f.coupK * f.tau) := by
    have e : f.sD = f.Dh / (4 * f.H) + f.coupK * f.tau := by
      simp only [Converse.sD, Converse.coupK]; ring
    have e2 : f.Dh / (2 * f.H) = 2 * (f.Dh / (4 * f.H)) := by
      have := hH.ne'; field_simp; ring
    linarith
  refine ⟨?_, ?_, h2⟩
  · rw [ZeroDamping.three_state_re_a2 hν.ne', hs]
    simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero, zero_add]
    have hm : 1 + f.ν ^ 2 * f.tau ^ 2 ≠ 0 := by positivity
    simp only [Converse.fieldPole, Converse.coupK, Converse.mden]
    rw [show f.K₃ * f.Td0 = f.tau from rfl]
    have hH0 := hH.ne'
    have hν0 := hν.ne'
    have htau : f.tau ≠ 0 := hτ.ne'
    rw [show f.tau = f.K₃ * f.Td0 from rfl] at htau ⊢
    field_simp
    ring
  · rw [h1, hD]; apply Complex.ext <;> simp; ring

/-- **The converse machine at zero first-order damping, decided at second order.** For `s' = 0`
the Floquet multipliers of the machine are decided for all small `ε > 0` by the second-order
damping `Re a₂ = −2κντ³d'/(1 + ν²τ²)`: `κd' < 0` gives Floquet instability; `κd' > 0` with the
first-order centre `(η̂ν)²/16 < d'²` puts every multiplier inside the unit circle. -/
@[tmio M, powerlib_domain] theorem converse_zeroDamping_floquet (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hs : f.sD = 0) :
    (f.coupK * f.dD < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))) ∧
    (0 < f.coupK * f.dD → (f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) := by
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν.ne' hω hH.ne' hτ
  have hl : f.fieldPole < 0 := by
    rw [Converse.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  obtain ⟨ha2, ha1, hb1⟩ := converse_zeroDamping_data f hH hω hν hτ hs
  obtain ⟨c1, c2⟩ := zeroDamping_of_data hν hl hPQ hQP hQAP ha2 ha1 hb1
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω ε t
  have hpos : 0 < 2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2) := by
    have : 0 < f.tau := hτ
    positivity
  have hrew : 2 * f.coupK * f.ν * f.tau ^ 3 * f.dD / (1 + f.ν ^ 2 * f.tau ^ 2) =
      f.coupK * f.dD * (2 * f.ν * f.tau ^ 3 / (1 + f.ν ^ 2 * f.tau ^ 2)) := by ring
  simp only [hfun]
  refine ⟨fun hk => c1 ?_, fun hk hc => c2 ?_ hc⟩
  · rw [hrew]; have := mul_neg_of_neg_of_pos hk hpos; linarith
  · rw [hrew]; have := mul_pos hk hpos; linarith

end ConverseZero

/-- **The converse machines at zero first-order damping, as sentences.** For `s' = 0`,
`κd' ≠ 0` and `d'² ≠ (η̂ν)²/16`, for all small `ε > 0` the pumped machine satisfies an attractive
sentence exactly when `(η̂ν)²/16 < d'²` and `κd' > 0`, and it is unstable otherwise
(`converse_zeroDamping_floquet`; `FluxDecayConverse.Converse.firstOrder_unstable` below the
centre). -/
@[tmio TM, powerlib_domain] theorem converse_zeroDamping_mem_den_iff (f : Converse)
    (hH : 0 < f.H) (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν)
    (hs : f.sD = 0) (hκ : f.coupK * f.dD ≠ 0) (hc : f.dD ^ 2 ≠ (f.ηh * f.ν) ^ 2 / 16)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (conversePumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        ((f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 ∧ 0 < f.coupK * f.dD)) ∧
      (¬((f.ηh * f.ν) ^ 2 / 16 < f.dD ^ 2 ∧ 0 < f.coupK * f.dD) →
        conversePumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨z1, z2⟩ := converse_zeroDamping_floquet f hH hω.ne' hν hτ hs
  refine decide_of_eventually (x := conversePumped f hH hω hK hT hν)
    (B := fun ε t => (f.machine ε t).stateMatrix)
    (fun ε t => congrArg Params.stateMatrix
      (FluxDecayPumped.conversePumped_machine f hH hω hK hT hν ε t))
    (fun _ => rfl) (fun h => z2 h.2 h.1) (fun h => ?_) hP
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · exact z1 hneg
  · have h' : f.dD ^ 2 < (f.ηh * f.ν) ^ 2 / 16 :=
      lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h', hpos⟩) hc
    exact f.firstOrder_unstable hH hω.ne' hν hτ (by rw [hs]; exact zero_sq_add_lt h')

section WeakZero

variable (f : Weak)

/-- **The second-order damping of the weak-coupling machine at zero mechanical damping.** For
`D̂ = 0` the harmonic coefficient `a₂` of the machine's modal core has
`Re a₂ = −ω₀K₃K̂₂K̂₄τ/(4H(1 + ν²τ²))` (`τ = K₃T'_{d0}`: the flux-decay damping torque, of order
`ε²` since `K₂ = εK̂₂`, `K₄ = εK̂₄`), and the first-order data are `a₁ = −jd̂ν`,
`|b₁| = |η̂ν|/4`. -/
@[tmio M, powerlib_domain] theorem weak_zeroDamping_data (hH : 0 < f.H) (hω : f.ω₀ ≠ 0)
    (hν : 0 < f.ν) (hτ : 0 < f.K₃ * f.Td0) (hD : f.Dh = 0) :
    (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).a2.re =
        -(f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0) /
          (4 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2))) ∧
      (coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).a1 =
        ⟨0, -(f.dh * f.ν)⟩ ∧
      ‖(coreData (2 * f.ν) !![f.fieldPole]
        ((modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
          (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ))
        (modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec Weak.fieldVec)).b1‖ =
        |f.ηh * f.ν| / 4 := by
  have hK : f.K₃ ≠ 0 := by rintro h; rw [h, zero_mul] at hτ; exact lt_irrefl _ hτ
  have hT : f.Td0 ≠ 0 := by rintro h; rw [h, mul_zero] at hτ; exact lt_irrefl _ hτ
  have hA : (modalQ f.leftVec Weak.fieldVec).map (algebraMap ℝ ℂ) * f.pumpMatrix *
      (modalP f.rightVec Weak.fieldVec).map (algebraMap ℝ ℂ) =
      fromBlocks !![0, 0; ((f.ηh * f.ν : ℝ) : ℂ), 0] !![0; (((f.ηh * f.ν) * 0 : ℝ) : ℂ)]
        !![(((f.ηh * f.ν) * 0 : ℝ) : ℂ), 0] 0 := by
    rw [f.modalA_eq hν.ne' hω, Weak.modalA]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i; fin_cases j <;> simp
  have hB : modalQ f.leftVec Weak.fieldVec * f.shiftMatrix * modalP f.rightVec Weak.fieldVec =
      fromBlocks !![0, 0; -(2 * f.dh * f.ν), -(f.Dh / (2 * f.H))]
        !![0; f.ω₀ * f.K2h / (2 * f.H * f.ν)] !![-(f.K4h / f.Td0), 0] !![0] := by
    rw [f.modalB_eq hν.ne' hω, Weak.modalB]
    congr 1
    ext i j; fin_cases i; fin_cases j; simp
  rw [hA, hB]
  obtain ⟨h1, h2⟩ := ZeroDamping.three_state_first_order (l := f.fieldPole) hν.ne' 0 0
    (-(2 * f.dh * f.ν)) (-(f.Dh / (2 * f.H))) 0 (f.ω₀ * f.K2h / (2 * f.H * f.ν))
    (-(f.K4h / f.Td0)) 0 0 (f.ηh * f.ν) 0 0
  refine ⟨?_, ?_, h2⟩
  · rw [ZeroDamping.three_state_re_a2 hν.ne']
    simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero]
    have hm : 1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2 ≠ 0 := by positivity
    simp only [Weak.fieldPole]
    have hH0 := hH.ne'
    have hν0 := hν.ne'
    field_simp
    ring
  · rw [h1, hD]; apply Complex.ext <;> simp; ring

/-- **The weak-coupling machine at zero mechanical damping, decided at second order.** For
`D̂ = 0` the Floquet multipliers of the machine are decided for all small `ε > 0` by the
flux-decay damping `Re a₂ = −ω₀K₃K̂₂K̂₄τ/(4H(1 + ν²τ²))`: `K̂₂K̂₄ < 0` gives Floquet instability;
`K̂₂K̂₄ > 0` with the first-order centre `η̂² < 16d̂²` puts every multiplier inside the unit
circle. -/
@[tmio M, powerlib_domain] theorem weak_zeroDamping_floquet (hH : 0 < f.H) (hω : 0 < f.ω₀)
    (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh = 0) :
    (f.K2h * f.K4h < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν))) ∧
    (0 < f.K2h * f.K4h → f.ηh ^ 2 < 16 * f.dh ^ 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), LTI.SchurStable (Periodic.monodromy
        (fun t => (f.machine ε t).stateMatrix) (2 * Real.pi / (2 * f.ν)) 0)) := by
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨hQP, hPQ, hQAP, -, -⟩ := f.modal hν.ne' hω.ne'
  have hl : f.fieldPole < 0 := by
    rw [Weak.fieldPole]; exact div_neg_of_neg_of_pos (by norm_num) hτ
  obtain ⟨ha2, ha1, hb1⟩ := weak_zeroDamping_data f hH hω.ne' hν hτ hD
  obtain ⟨c1, c2⟩ := zeroDamping_of_data hν hl hPQ hQP hQAP ha2 ha1 hb1
  have hfun : ∀ ε, (fun t => (f.machine ε t).stateMatrix) =
      physJ f.critMatrix f.shiftMatrix f.pumpMatrix 0 (2 * f.ν) ε := fun ε =>
    funext fun t => f.machine_stateMatrix hH.ne' hω.ne' ε t
  have hpos : 0 < f.ω₀ * f.K₃ * (f.K₃ * f.Td0) /
      (4 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2)) := by positivity
  have hrew : f.ω₀ * f.K₃ * f.K2h * f.K4h * (f.K₃ * f.Td0) /
      (4 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2)) = f.K2h * f.K4h *
        (f.ω₀ * f.K₃ * (f.K₃ * f.Td0) / (4 * f.H * (1 + f.ν ^ 2 * (f.K₃ * f.Td0) ^ 2))) := by
    ring
  simp only [hfun]
  refine ⟨fun hk => c1 ?_, fun hk hc => c2 ?_ ?_⟩
  · rw [hrew]; have := mul_neg_of_neg_of_pos hk hpos; linarith
  · rw [hrew]; have := mul_pos hk hpos; linarith
  · have : 0 < f.ν ^ 2 := by positivity
    rw [mul_pow, mul_pow]; nlinarith

end WeakZero

/-- **The weak-coupling machines at zero mechanical damping, as sentences.** For `D̂ = 0`,
`K̂₂K̂₄ ≠ 0` and `η̂² ≠ 16d̂²`, for all small `ε > 0` the pumped machine satisfies an attractive
sentence exactly when `η̂² < 16d̂²` and `K̂₂K̂₄ > 0` (the flux decay damps the swing at order
`ε²`), and it is unstable otherwise (`weak_zeroDamping_floquet`;
`FluxDecayParametric.Weak.firstOrder_unstable` below the centre). This completes
`weak_mem_den_iff_of_ne` at `D̂ = 0`. -/
@[tmio TM, powerlib_domain] theorem weak_zeroDamping_mem_den_iff (f : Weak) (hH : 0 < f.H)
    (hω : 0 < f.ω₀) (hK : 0 < f.K₃) (hT : 0 < f.Td0) (hν : 0 < f.ν) (hD : f.Dh = 0)
    (hκ : f.K2h * f.K4h ≠ 0) (hc : f.ηh ^ 2 ≠ 16 * f.dh ^ 2)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (weakPumped f hH hω hK hT hν ε ∈ family.den (.flow P) ↔
        (f.ηh ^ 2 < 16 * f.dh ^ 2 ∧ 0 < f.K2h * f.K4h)) ∧
      (¬(f.ηh ^ 2 < 16 * f.dh ^ 2 ∧ 0 < f.K2h * f.K4h) →
        weakPumped f hH hω hK hT hν ε ∈ family.den (.flow .unstable))) := by
  unfold powerlib.TMIO.Statement
  have hτ : 0 < f.K₃ * f.Td0 := mul_pos hK hT
  obtain ⟨z1, z2⟩ := weak_zeroDamping_floquet f hH hω hK hT hν hD
  refine decide_of_eventually (x := weakPumped f hH hω hK hT hν)
    (B := fun ε t => (f.machine ε t).stateMatrix)
    (fun ε t => congrArg Params.stateMatrix
      (FluxDecayPumped.weakPumped_machine f hH hω hK hT hν ε t))
    (fun _ => rfl) (fun h => z2 h.2 h.1) (fun h => ?_) hP
  rcases lt_or_gt_of_ne hκ with hneg | hpos
  · exact z1 hneg
  · have h' : 16 * f.dh ^ 2 < f.ηh ^ 2 := lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h', hpos⟩) hc.symm
    refine f.firstOrder_unstable hH hω.ne' hν hτ ?_
    rw [hD]
    have : 0 < f.H ^ 2 * f.ν ^ 2 := by positivity
    nlinarith

end powerlib.Synchronous.FluxDecayPumpedCases
