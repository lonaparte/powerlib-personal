import theorem.PowerSystem.Network.Swing.Degenerate
import theorem.ParametricResonance.EnergyAttribution

/-! # Which line pumps a parametric oscillation of a swing network

The energy attribution of `theorem/ParametricResonance/EnergyAttribution.lean` on the networked
swing model of `theorem/PowerSystem/Network/Swing/Basic.lean` whose line couplings are modulated,
`B_ij → B_ij(t)` (a line with a time-varying reactance, a series compensator or a controlled
transfer path). The nonlinear energy `E = ½ Σ M_k ω_k² + U(θ)` (`potential`, the network potential
of the nominal couplings) balances the damping against the energy the lines inject,
`W_ij = −∫ (B_ij(t) − B_ij) sin(θ_i − θ_j)(ω_i − ω_j)`; over a period of a sustained oscillation the
modulated lines inject exactly what the machines dissipate, a line with constant coupling injects
nothing, and the source line is read from its own flow and angle-difference rate. Every machine's
dissipating energy flow is negative: the DEF rule, which locates a forced source at a machine,
finds none.

Model boundary.
* `n + 1` machines `θ̇_k = ω_k`, `M_k ω̇_k = P_k − D_k ω_k − Σ_j B_kj(t) sin(θ_k − θ_j)` with the
  data `Params n` of `Swing/Basic` (`M_k, D_k > 0`, constant `P_k`, nominal couplings `B_kj`
  symmetric and nonnegative) and a modulated coupling family `B(t)`: continuous, symmetric at every
  time, no sign assumed. Lossless Kron-reduced network, constant voltage magnitudes, no governor,
  AVR, PLL, converter control, delay or PWM; continuous time; absolute angles `θ` in the frame
  rotating at the synchronous speed.
* Trajectory statements are about an arbitrary differentiable solution `(θ, ω)` with acceleration
  `α` written out; the sustained oscillation is a window `[t₀, t₁]` on which the motion returns,
  `θ(t₁) = θ(t₀)`, `ω(t₁) = ω(t₀)` (a period of a `T`- or `2T`-periodic oscillation about a
  synchronous state).
* Linearization statements (`linearization_branch`, `powerInjection_of_unloaded`) are about the
  Jacobian of the injections at an arbitrary angle profile `θ*`; `twoMachine_exact` is the
  linearization at the unloaded state `θ* = 0`, `P = 0` of two machines with zero nominal coupling.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.3 (the swing equation
(3-8) `(2H_i/ω₀) Δδ̈_i + (K_D,i/ω₀) Δδ̇_i = ΔP_m,i − ΔP_e,i` and the reading of `ΔP_e,i` against
`Δω_i`, (3-9)–(3-12)), §4 and §6 (source location by the task force's library and as future work);
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2 July 2026) (forced
oscillations in networks with converter-connected plants); the dissipating energy flow method
(Chen, Min, Hu, IEEE Trans. Power Syst. 28 (2013); Maslennikov et al., Int. J. Electr. Power
Energy Syst. 88 (2017)); work-sync `theory/T-synchronization-manifold.md` §1.7, §2.2 (the swing
network and its energy function).

Results.
* `lineWork`, `swingEnergy`, `genDEF` — the energy injected by a line, the energy of the network
  and the DEF `∫ ΔP_e,k ω_k` of machine `k`.
* `hasDerivAt_swingEnergy`, `swing_energy_balance` — `E(t₁) − E(t₀) = −Σ_k D_k ∫ ω_k² +
  ½ Σ_i Σ_j W_ij` on every interval (each line counted from both ends, `W_ij = W_ji`).
* `lineWork_const` — a line with constant coupling `c` injects `(c − B_ij)[cos(θ_i − θ_j)]`, zero
  over a returning window.
* `lineWork_eq_flow` — measurement reading: `W_ij = −∫ P_ij (ω_i − ω_j) − B_ij [cos(θ_i − θ_j)]`
  with the line flow `P_ij = B_ij(t) sin(θ_i − θ_j)`; over a returning window
  `W_ij = −∫ P_ij (Δδ̇_i − Δδ̇_j)`.
* `sum_lineWork_eq_dissipation`, `exists_line_source` — over a returning window
  `½ Σ_i Σ_j W_ij = Σ_k D_k ∫ ω_k²`; if some machine moves, some line has `W_ij > 0` and every
  such line is modulated on the window.
* `genDEF_eq`, `genDEF_parametric` — `DEF_k = −D_k ∫ ω_k² − (M_k/2)[ω_k²]`; over a returning window
  `DEF_k = −D_k ∫ ω_k² ≤ 0` at every machine and `Σ_k DEF_k = −½ Σ_i Σ_j W_ij`.
* `linearization_branch` — the Jacobian `K(t)` of the modulated injections at `θ*` is the element
  model of `EnergyAttribution` with one branch element per line, parameter
  `(B_ij(t) − B_ij) cos(θ*_i − θ*_j)/2`, and unmodulated shunts: the generic attribution names a
  line of the linearized network.
* `powerInjection_of_unloaded` — `P(B(t), θ*) = P(B, θ*) + P(B(t) − B, θ*)`; unloaded modulated
  lines leave the injections at `θ*` unchanged (pure parametric source), loaded ones add a forcing.
* `twoMachine_exact` — two machines `M₁, M₂`, dampings `κω M_k`, one unloaded line with coupling
  `μ_r q(t)` (`μ_r = M₁M₂/(M₁ + M₂)`, `q = hillPump ω κ`): the exact `(π/ω)`-antiperiodic
  oscillation `x = (M₂, −M₁) y/(M₁ + M₂)`, line work `W = κω μ_r π (32 + 5κ²) ω/64 > 0` (also read
  from the line flow), machine DEFs `−M₂ W/(M₁ + M₂)` and `−M₁ W/(M₁ + M₂)`.

Corrections.
* TR-110 §3.3 reads at generator `i` the damping torque coefficient `K_d,i` of (3-9) from the
  phasors of `ΔP_e,i` and `Δω_i`; over a period this is `∫ ΔP_e,i Δω_i / ∫ Δω_i²` (the generator's
  DEF per unit speed energy). On a parametric oscillation pumped by a line this equals `−D_i`
  exactly (`genDEF_parametric`): every generator shows the negative electrical damping that
  cancels its own damping (`φ_i ≥ 90°`), the phase-angle criterion reports a sustained natural
  oscillation at every generator, and the DEF rule ("the source is where DEF is positive") finds
  no source. The source is the modulated line, visible only in its branch quantity
  `W_ij = −∫ P_ij (Δδ̇_i − Δδ̇_j) > 0` (`lineWork_eq_flow`, `exists_line_source`): for the exact two
  machine example the generator DEFs are `−M₂ W/(M₁ + M₂)` and `−M₁ W/(M₁ + M₂)`.
-/

noncomputable section
namespace powerlib.Network.Swing.ParametricSource

open powerlib.Grid (powerInjection flowWeights)
open powerlib.ParametricResonance.EnergyAttribution
open Matrix Set

variable {n : ℕ}

/-! ## The nonlinear swing network with modulated lines -/

/-- Energy injected over `[t₀, t₁]` by the line `{i, j}` whose coupling is modulated from its
nominal value `B_ij` to `B_ij(t)`: `W_ij = −∫ (B_ij(t) − B_ij) sin(θ_i − θ_j)(ω_i − ω_j)`. -/
def lineWork (Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (θ ω : ℝ → Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, -((Bt t i j - B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j))

/-- Energy of the swing network along a motion: kinetic energy `½ Σ_k M_k ω_k²` plus the network
potential `potential` of the nominal couplings. -/
def swingEnergy (p : Params n) (θ ω : ℝ → Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k, p.M k * ω t k ^ 2 / 2 + potential p (θ t)

/-- Dissipating energy flow of machine `k` over `[t₀, t₁]`: its electrical power deviation
`ΔP_e,k = P_e,k − P_k` integrated against its frequency deviation `ω_k` (TR-110 (3-8)–(3-9)). -/
def genDEF (Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (P : Fin (n + 1) → ℝ)
    (θ ω : ℝ → Fin (n + 1) → ℝ) (k : Fin (n + 1)) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, (powerInjection (Bt t) (θ t) k - P k) * ω t k

@[tmio M, powerlib_domain] private theorem sum_sin_mul_sub_of_symm
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : ∀ i j, A i j = A j i)
    (θ v : Fin (n + 1) → ℝ) :
    ∑ k, ∑ j, A k j * Real.sin (θ k - θ j) * (v k - v j) =
      2 * ∑ k, powerInjection A θ k * v k := by
  have h1 : ∑ k, ∑ j, A k j * Real.sin (θ k - θ j) * v j =
      -∑ k, ∑ j, A k j * Real.sin (θ k - θ j) * v k := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA, show θ j - θ k = -(θ k - θ j) by ring, Real.sin_neg]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib, h1, powerInjection, Finset.sum_mul]
  ring

@[tmio M, powerlib_domain] private theorem powerInjection_sub
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    powerInjection A θ k - powerInjection B θ k = powerInjection (A - B) θ k := by
  simp only [powerInjection, ← Finset.sum_sub_distrib, Matrix.sub_apply, sub_mul]

/-- Power balance of the swing network with modulated couplings
`M_k ω̇_k + D_k ω_k + Σ_j B_kj(t) sin(θ_k − θ_j) = P_k` (symmetric `B(t)`):
`Ė = −Σ_k D_k ω_k² − ½ Σ_i Σ_j (B_ij(t) − B_ij) sin(θ_i − θ_j)(ω_i − ω_j)`. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_swingEnergy (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hsym : ∀ t i j, Bt t i j = Bt t j i)
    {θ ω α : ℝ → Fin (n + 1) → ℝ} (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    (t : ℝ) :
    HasDerivAt (swingEnergy p θ ω)
      (-∑ k, p.D k * ω t k ^ 2 + (∑ i, ∑ j,
        -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j))) / 2) t := by
  have h1 : HasDerivAt (fun s => ∑ k, p.M k * ω s k ^ 2 / 2) (∑ k, p.M k * ω t k * α t k) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := (((hasDerivAt_pi.mp (hω t) k).pow 2).const_mul (p.M k)).div_const 2
    convert h using 1
    push_cast
    ring
  have h2 := (hasFDerivAt_potential p (θ t)).comp_hasDerivAt t (hθ t)
  have h := h1.add h2
  convert h using 1
  · rfl
  rw [potentialGrad_apply, ← Finset.sum_add_distrib]
  have hA : ∀ i j, (Bt t - p.B) i j = (Bt t - p.B) j i := fun i j => by
    simp only [Matrix.sub_apply, hsym t i j, p.B_symm i j]
  have hs := sum_sin_mul_sub_of_symm hA (θ t) (ω t)
  simp only [Matrix.sub_apply] at hs
  simp only [Finset.sum_neg_distrib, hs]
  have hk : ∀ k, p.M k * ω t k * α t k + (powerInjection p.B (θ t) k - p.P k) * ω t k =
      -(p.D k * ω t k ^ 2) - powerInjection (Bt t - p.B) (θ t) k * ω t k := fun k => by
    rw [← powerInjection_sub]
    linear_combination ω t k * heq t k
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

@[tmio T, powerlib_foundation] private theorem continuous_of_hasDerivAt {f f' : ℝ → Fin (n + 1) → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => (hf t).continuousAt

/-- **Energy balance of a swing network with modulated lines.** On every interval
`E(t₁) − E(t₀) = −Σ_k D_k ∫ ω_k² + ½ Σ_i Σ_j W_ij` (each line counted from both ends). -/
@[tmio M, powerlib_domain] theorem swing_energy_balance (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    (hsym : ∀ t i j, Bt t i j = Bt t j i) {θ ω α : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    (t₀ t₁ : ℝ) :
    swingEnergy p θ ω t₁ - swingEnergy p θ ω t₀ =
      -(∑ k, p.D k * ∫ t in t₀..t₁, ω t k ^ 2) +
        (∑ i, ∑ j, lineWork Bt p.B θ ω i j t₀ t₁) / 2 := by
  have hθc := continuous_of_hasDerivAt hθ
  have hωc := continuous_of_hasDerivAt hω
  have cω : ∀ k, Continuous fun t => ω t k ^ 2 := fun k => ((continuous_apply k).comp hωc).pow 2
  have cDk : ∀ k, Continuous fun t => p.D k * ω t k ^ 2 := fun k => continuous_const.mul (cω k)
  have cD : Continuous fun t => ∑ k, p.D k * ω t k ^ 2 := continuous_finsetSum _ fun k _ => cDk k
  have cL : ∀ i j, Continuous fun t =>
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) := fun i j =>
    ((((hBt.matrix_elem i j).sub continuous_const).mul
      (Real.continuous_sin.comp (((continuous_apply i).comp hθc).sub
        ((continuous_apply j).comp hθc)))).mul
      (((continuous_apply i).comp hωc).sub ((continuous_apply j).comp hωc))).neg
  have cLi : ∀ i, Continuous fun t => ∑ j,
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) := fun i =>
    continuous_finsetSum _ fun j _ => cL i j
  have cS : Continuous fun t => ∑ i, ∑ j,
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) :=
    continuous_finsetSum _ fun i _ => cLi i
  have cDn : Continuous fun t => -∑ k, p.D k * ω t k ^ 2 := cD.neg
  have cS2 : Continuous fun t => (∑ i, ∑ j,
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j))) / 2 := cS.div_const 2
  have cF : Continuous fun t => -∑ k, p.D k * ω t k ^ 2 + (∑ i, ∑ j,
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j))) / 2 := cDn.add cS2
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_swingEnergy p hsym hθ hω heq t) (cF.intervalIntegrable _ _),
    intervalIntegral.integral_add (cDn.intervalIntegrable _ _) (cS2.intervalIntegrable _ _),
    intervalIntegral.integral_neg, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum fun k _ => (cDk k).intervalIntegrable _ _,
    intervalIntegral.integral_finsetSum fun i _ => (cLi i).intervalIntegrable _ _]
  have hL : ∀ i, ∫ t in t₀..t₁, ∑ j,
      -((Bt t i j - p.B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) =
        ∑ j, lineWork Bt p.B θ ω i j t₀ t₁ := fun i => by
    rw [intervalIntegral.integral_finsetSum fun j _ => (cL i j).intervalIntegrable _ _]
    rfl
  simp only [intervalIntegral.integral_const_mul, hL]

@[tmio M, powerlib_domain] private theorem integral_sin_mul {θ ω : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hωc : Continuous ω) (c : ℝ) (i j : Fin (n + 1))
    (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, c * Real.sin (θ t i - θ t j) * (ω t i - ω t j) =
      -(c * (Real.cos (θ t₁ i - θ t₁ j) - Real.cos (θ t₀ i - θ t₀ j))) := by
  have hθc := continuous_of_hasDerivAt hθ
  have hd : ∀ t, HasDerivAt (fun s => -(c * Real.cos (θ s i - θ s j)))
      (c * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) t := by
    intro t
    have h := ((((hasDerivAt_pi.mp (hθ t) i).sub (hasDerivAt_pi.mp (hθ t) j)).cos).const_mul
      c).neg
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun t => c * Real.sin (θ t i - θ t j) * (ω t i - ω t j) :=
    (continuous_const.mul (Real.continuous_sin.comp (((continuous_apply i).comp hθc).sub
      ((continuous_apply j).comp hθc)))).mul
      (((continuous_apply i).comp hωc).sub ((continuous_apply j).comp hωc))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  ring

/-- A line with constant coupling `c` on the window contributes an exact differential:
`W_ij = (c − B_ij)(cos(θ_i − θ_j)(t₁) − cos(θ_i − θ_j)(t₀))`. -/
@[tmio M, powerlib_domain] theorem lineWork_const {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {θ ω : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hωc : Continuous ω) {i j : Fin (n + 1)} {c t₀ t₁ : ℝ}
    (hc : ∀ t ∈ uIcc t₀ t₁, Bt t i j = c) :
    lineWork Bt B θ ω i j t₀ t₁ = (c - B i j) *
      (Real.cos (θ t₁ i - θ t₁ j) - Real.cos (θ t₀ i - θ t₀ j)) := by
  rw [lineWork, intervalIntegral.integral_congr
    (g := fun t => -((c - B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j)))
    (fun t ht => by simp only [hc t ht]), intervalIntegral.integral_neg,
    integral_sin_mul hθ hωc, neg_neg]

/-- **Measurement reading.** With the flow of the line `P_ij(t) = B_ij(t) sin(θ_i − θ_j)` (from `i`
to `j`), `W_ij = −∫ P_ij (ω_i − ω_j) − B_ij [cos(θ_i − θ_j)]_{t₀}^{t₁}`; over a window on which the
angles return, `W_ij = −∫ P_ij (ω_i − ω_j)`: the line's flow times its angle-difference rate
`Δδ̇_i − Δδ̇_j`, without knowing the nominal coupling or the modulation. -/
@[tmio M, powerlib_domain] theorem lineWork_eq_flow
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {θ ω : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hωc : Continuous ω) (i j : Fin (n + 1)) (t₀ t₁ : ℝ) :
    lineWork Bt B θ ω i j t₀ t₁ =
      -(∫ t in t₀..t₁, Bt t i j * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) -
        B i j * (Real.cos (θ t₁ i - θ t₁ j) - Real.cos (θ t₀ i - θ t₀ j)) := by
  have hθc := continuous_of_hasDerivAt hθ
  have cs : Continuous fun t => Real.sin (θ t i - θ t j) * (ω t i - ω t j) :=
    (Real.continuous_sin.comp (((continuous_apply i).comp hθc).sub
      ((continuous_apply j).comp hθc))).mul
      (((continuous_apply i).comp hωc).sub ((continuous_apply j).comp hωc))
  have c1 : Continuous fun t => -(Bt t i j * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) :=
    ((hBt.matrix_elem i j).mul cs).neg.congr fun t => by
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
  have c2 : Continuous fun t => B i j * Real.sin (θ t i - θ t j) * (ω t i - ω t j) :=
    ((continuous_const : Continuous fun _ : ℝ => B i j).mul cs).congr fun t => by
      simp only [Pi.mul_apply]
      ring
  have hsplit : (fun t => -((Bt t i j - B i j) * Real.sin (θ t i - θ t j) * (ω t i - ω t j))) =
      fun t => -(Bt t i j * Real.sin (θ t i - θ t j) * (ω t i - ω t j)) +
        B i j * Real.sin (θ t i - θ t j) * (ω t i - ω t j) := by
    funext t; ring
  rw [lineWork, hsplit, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
    (c2.intervalIntegrable _ _), intervalIntegral.integral_neg, integral_sin_mul hθ hωc]
  ring

/-! ## Attribution on a sustained oscillation -/

/-- **The modulated lines inject the dissipated energy.** Over a window on which the motion
returns (`θ(t₁) = θ(t₀)`, `ω(t₁) = ω(t₀)`: a period of a `T`- or `2T`-periodic oscillation),
`½ Σ_i Σ_j W_ij = Σ_k D_k ∫ ω_k²`, and every line with constant coupling on the window has
`W_ij = 0`. -/
@[tmio M, powerlib_domain] theorem sum_lineWork_eq_dissipation (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    (hsym : ∀ t i j, Bt t i j = Bt t j i) {θ ω α : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    {t₀ t₁ : ℝ} (hθ₁ : θ t₁ = θ t₀) (hω₁ : ω t₁ = ω t₀) :
    (∑ i, ∑ j, lineWork Bt p.B θ ω i j t₀ t₁) / 2 = ∑ k, p.D k * ∫ t in t₀..t₁, ω t k ^ 2 ∧
      ∀ i j, (∀ t ∈ uIcc t₀ t₁, Bt t i j = Bt t₀ i j) → lineWork Bt p.B θ ω i j t₀ t₁ = 0 := by
  refine ⟨?_, fun i j hc => ?_⟩
  · have h := swing_energy_balance p hBt hsym hθ hω heq t₀ t₁
    have hE : swingEnergy p θ ω t₁ = swingEnergy p θ ω t₀ := by simp only [swingEnergy, hθ₁, hω₁]
    linarith
  · rw [lineWork_const hθ (continuous_of_hasDerivAt hω) hc, hθ₁, sub_self, mul_zero]

/-- **Line source attribution.** On a sustained oscillation (a returning window `t₀ < t₁` with
some machine moving, `ω(t) ≠ 0` at some instant), some line injects positive energy
`W_ij > 0`, and every such line is modulated on the window. -/
@[tmio M, powerlib_domain] theorem exists_line_source (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    (hsym : ∀ t i j, Bt t i j = Bt t j i) {θ ω α : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    {t₀ t₁ : ℝ} (h01 : t₀ < t₁) (hθ₁ : θ t₁ = θ t₀) (hω₁ : ω t₁ = ω t₀)
    (hmove : ∃ t ∈ Icc t₀ t₁, ω t ≠ 0) :
    ∃ i j, 0 < lineWork Bt p.B θ ω i j t₀ t₁ ∧ ∃ t ∈ uIcc t₀ t₁, Bt t i j ≠ Bt t₀ i j := by
  obtain ⟨hsum, hconst⟩ := sum_lineWork_eq_dissipation p hBt hsym hθ hω heq hθ₁ hω₁
  have hωc := continuous_of_hasDerivAt hω
  obtain ⟨s, hs, hs0⟩ := hmove
  obtain ⟨k, hk⟩ : ∃ k, ω s k ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (funext h)
  have hint : ∀ k, 0 ≤ ∫ t in t₀..t₁, ω t k ^ 2 := fun k =>
    intervalIntegral.integral_nonneg h01.le fun t _ => sq_nonneg _
  have hpos : 0 < ∫ t in t₀..t₁, ω t k ^ 2 :=
    intervalIntegral.integral_pos h01 (((continuous_apply k).comp hωc).pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨s, hs, by positivity⟩
  have hdiss : 0 < ∑ k, p.D k * ∫ t in t₀..t₁, ω t k ^ 2 :=
    Finset.sum_pos' (fun k _ => mul_nonneg (p.D_pos k).le (hint k))
      ⟨k, Finset.mem_univ _, mul_pos (p.D_pos k) hpos⟩
  rw [← hsum] at hdiss
  by_contra hno
  push Not at hno
  have hle : ∀ i j, lineWork Bt p.B θ ω i j t₀ t₁ ≤ 0 := by
    intro i j
    by_contra hgt
    push Not at hgt
    by_cases hc : ∀ t ∈ uIcc t₀ t₁, Bt t i j = Bt t₀ i j
    · exact hgt.ne' (hconst i j hc)
    · push Not at hc
      obtain ⟨t, ht, hne⟩ := hc
      exact hne (hno i j hgt t ht)
  have : ∑ i, ∑ j, lineWork Bt p.B θ ω i j t₀ t₁ ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hle i j
  linarith

/-- The DEF of machine `k`: `DEF_k = −D_k ∫ ω_k² − (M_k/2)[ω_k²]_{t₀}^{t₁}`. -/
@[tmio M, powerlib_domain] theorem genDEF_eq (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    {θ ω α : ℝ → Fin (n + 1) → ℝ} (hθ : ∀ t, HasDerivAt θ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    (k : Fin (n + 1)) (t₀ t₁ : ℝ) :
    genDEF Bt p.P θ ω k t₀ t₁ =
      -(p.D k * ∫ t in t₀..t₁, ω t k ^ 2) - p.M k / 2 * (ω t₁ k ^ 2 - ω t₀ k ^ 2) := by
  have hωc := continuous_of_hasDerivAt hω
  have cω : Continuous fun t => ω t k ^ 2 := ((continuous_apply k).comp hωc).pow 2
  have hd : ∀ t, HasDerivAt (fun s => -(p.D k * ∫ τ in t₀..s, ω τ k ^ 2) - p.M k / 2 * ω s k ^ 2)
      ((powerInjection (Bt t) (θ t) k - p.P k) * ω t k) t := by
    intro t
    have h := ((cω.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_mul (p.D k)).neg.sub
      (((hasDerivAt_pi.mp (hω t) k).pow 2).const_mul (p.M k / 2))
    convert h using 1
    push_cast
    linear_combination ω t k * heq t k
  have hcont : Continuous fun t => (powerInjection (Bt t) (θ t) k - p.P k) * ω t k := by
    have hθc := continuous_of_hasDerivAt hθ
    have : Continuous fun t => powerInjection (Bt t) (θ t) k := by
      simp only [powerInjection]
      exact continuous_finsetSum _ fun j _ => (hBt.matrix_elem k j).mul
        (Real.continuous_sin.comp (((continuous_apply k).comp hθc).sub
          ((continuous_apply j).comp hθc)))
    exact (this.sub continuous_const).mul ((continuous_apply k).comp hωc)
  rw [genDEF, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _), intervalIntegral.integral_same]
  ring

/-- **DEF on a parametric oscillation of the network.** Over a returning window every machine has
`DEF_k = −D_k ∫ ω_k² ≤ 0` (every machine absorbs oscillation energy: the DEF rule finds no source
among the machines), and the machine DEFs add up to `−½ Σ_i Σ_j W_ij`, the energy the modulated
lines inject. -/
@[tmio M, powerlib_domain] theorem genDEF_parametric (p : Params n)
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hBt : Continuous Bt)
    (hsym : ∀ t i j, Bt t i j = Bt t j i) {θ ω α : ℝ → Fin (n + 1) → ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, HasDerivAt ω (α t) t)
    (heq : ∀ t k, p.M k * α t k + p.D k * ω t k + powerInjection (Bt t) (θ t) k = p.P k)
    {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hθ₁ : θ t₁ = θ t₀) (hω₁ : ω t₁ = ω t₀) :
    (∀ k, genDEF Bt p.P θ ω k t₀ t₁ = -(p.D k * ∫ t in t₀..t₁, ω t k ^ 2)) ∧
      (∀ k, genDEF Bt p.P θ ω k t₀ t₁ ≤ 0) ∧
      ∑ k, genDEF Bt p.P θ ω k t₀ t₁ = -((∑ i, ∑ j, lineWork Bt p.B θ ω i j t₀ t₁) / 2) := by
  have hk : ∀ k, genDEF Bt p.P θ ω k t₀ t₁ = -(p.D k * ∫ t in t₀..t₁, ω t k ^ 2) := fun k => by
    rw [genDEF_eq p hBt hθ hω heq, hω₁, sub_self, mul_zero, sub_zero]
  refine ⟨hk, fun k => ?_, ?_⟩
  · rw [hk, neg_nonpos]
    exact mul_nonneg (p.D_pos k).le
      (intervalIntegral.integral_nonneg h01 fun t _ => sq_nonneg _)
  · rw [(sum_lineWork_eq_dissipation p hBt hsym hθ hω heq hθ₁ hω₁).1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hk k

/-! ## The linearization is an element model with one branch element per line -/

/-- **Linearization.** At any angle profile `θ*` the Jacobian `K(t)` of the power injections of the
modulated network (`hasFDerivAt_powerInjection`: the Laplacian of `B_ij(t) cos(θ*_i − θ*_j)`) is
the element model `K₀ + Σ` of its branch and shunt elements (`stiffness_branchShunt`) with
`K₀` the Jacobian of the nominal network; the branch `(i, j)`, `i ≠ j`, has the parameter
`(B_ij(t) − B_ij) cos(θ*_i − θ*_j)/2` and every shunt the parameter `0`. A branch element is
therefore modulated exactly when its line is modulated and `cos(θ*_i − θ*_j) ≠ 0`. -/
@[tmio M, powerlib_domain] theorem linearization_branch
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hsym : ∀ t i j, Bt t i j = Bt t j i) (hB : ∀ i j, B i j = B j i) (θs : Fin (n + 1) → ℝ)
    (t : ℝ) :
    laplacian (flowWeights (Bt t) θs) = stiffness (laplacian (flowWeights B θs)) branchShunt
        (branchShuntParam (fun t => laplacian (flowWeights (Bt t) θs))
          (laplacian (flowWeights B θs))) t ∧
      (∀ i j, i ≠ j → branchShuntParam (fun t => laplacian (flowWeights (Bt t) θs))
          (laplacian (flowWeights B θs)) (.inl (i, j)) t =
        (Bt t i j - B i j) * Real.cos (θs i - θs j) / 2) ∧
      ∀ i, branchShuntParam (fun t => laplacian (flowWeights (Bt t) θs))
          (laplacian (flowWeights B θs)) (.inr i) t = 0 := by
  have hW : ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), (∀ i j, A i j = A j i) →
      ∀ i j, flowWeights A θs i j = flowWeights A θs j i := fun A hA i j => by
    simp only [flowWeights, Matrix.of_apply, hA i j, ← Real.cos_neg (θs i - θs j), neg_sub]
  refine ⟨(stiffness_branchShunt (fun s => laplacian_transpose (hW _ (hsym s)))
    (laplacian_transpose (hW B hB)) t).symm, fun i j hij => ?_, fun i => ?_⟩
  · simp only [branchShuntParam, Matrix.sub_apply, laplacian_apply, hij, ↓reduceIte, flowWeights,
      Matrix.of_apply]
    ring
  · simp only [branchShuntParam, Matrix.sub_apply, Finset.sum_sub_distrib]
    have h0 : ∀ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ∑ j, laplacian W i j = 0 := fun W => by
      simp only [laplacian_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, sub_self]
    rw [h0, h0, sub_zero]

/-- An unloaded modulated line forces nothing: if every modulated line is unloaded at `θ*`
(`B_ij(t) ≠ B_ij → θ*_i = θ*_j`), the injections at `θ*` are the nominal ones, so the linearization
about a nominal equilibrium `θ*` is the unforced element model `M ẍ + D ẋ + K(t) x = 0`; a loaded
modulated line adds the forcing `−Σ_j (B_kj(t) − B_kj) sin(θ*_k − θ*_j)` at its ends. -/
@[tmio M, powerlib_domain] theorem powerInjection_of_unloaded
    {Bt : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {θs : Fin (n + 1) → ℝ} (t : ℝ) :
    powerInjection (Bt t) θs = powerInjection B θs + powerInjection (Bt t - B) θs ∧
      ((∀ i j, Bt t i j ≠ B i j → θs i = θs j) →
        powerInjection (Bt t) θs = powerInjection B θs) := by
  have h1 : powerInjection (Bt t) θs = powerInjection B θs + powerInjection (Bt t - B) θs := by
    funext k
    rw [Pi.add_apply, ← powerInjection_sub]
    ring
  refine ⟨h1, fun hu => ?_⟩
  rw [h1, add_eq_left]
  funext k
  simp only [powerInjection, Matrix.sub_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : Bt t k j = B k j
  · rw [h, sub_self, zero_mul]
  · rw [hu k j h, sub_self, Real.sin_zero, mul_zero]

/-! ## Two machines and a modulated line: exact values -/

/-- **Two machines, one modulated line, exact values.** Machines with inertias `M₁, M₂ > 0` and
dampings `D_k = κω M_k` (`0 < κ < 4`, `ω > 0`) joined by a line with coupling
`B₁₂(t) = μ_r q(t)` (`μ_r = M₁M₂/(M₁ + M₂)`, `q = hillPump ω κ`), unloaded (`θ* = 0`, `P = 0`):
the Jacobian of the injections is the element model with the single branch `b = (1, −1)`, the
motion `x = (M₂ y, −M₁ y)/(M₁ + M₂)`, `y = hillSol ω κ`, solves the linearization
`diag(M) ẍ + diag(D) ẋ + K(t) x = 0` and is `(π/ω)`-antiperiodic. Over `[0, π/ω]` the line injects
`W = κω μ_r π (32 + 5κ²) ω/64 > 0`, read from the line flow as `−∫ P₁₂ (ẋ₁ − ẋ₂)`; the machines'
DEFs are `−M₂ W/(M₁ + M₂)` and `−M₁ W/(M₁ + M₂)`: both machines absorb, in the ratio of the other
machine's inertia, and the DEF rule names no source. -/
@[tmio M, powerlib_domain] theorem twoMachine_exact {M₁ M₂ ω κ : ℝ} (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hω : 0 < ω) (hκ0 : 0 < κ) (hκ : κ < 4) :
    let μr := M₁ * M₂ / (M₁ + M₂)
    let b : Unit → Fin 2 → ℝ := fun _ => ![1, -1]
    let q : Unit → ℝ → ℝ := fun _ t => μr * hillPump ω κ t
    let x : ℝ → Fin 2 → ℝ := fun t =>
      ![M₂ / (M₁ + M₂) * hillSol ω κ t, -(M₁ / (M₁ + M₂) * hillSol ω κ t)]
    let v : ℝ → Fin 2 → ℝ := fun t =>
      ![M₂ / (M₁ + M₂) * hillVel ω κ t, -(M₁ / (M₁ + M₂) * hillVel ω κ t)]
    let a : ℝ → Fin 2 → ℝ := fun t =>
      ![M₂ / (M₁ + M₂) * hillAcc ω κ t, -(M₁ / (M₁ + M₂) * hillAcc ω κ t)]
    let T := Real.pi / ω
    let W := κ * ω * μr * (Real.pi * (32 + 5 * κ ^ 2) * ω / 64)
    (∀ t, laplacian (flowWeights (Matrix.of fun i j : Fin 2 => if i = j then 0 else
        μr * hillPump ω κ t) 0) = stiffness 0 b q t) ∧
      (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
      (∀ t, diagonal ![M₁, M₂] *ᵥ a t + diagonal ![κ * ω * M₁, κ * ω * M₂] *ᵥ v t +
        stiffness 0 b q t *ᵥ x t = 0) ∧
      x T = (-1 : ℝ) • x 0 ∧ v T = (-1 : ℝ) • v 0 ∧
      work (q ()) (b ()) x v 0 T = W ∧ 0 < W ∧
      work (q ()) (b ()) x v 0 T =
        -∫ t in (0 : ℝ)..T, μr * hillPump ω κ t * (x t 0 - x t 1) * (v t 0 - v t 1) ∧
      nodeDEF (stiffness 0 b q) x v 0 0 T = -(M₂ / (M₁ + M₂) * W) ∧
      nodeDEF (stiffness 0 b q) x v 1 0 T = -(M₁ / (M₁ + M₂) * W) := by
  intro μr b q x v a T W
  obtain ⟨hd1, hd2, heqH, hpc, -, hantS, hantV, hJ⟩ := hill_exact hω hκ0.le hκ
  have hs : M₁ + M₂ ≠ 0 := by positivity
  have h1 : M₂ / (M₁ + M₂) + M₁ / (M₁ + M₂) = 1 := by
    field_simp
    ring
  have hbv : ∀ y : Fin 2 → ℝ, b () ⬝ᵥ y = y 0 - y 1 := fun y => by
    simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hK : ∀ t, stiffness 0 b q t = !![μr * hillPump ω κ t, -(μr * hillPump ω κ t);
      -(μr * hillPump ω κ t), μr * hillPump ω κ t] := fun t => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stiffness, b, q, vecMulVec]
  have hx : ∀ t, HasDerivAt x (v t) t := fun t => by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [x, v] using (hd1 t).const_mul (M₂ / (M₁ + M₂))
    · simpa [x, v, neg_mul] using (hd1 t).const_mul (-(M₁ / (M₁ + M₂)))
  have hv : ∀ t, HasDerivAt v (a t) t := fun t => by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [v, a] using (hd2 t).const_mul (M₂ / (M₁ + M₂))
    · simpa [v, a, neg_mul] using (hd2 t).const_mul (-(M₁ / (M₁ + M₂)))
  have heq : ∀ t, diagonal ![M₁, M₂] *ᵥ a t + diagonal ![κ * ω * M₁, κ * ω * M₂] *ᵥ v t +
      stiffness 0 b q t *ᵥ x t = 0 := fun t => by
    rw [hK]
    ext i
    fin_cases i
    · simp [x, v, a, mulVec, dotProduct, Fin.sum_univ_two, μr]
      linear_combination (M₁ * (M₂ / (M₁ + M₂))) * heqH t +
        (M₁ * (M₂ / (M₁ + M₂)) * hillPump ω κ t * hillSol ω κ t) * h1
    · simp [x, v, a, mulVec, dotProduct, Fin.sum_univ_two, μr]
      linear_combination (-(M₂ * (M₁ / (M₁ + M₂)))) * heqH t -
        (M₂ * (M₁ / (M₁ + M₂)) * hillPump ω κ t * hillSol ω κ t) * h1
  have hxT : x T = (-1 : ℝ) • x 0 := by
    have h := hantS 0
    rw [zero_add] at h
    ext i
    fin_cases i <;> simp [x, T, h]
  have hvT : v T = (-1 : ℝ) • v 0 := by
    have h := hantV 0
    rw [zero_add] at h
    ext i
    fin_cases i <;> simp [v, T, h]
  have hqc : ∀ e, Continuous (q e) := fun _ => continuous_const.mul hpc
  have hdiag : ∀ m : Fin 2 → ℝ, (diagonal m)ᵀ = diagonal m := fun m => diagonal_transpose m
  have hW := sum_work_eq_dissipation (hdiag _) (transpose_zero) hx hv hqc heq
    (μ := -1) (by norm_num) hxT hvT
  rw [Fintype.sum_unique] at hW
  have hdis : dissipation (diagonal ![κ * ω * M₁, κ * ω * M₂]) v 0 T = W := by
    have hpt : ∀ t, v t ⬝ᵥ (diagonal ![κ * ω * M₁, κ * ω * M₂] *ᵥ v t) =
        κ * ω * μr * hillVel ω κ t ^ 2 := fun t => by
      simp only [v, μr, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      ring
    simp only [dissipation, hpt, intervalIntegral.integral_const_mul, T, hJ, W]
  have hWW : work (q ()) (b ()) x v 0 T = W := by
    rw [show (default : Unit) = () from rfl] at hW
    rw [hW, hdis]
  have hDEF := (nodeDEF_parametric (m := ![M₁, M₂]) (d := ![κ * ω * M₁, κ * ω * M₂])
    transpose_zero hqc hx hv heq (μ := -1) (by norm_num) hxT hvT).1
  have hv0 : ∫ t in (0 : ℝ)..T, v t 0 ^ 2 =
      (M₂ / (M₁ + M₂)) ^ 2 * (Real.pi * (32 + 5 * κ ^ 2) * ω / 64) := by
    simp only [v, Matrix.cons_val_zero, mul_pow, intervalIntegral.integral_const_mul, T, hJ]
  have hv1 : ∫ t in (0 : ℝ)..T, v t 1 ^ 2 =
      (M₁ / (M₁ + M₂)) ^ 2 * (Real.pi * (32 + 5 * κ ^ 2) * ω / 64) := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, neg_sq, mul_pow,
      intervalIntegral.integral_const_mul, T, hJ]
  refine ⟨fun t => ?_, hx, hv, heq, hxT, hvT, hWW, by positivity, ?_, ?_, ?_⟩
  · rw [hK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [laplacian_apply, flowWeights, Fin.sum_univ_two]
  · have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
    rw [work_eq_flow (hx := hx) hvc (hqc ()) (k := 0) (P := fun t => (0 + q () t) *
      (b () ⬝ᵥ x t)) (fun t => rfl), zero_div, zero_mul, add_zero]
    simp only [hbv, zero_add, q]
  · rw [hDEF 0, hv0]
    simp only [W, μr, Matrix.cons_val_zero]
    field_simp
  · rw [hDEF 1, hv1]
    simp only [W, μr, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp

end powerlib.Network.Swing.ParametricSource
