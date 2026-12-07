import theorem.ParametricResonance.EnergyBalance

/-! # Source attribution of a parametric oscillation in a linear network

Which element of a network pumps a sustained oscillation? For `M ẍ + D ẋ + K(t) x = u` with the
element model `K(t) = K₀ + Σ_e p_e(t) b_e b_eᵀ` (element `e`: incidence vector `b_e`, parameter
waveform `p_e`) the reference energy `E = ½ ẋᵀMẋ + ½ xᵀK₀x` obeys
`Ė = uᵀẋ − ẋᵀDẋ − Σ_e p_e (b_eᵀx)(b_eᵀẋ)`. The energy injected by element `e` over `[t₀, t₁]` is
`W_e = −∫ p_e (b_eᵀx)(b_eᵀẋ)`. A constant element contributes an exact differential, so over a
window on which the solution returns (`x(t₁) = μ x(t₀)`, `ẋ(t₁) = μ ẋ(t₀)`, `μ = ±1`: a period
of a periodic, antiperiodic or `2T`-periodic oscillation) only the modulated elements inject
energy, and together they inject exactly the dissipated energy `∫ ẋᵀDẋ`. With positive
dissipation some modulated element has `W_e > 0`: that element is the source. The dissipating
energy flow (DEF) of a node, `∫ (K(t)x)_k ẋ_k`, locates a forced source (positive at the forced
node) but on a parametric oscillation it is `−d_k ∫ ẋ_k² ≤ 0` at every node: the DEF rule finds
no source, and the branch quantity `W_e` corrects it.

Scope.
* Linear time-varying second-order systems `M ẍ + D ẋ + K(t) x = u(t)` on `Fin n → ℝ`, continuous
  time, constant real matrices `M`, `D`, `K₀`; the solution `x` is globally differentiable with
  velocity `v` and acceleration `a` written out in the statements. The energy balance needs only
  `Mᵀ = M`, `K₀ᵀ = K₀` (no definiteness); the attribution statements need the solution to return
  over the window (Floquet multiplier `μ` real, `μ² = 1`, or `μ² ≥ 1` for a growing mode).
  Positivity `M ≻ 0`, `D ⪰ 0` is not needed for the identities; `dissipation_pos` turns `D ⪰ 0`
  and one instant of dissipating motion into positive dissipation.
* Element model: finitely many rank-one elements with continuous parameter waveforms; every
  symmetric continuous `K(t)` is one, with the branch elements `e_i − e_j` and the shunt elements
  `e_i` of `K(t) − K₀` (`stiffness_branchShunt`). Reciprocity (`K(t)` symmetric) cannot be dropped
  (`circulatory_sustained`).
* DEF statements: diagonal inertia and damping `diag(m)`, `diag(d)` (one inertia and one damping
  coefficient per node, as in the swing equation), node DEF `∫ (K(t)x)_k ẋ_k`.
* Pure analysis: no model family; the network instance is
  `theorem/PowerSystem/Network/Swing/ParametricSource.lean`.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1 (energy mechanism of
natural and forced oscillations), §3.3 (eqs. (3-8)–(3-12): the electrical power `ΔP_e,i` of a
generator split into synchronizing and damping parts and read against `Δω_i` — the per-node
quantity `∫ ΔP_e,i Δω_i` is the DEF), §4 (the test-case library of the Oscillation Source Location
Task Force, Maslennikov et al. 2016, for "locating sources of forced oscillations") and §6 (source
location methods left to future work); ENTSO-E/WindEurope Technical Group on Forced Oscillations
Report (2 July 2026) (forced oscillations from converter-connected plants). The dissipating energy
flow method: L. Chen, Y. Min, W. Hu, "An energy-based method for location of power system
oscillation source", IEEE Trans. Power Syst. 28 (2013); S. Maslennikov et al., "Dissipating energy
flow method for locating the source of sustained oscillations", Int. J. Electr. Power Energy Syst.
88 (2017). Parametric pumping: Landau–Lifshitz, Mechanics §27.

Results.
* `stiffness`, `stiffness_mulVec`, `dotProduct_stiffness_sub`, `continuous_stiffness` — the element
  model and the power of the modulation `ẋᵀ(K(t) − K₀)x = Σ_e p_e (b_eᵀx)(b_eᵀẋ)`.
* `energy`, `work`, `dissipation`, `supply`, `hasDerivAt_energy`, `energy_balance_general`,
  `energy_balance` — `Ė = uᵀẋ − ẋᵀDẋ − ẋᵀ(K(t) − K₀)x` for any `K(t)`, and on every interval
  `E(t₁) − E(t₀) = ∫ uᵀẋ − ∫ ẋᵀDẋ + Σ_e W_e`.
* `work_const`, `work_add`, `work_add_const`, `modulated_of_work_ne_zero`, `work_eq_pump` — a
  constant element has `W = −(c/2)[(βᵀx)²]`; the work is linear in the waveform and invariant under
  constant shifts when `(βᵀx)²` returns (the split of the constant stiffness between `K₀` and the
  elements does not matter); an element with `W ≠ 0` on such a window is modulated; integrated by
  parts `W = ½ ∫ q̇ (βᵀx)² − ½ [q (βᵀx)²]` (the pump work of `EnergyBalance`, per element).
* `energy_smul`, `energy_nonneg`, `work_const_floquet`, `sum_work_floquet` — on a Floquet window
  `E(t₁) = μ² E(t₀)`, a constant element has `W = −(c/2)(μ² − 1)(βᵀx(t₀))²` and
  `Σ_e W_e = ∫ ẋᵀDẋ + (μ² − 1) E(t₀)`.
* `sum_work_eq_dissipation`, `sum_work_modulated`, `exists_modulated_source`, `exists_source` —
  the attribution theorem: for `μ² = 1`, `Σ_e W_e = Σ_{e modulated} W_e = ∫ ẋᵀDẋ`; with positive
  dissipation some element has `W_e > 0` and every such element is modulated; with port inputs,
  either some port supplies `∫ u_k ẋ_k > 0` or some modulated element injects energy.
* `exists_modulated_source_floquet` — the growing-mode version (`μ² ≥ 1`, nonnegative parameters at
  `t₀`, `∫ ẋᵀDẋ + (μ² − 1) E(t₀) > 0`).
* `dissipation_pos` — `D ⪰ 0` and one instant with `ẋᵀDẋ > 0` give positive dissipation.
* `work_eq_flow` — measurement reading: if the branch flow is `P = (k + q) βᵀx` (nominal stiffness
  `k`), `W = −∫ P βᵀẋ + (k/2)[(βᵀx)²]`, i.e. `W = −∫ P βᵀẋ` from the branch flow and the branch
  velocity on a returning window, without knowing `k` or the waveform `q`.
* `nodeDEF`, `nodeDEF_eq`, `sum_nodeDEF`, `integral_dotProduct_mulVec`, `sum_nodeDEF_stiffness` —
  `DEF_k = ∫ u_k ẋ_k − d_k ∫ ẋ_k² − (m_k/2)[ẋ_k²]`, `Σ_k DEF_k = ∫ ẋᵀK(t)x`
  `= ½[xᵀK₀x] − Σ_e W_e`.
* `nodeDEF_parametric`, `nodeDEF_parametric_nonpos`, `nodeDEF_forced` — on a returning window of a
  parametric oscillation `DEF_k = −d_k ∫ ẋ_k² ≤ 0` at every node and `Σ_k DEF_k = −∫ ẋᵀDẋ`; on a
  forced oscillation (constant `K₀`, input at node `s` only) `DEF_s = Σ_{k ≠ s} d_k ∫ ẋ_k²`.
* `branchShunt`, `branchShuntParam`, `stiffness_branchShunt` — every symmetric `K(t)` is an
  element model.
* `circulatory_sustained`, `growing_const_work` — the boundaries (see Corrections).
* `hillSol`, `hillVel`, `hillAcc`, `hillPump`, `hill_exact` — an exact sustained parametric
  oscillation: `y = cos ωt (1 + (κ/2) sin ωt cos ωt)` solves `ÿ + κω ẏ + q(t) y = 0` with a
  continuous `(π/ω)`-periodic `q`, `y`, `ẏ` are `(π/ω)`-antiperiodic (half-frequency response) and
  `∫₀^{π/ω} ẏ² = π (32 + 5κ²) ω / 64` (`0 ≤ κ < 4`).

Corrections.
* TR-110 contains no DEF formula: §3.3 classifies natural against forced oscillations per generator
  from the phase angle between `ΔP_e,i` and `Δω_i`, and §4/§6 defer source location to the task
  force's library and future work. The DEF reading `∫ ΔP_e,i Δω_i` locates a forced source
  (`nodeDEF_forced`) but on a parametric oscillation every node with `d_k ≥ 0` is a sink
  (`nodeDEF_parametric_nonpos`): the energy enters through a modulated branch, visible only to the
  branch quantity `W_e` (`work_eq_flow`); the DEF deficit `Σ_k DEF_k = −Σ_e W_e` is the energy the
  modulated elements inject (`sum_nodeDEF_stiffness`).
* "A constant element does no work over a period" holds on windows with `μ² = 1` only: on a growing
  mode a constant negative element (`p = −1`) injects `(e^{2T} − 1)/2 > 0` (`growing_const_work`),
  so the growing-mode attribution asks for nonnegative parameters at `t₀`.
* The attribution needs reciprocity: with a constant nonsymmetric (circulatory) stiffness and
  `D = d·1`, `d > 0`, a periodic oscillation is sustained with no modulated element
  (`circulatory_sustained`); `D ⪰ 0` and a constant symmetric `K` do not suffice for "no sustained
  oscillation" once `K` is not symmetric.
-/

noncomputable section
namespace powerlib.ParametricResonance.EnergyAttribution

open Matrix Set Function

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## The element model -/

/-- Stiffness of the element model, `K(t) = K₀ + Σ_e p_e(t) b_e b_eᵀ`: element `e` has the
incidence vector `b_e` and the parameter waveform `p_e`. -/
def stiffness (K₀ : Matrix (Fin n) (Fin n) ℝ) (b : ι → Fin n → ℝ) (p : ι → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  K₀ + ∑ e, p e t • vecMulVec (b e) (b e)

/-- `K(t) w = K₀ w + Σ_e p_e(t) (b_eᵀ w) b_e`. -/
@[tmio T, powerlib_foundation] theorem stiffness_mulVec (K₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : ι → Fin n → ℝ) (p : ι → ℝ → ℝ) (t : ℝ) (w : Fin n → ℝ) :
    stiffness K₀ b p t *ᵥ w = K₀ *ᵥ w + ∑ e, (p e t * (b e ⬝ᵥ w)) • b e := by
  rw [stiffness, add_mulVec, sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The power of the modulation: `wᵀ (K(t) − K₀) x = Σ_e p_e(t) (b_eᵀ x)(b_eᵀ w)`. -/
@[tmio T, powerlib_foundation] theorem dotProduct_stiffness_sub (K₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : ι → Fin n → ℝ) (p : ι → ℝ → ℝ) (t : ℝ) (x w : Fin n → ℝ) :
    w ⬝ᵥ ((stiffness K₀ b p t - K₀) *ᵥ x) = ∑ e, p e t * (b e ⬝ᵥ x) * (b e ⬝ᵥ w) := by
  rw [sub_mulVec, stiffness_mulVec, add_sub_cancel_left, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w (b e)]

@[tmio T, powerlib_foundation] theorem continuous_stiffness (K₀ : Matrix (Fin n) (Fin n) ℝ)
    (b : ι → Fin n → ℝ) {p : ι → ℝ → ℝ} (hp : ∀ e, Continuous (p e)) :
    Continuous (stiffness K₀ b p) :=
  continuous_const.add (continuous_finsetSum _ fun e _ => (hp e).smul continuous_const)

/-- Reference energy `E = ½ ẋᵀ M ẋ + ½ xᵀ K₀ x` (the stiffness of the unmodulated network). -/
def energy (M K₀ : Matrix (Fin n) (Fin n) ℝ) (x v : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  v t ⬝ᵥ (M *ᵥ v t) / 2 + x t ⬝ᵥ (K₀ *ᵥ x t) / 2

/-- Energy injected over `[t₀, t₁]` by an element with incidence vector `β` and parameter waveform
`q`: `W = −∫ q (βᵀx)(βᵀẋ)` (`v` the velocity `ẋ`). -/
def work (q : ℝ → ℝ) (β : Fin n → ℝ) (x v : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, -(q t * (β ⬝ᵥ x t) * (β ⬝ᵥ v t))

/-- Dissipated energy `∫ ẋᵀ D ẋ` over `[t₀, t₁]`. -/
def dissipation (D : Matrix (Fin n) (Fin n) ℝ) (v : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, v t ⬝ᵥ (D *ᵥ v t)

/-- Energy supplied by the port inputs, `∫ uᵀ ẋ` over `[t₀, t₁]`. -/
def supply (u v : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, u t ⬝ᵥ v t

@[tmio T, powerlib_foundation] private theorem dotProduct_mulVec_symm
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (w z : Fin n → ℝ) :
    w ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

@[tmio T, powerlib_foundation] private theorem hasDerivAt_dotProduct_left (β : Fin n → ℝ)
    {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => β ⬝ᵥ x s) (β ⬝ᵥ x') t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp hx i).const_mul (β i)
  simpa only [dotProduct] using h

/-! ## The energy balance -/

/-- Power balance of `M ẍ + D ẋ + K(t) x = u` for any matrix family `K(t)` and symmetric `M`,
`K₀`: `Ė = uᵀẋ − ẋᵀDẋ − ẋᵀ(K(t) − K₀)x`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_energy {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {x v a u : ℝ → Fin n → ℝ} (hM : Mᵀ = M) (hK₀ : K₀ᵀ = K₀)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + K t *ᵥ x t = u t) (t : ℝ) :
    HasDerivAt (energy M K₀ x v)
      (u t ⬝ᵥ v t - v t ⬝ᵥ (D *ᵥ v t) - v t ⬝ᵥ ((K t - K₀) *ᵥ x t)) t := by
  have h1 := EnergyBalance.hasDerivAt_dotProduct_mulVec (Q := fun _ => M) (Q' := fun _ => 0)
    (hv t) (hv t) (fun i j => hasDerivAt_const t (M i j))
  have h2 := EnergyBalance.hasDerivAt_dotProduct_mulVec (Q := fun _ => K₀) (Q' := fun _ => 0)
    (hx t) (hx t) (fun i j => hasDerivAt_const t (K₀ i j))
  have h := (h1.div_const 2).add (h2.div_const 2)
  have hMa : M *ᵥ a t = u t - D *ᵥ v t - K t *ᵥ x t := by rw [← heq t]; abel
  convert h using 1
  · funext s
    simp only [energy, Pi.add_apply]
  · simp only [zero_mulVec, dotProduct_zero, add_zero]
    rw [dotProduct_mulVec_symm hM (a t) (v t), dotProduct_mulVec_symm hK₀ (x t) (v t), hMa]
    simp only [dotProduct_sub, sub_mulVec]
    rw [dotProduct_comm (v t) (u t)]
    ring

/-- The energy balance on an interval, any matrix family `K(t)`:
`E(t₁) − E(t₀) = ∫ uᵀẋ − ∫ ẋᵀDẋ − ∫ ẋᵀ(K(t) − K₀)x`. -/
@[tmio T, powerlib_foundation] theorem energy_balance_general {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {x v a u : ℝ → Fin n → ℝ} (hM : Mᵀ = M) (hK₀ : K₀ᵀ = K₀)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) (hK : Continuous K)
    (hu : Continuous u) (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + K t *ᵥ x t = u t) (t₀ t₁ : ℝ) :
    energy M K₀ x v t₁ - energy M K₀ x v t₀ = supply u v t₀ t₁ - dissipation D v t₀ t₁ -
      ∫ t in t₀..t₁, v t ⬝ᵥ ((K t - K₀) *ᵥ x t) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have c1 : Continuous fun t => u t ⬝ᵥ v t := hu.dotProduct hvc
  have c2 : Continuous fun t => v t ⬝ᵥ (D *ᵥ v t) :=
    hvc.dotProduct (continuous_const.matrix_mulVec hvc)
  have c3 : Continuous fun t => v t ⬝ᵥ ((K t - K₀) *ᵥ x t) :=
    hvc.dotProduct ((hK.sub continuous_const).matrix_mulVec hxc)
  have c12 : Continuous fun t => u t ⬝ᵥ v t - v t ⬝ᵥ (D *ᵥ v t) := c1.sub c2
  have c123 : Continuous fun t =>
      u t ⬝ᵥ v t - v t ⬝ᵥ (D *ᵥ v t) - v t ⬝ᵥ ((K t - K₀) *ᵥ x t) := c12.sub c3
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_energy hM hK₀ hx hv heq t) (c123.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c12.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  rfl

/-- The energy balance of the element model on an interval:
`E(t₁) − E(t₀) = ∫ uᵀẋ − ∫ ẋᵀDẋ + Σ_e W_e`. -/
@[tmio T, powerlib_foundation] theorem energy_balance {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a u : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e)) (hu : Continuous u)
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = u t) (t₀ t₁ : ℝ) :
    energy M K₀ x v t₁ - energy M K₀ x v t₀ =
      supply u v t₀ t₁ - dissipation D v t₀ t₁ + ∑ e, work (p e) (b e) x v t₀ t₁ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  rw [energy_balance_general hM hK₀ hx hv (continuous_stiffness K₀ b hp) hu heq]
  simp only [dotProduct_stiffness_sub]
  have ce : ∀ e, Continuous fun t => p e t * (b e ⬝ᵥ x t) * (b e ⬝ᵥ v t) := fun e =>
    ((hp e).mul (continuous_const.dotProduct hxc)).mul (continuous_const.dotProduct hvc)
  rw [intervalIntegral.integral_finsetSum fun e _ => (ce e).intervalIntegrable _ _]
  simp only [work, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  ring

/-! ## The work of one element -/

/-- A constant element contributes an exact differential: if `q = c` on `[t₀, t₁]` then
`W = −(c/2) ((βᵀx(t₁))² − (βᵀx(t₀))²)`. -/
@[tmio T, powerlib_foundation] theorem work_const {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q : ℝ → ℝ} {c t₀ t₁ : ℝ}
    (hq : ∀ t ∈ uIcc t₀ t₁, q t = c) (β : Fin n → ℝ) :
    work q β x v t₀ t₁ = -(c / 2 * ((β ⬝ᵥ x t₁) ^ 2 - (β ⬝ᵥ x t₀) ^ 2)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hcont : Continuous fun t => -(c * (β ⬝ᵥ x t) * (β ⬝ᵥ v t)) :=
    ((continuous_const.mul (continuous_const.dotProduct hxc)).mul
      (continuous_const.dotProduct hvc)).neg
  have hd : ∀ t, HasDerivAt (fun s => -(c / 2 * (β ⬝ᵥ x s) ^ 2))
      (-(c * (β ⬝ᵥ x t) * (β ⬝ᵥ v t))) t := by
    intro t
    convert (((hasDerivAt_dotProduct_left β (hx t)).pow 2).const_mul (c / 2)).neg using 1
    push_cast
    ring
  rw [work, intervalIntegral.integral_congr (g := fun t => -(c * (β ⬝ᵥ x t) * (β ⬝ᵥ v t)))
    (fun t ht => by simp only [hq t ht]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  ring

/-- Linearity of the work in the parameter waveform. -/
@[tmio T, powerlib_foundation] theorem work_add {x v : ℝ → Fin n → ℝ} (hxc : Continuous x)
    (hvc : Continuous v) {q₁ q₂ : ℝ → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (β : Fin n → ℝ) (t₀ t₁ : ℝ) :
    work (fun t => q₁ t + q₂ t) β x v t₀ t₁ = work q₁ β x v t₀ t₁ + work q₂ β x v t₀ t₁ := by
  have hc : ∀ q : ℝ → ℝ, Continuous q →
      Continuous fun t => -(q t * (β ⬝ᵥ x t) * (β ⬝ᵥ v t)) := fun q hq =>
    ((hq.mul (continuous_const.dotProduct hxc)).mul (continuous_const.dotProduct hvc)).neg
  rw [work, work, work, ← intervalIntegral.integral_add ((hc q₁ hq₁).intervalIntegrable _ _)
    ((hc q₂ hq₂).intervalIntegrable _ _)]
  congr 1
  funext t
  ring

/-- Gauge invariance: on a window over which `(βᵀx)²` returns to its initial value (a period of a
periodic or antiperiodic solution), adding a constant to the parameter does not change the work,
so the attribution does not depend on how the constant stiffness is split between `K₀` and the
elements. -/
@[tmio T, powerlib_foundation] theorem work_add_const {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q : ℝ → ℝ} (hq : Continuous q)
    {β : Fin n → ℝ} {t₀ t₁ : ℝ} (hy : (β ⬝ᵥ x t₁) ^ 2 = (β ⬝ᵥ x t₀) ^ 2) (c : ℝ) :
    work (fun t => q t + c) β x v t₀ t₁ = work q β x v t₀ t₁ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  rw [work_add hxc hvc hq continuous_const,
    work_const hx hvc (q := fun _ => c) (c := c) (fun _ _ => rfl), hy, sub_self, mul_zero,
    neg_zero, add_zero]

/-- Soundness of the attribution: on a window over which `(βᵀx)²` returns to its initial value,
an element with nonzero work is modulated on that window. -/
@[tmio T, powerlib_foundation] theorem modulated_of_work_ne_zero {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q : ℝ → ℝ} {β : Fin n → ℝ}
    {t₀ t₁ : ℝ} (hy : (β ⬝ᵥ x t₁) ^ 2 = (β ⬝ᵥ x t₀) ^ 2) (hW : work q β x v t₀ t₁ ≠ 0) :
    ∃ t ∈ uIcc t₀ t₁, q t ≠ q t₀ := by
  by_contra h
  push Not at h
  exact hW (by rw [work_const hx hvc h β, hy, sub_self, mul_zero, neg_zero])

/-- The pump form: integrating by parts, `W = ½ ∫ q̇ (βᵀx)² − ½ [q (βᵀx)²]_{t₀}^{t₁}`; for a
parameter with `q(t₁) = q(t₀)` and `(βᵀx)²` returning, `W = ½ ∫ q̇ (βᵀx)²`, the pump work of
`theorem/ParametricResonance/EnergyBalance.lean` restricted to the element. -/
@[tmio T, powerlib_foundation] theorem work_eq_pump {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q q' : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : Continuous q') (β : Fin n → ℝ) (t₀ t₁ : ℝ) :
    work q β x v t₀ t₁ = (∫ t in t₀..t₁, q' t * (β ⬝ᵥ x t) ^ 2) / 2 -
      (q t₁ * (β ⬝ᵥ x t₁) ^ 2 - q t₀ * (β ⬝ᵥ x t₀) ^ 2) / 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have c1 : Continuous fun t => q' t * (β ⬝ᵥ x t) ^ 2 :=
    hq'.mul ((continuous_const.dotProduct hxc).pow 2)
  have c2 : Continuous fun t => -(q t * (β ⬝ᵥ x t) * (β ⬝ᵥ v t)) :=
    ((hqc.mul (continuous_const.dotProduct hxc)).mul (continuous_const.dotProduct hvc)).neg
  have hd : ∀ t, HasDerivAt (fun s => q s * (β ⬝ᵥ x s) ^ 2 / 2)
      (q' t * (β ⬝ᵥ x t) ^ 2 / 2 - -(q t * (β ⬝ᵥ x t) * (β ⬝ᵥ v t))) t := by
    intro t
    convert ((hq t).mul ((hasDerivAt_dotProduct_left β (hx t)).pow 2)).div_const 2 using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((c1.div_const 2).sub c2).intervalIntegrable t₀ t₁)
  rw [intervalIntegral.integral_sub ((c1.div_const 2).intervalIntegrable _ _)
    (c2.intervalIntegrable _ _), intervalIntegral.integral_div] at h
  rw [work]
  linarith

/-! ## Windows over which the solution returns -/

/-- Over a window with `x(t₁) = μ x(t₀)`, `ẋ(t₁) = μ ẋ(t₀)` (a real Floquet solution with
multiplier `μ`; periodic for `μ = 1`, antiperiodic for `μ = −1`) the energy scales by `μ²`. -/
@[tmio T, powerlib_foundation] theorem energy_smul {M K₀ : Matrix (Fin n) (Fin n) ℝ}
    {x v : ℝ → Fin n → ℝ} {μ t₀ t₁ : ℝ} (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) :
    energy M K₀ x v t₁ = μ ^ 2 * energy M K₀ x v t₀ := by
  simp only [energy, hx₁, hv₁, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

@[tmio T, powerlib_foundation] theorem energy_nonneg {M K₀ : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ w, 0 ≤ w ⬝ᵥ (M *ᵥ w)) (hK₀ : ∀ w, 0 ≤ w ⬝ᵥ (K₀ *ᵥ w)) (x v : ℝ → Fin n → ℝ)
    (t : ℝ) : 0 ≤ energy M K₀ x v t := by
  have := hM (v t)
  have := hK₀ (x t)
  rw [energy]
  positivity

@[tmio T, powerlib_foundation] private theorem sq_dotProduct_smul {μ : ℝ} {x₀ x₁ : Fin n → ℝ}
    (hx₁ : x₁ = μ • x₀) (β : Fin n → ℝ) : (β ⬝ᵥ x₁) ^ 2 = μ ^ 2 * (β ⬝ᵥ x₀) ^ 2 := by
  rw [hx₁, dotProduct_smul, smul_eq_mul]
  ring

/-- On a Floquet window a constant element has `W = −(c/2)(μ² − 1)(βᵀx(t₀))²`: zero for `μ² = 1`,
of the sign of `−c` on a growing mode. -/
@[tmio T, powerlib_foundation] theorem work_const_floquet {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q : ℝ → ℝ} {c μ t₀ t₁ : ℝ}
    (hq : ∀ t ∈ uIcc t₀ t₁, q t = c) (hx₁ : x t₁ = μ • x t₀) (β : Fin n → ℝ) :
    work q β x v t₀ t₁ = -(c / 2 * (μ ^ 2 - 1) * (β ⬝ᵥ x t₀) ^ 2) := by
  rw [work_const hx hvc hq β, sq_dotProduct_smul hx₁ β]
  ring

/-- The supply of a zero input vanishes. -/
@[tmio T, powerlib_foundation] private theorem supply_zero (v : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) :
    supply (fun _ => 0) v t₀ t₁ = 0 := by
  simp [supply]

/-- Energy balance over a Floquet window of the unforced element model:
`Σ_e W_e = ∫ ẋᵀDẋ + (μ² − 1) E(t₀)`. -/
@[tmio T, powerlib_foundation] theorem sum_work_floquet {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) :
    ∑ e, work (p e) (b e) x v t₀ t₁ =
      dissipation D v t₀ t₁ + (μ ^ 2 - 1) * energy M K₀ x v t₀ := by
  have h := energy_balance (u := fun _ => 0) hM hK₀ hx hv hp continuous_const heq t₀ t₁
  rw [energy_smul hx₁ hv₁, supply_zero] at h
  linarith

/-- **Energy attribution on a sustained oscillation.** Over a period of a periodic (`μ = 1`) or
antiperiodic (`μ = −1`) solution of `M ẍ + D ẋ + K(t) x = 0`, the elements inject exactly the
dissipated energy: `Σ_e W_e = ∫ ẋᵀDẋ`. -/
@[tmio T, powerlib_foundation] theorem sum_work_eq_dissipation
    {M D K₀ : Matrix (Fin n) (Fin n) ℝ} {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ}
    {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M) (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) :
    ∑ e, work (p e) (b e) x v t₀ t₁ = dissipation D v t₀ t₁ := by
  rw [sum_work_floquet hM hK₀ hx hv hp heq hx₁ hv₁, hμ, sub_self, zero_mul, add_zero]

/-- The modulated elements alone inject the dissipated energy: for any set `C` of elements whose
parameters are constant on the window, `Σ_{e ∉ C} W_e = ∫ ẋᵀDẋ`. -/
@[tmio T, powerlib_foundation] theorem sum_work_modulated {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) [DecidableEq ι]
    (C : Finset ι) (hC : ∀ e ∈ C, ∀ t ∈ uIcc t₀ t₁, p e t = p e t₀) :
    ∑ e ∈ Finset.univ \ C, work (p e) (b e) x v t₀ t₁ = dissipation D v t₀ t₁ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  rw [← sum_work_eq_dissipation hM hK₀ hx hv hp heq hμ hx₁ hv₁,
    ← Finset.sum_sdiff (Finset.subset_univ C),
    Finset.sum_eq_zero (s := C) fun e he => by
      rw [work_const_floquet hx hvc (hC e he) hx₁, hμ, sub_self, mul_zero, zero_mul, neg_zero],
    add_zero]

/-- **Source attribution.** On a sustained oscillation (a period of a periodic or antiperiodic
solution) with positive dissipation, some element injects positive energy, and every such element
is modulated on the window. -/
@[tmio T, powerlib_foundation] theorem exists_modulated_source
    {M D K₀ : Matrix (Fin n) (Fin n) ℝ} {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ}
    {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M) (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀)
    (hdiss : 0 < dissipation D v t₀ t₁) :
    ∃ e, 0 < work (p e) (b e) x v t₀ t₁ ∧ ∃ t ∈ uIcc t₀ t₁, p e t ≠ p e t₀ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  by_contra h
  push Not at h
  have hle : ∀ e, work (p e) (b e) x v t₀ t₁ ≤ 0 := by
    intro e
    by_contra hpos
    push Not at hpos
    have hW := modulated_of_work_ne_zero hx hvc (by rw [sq_dotProduct_smul hx₁, hμ, one_mul])
      hpos.ne'
    obtain ⟨t, ht, hne⟩ := hW
    exact hne (h e hpos t ht)
  have := Finset.sum_nonpos fun e (_ : e ∈ Finset.univ) => hle e
  rw [sum_work_eq_dissipation hM hK₀ hx hv hp heq hμ hx₁ hv₁] at this
  linarith

/-- **Source attribution, forced and parametric sources together.** With port inputs `u`, over a
period of a periodic or antiperiodic solution with positive dissipation, either some port `k`
supplies positive energy `∫ u_k ẋ_k > 0`, or some element injects positive energy and is
modulated on the window. -/
@[tmio T, powerlib_foundation] theorem exists_source {M D K₀ : Matrix (Fin n) (Fin n) ℝ}
    {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} {x v a u : ℝ → Fin n → ℝ} (hM : Mᵀ = M)
    (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hp : ∀ e, Continuous (p e)) (hu : Continuous u)
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = u t) {μ t₀ t₁ : ℝ}
    (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀)
    (hdiss : 0 < dissipation D v t₀ t₁) :
    (∃ k, 0 < ∫ t in t₀..t₁, u t k * v t k) ∨
      ∃ e, 0 < work (p e) (b e) x v t₀ t₁ ∧ ∃ t ∈ uIcc t₀ t₁, p e t ≠ p e t₀ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hbal := energy_balance hM hK₀ hx hv hp hu heq t₀ t₁
  rw [energy_smul hx₁ hv₁, hμ, one_mul, sub_self] at hbal
  have hsup : supply u v t₀ t₁ = ∑ k, ∫ t in t₀..t₁, u t k * v t k := by
    have ck : ∀ k, Continuous fun t => u t k * v t k := fun k =>
      ((continuous_apply k).comp hu).mul ((continuous_apply k).comp hvc)
    rw [supply, ← intervalIntegral.integral_finsetSum fun k _ => (ck k).intervalIntegrable _ _]
    rfl
  by_contra h
  push Not at h
  obtain ⟨hk, he⟩ := h
  have hle : ∀ e, work (p e) (b e) x v t₀ t₁ ≤ 0 := by
    intro e
    by_contra hpos
    push Not at hpos
    obtain ⟨t, ht, hne⟩ := modulated_of_work_ne_zero hx hvc
      (by rw [sq_dotProduct_smul hx₁, hμ, one_mul]) hpos.ne'
    exact hne (he e hpos t ht)
  have h1 := Finset.sum_nonpos fun e (_ : e ∈ Finset.univ) => hle e
  have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hk k
  rw [← hsup] at h2
  linarith

/-- **Growing Floquet mode.** On a window with `x(t₁) = μ x(t₀)`, `ẋ(t₁) = μ ẋ(t₀)`, `μ² ≥ 1`,
nonnegative parameters at `t₀` and a positive energy deficit `∫ ẋᵀDẋ + (μ² − 1) E(t₀) > 0`, some
element injects positive energy and is modulated on the window. -/
@[tmio T, powerlib_foundation] theorem exists_modulated_source_floquet
    {M D K₀ : Matrix (Fin n) (Fin n) ℝ} {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ}
    {x v a : ℝ → Fin n → ℝ} (hM : Mᵀ = M) (hK₀ : K₀ᵀ = K₀) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) (hp : ∀ e, Continuous (p e))
    (heq : ∀ t, M *ᵥ a t + D *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0) {μ t₀ t₁ : ℝ}
    (hμ : 1 ≤ μ ^ 2) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) (hp₀ : ∀ e, 0 ≤ p e t₀)
    (hdef : 0 < dissipation D v t₀ t₁ + (μ ^ 2 - 1) * energy M K₀ x v t₀) :
    ∃ e, 0 < work (p e) (b e) x v t₀ t₁ ∧ ∃ t ∈ uIcc t₀ t₁, p e t ≠ p e t₀ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  by_contra h
  push Not at h
  have hle : ∀ e, work (p e) (b e) x v t₀ t₁ ≤ 0 := by
    intro e
    by_contra hpos
    push Not at hpos
    have hc : ∀ t ∈ uIcc t₀ t₁, p e t = p e t₀ := h e hpos
    rw [work_const_floquet hx hvc hc hx₁] at hpos
    have : 0 ≤ p e t₀ / 2 * (μ ^ 2 - 1) * (b e ⬝ᵥ x t₀) ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (hp₀ e) zero_le_two) (by linarith)) (sq_nonneg _)
    linarith
  have := Finset.sum_nonpos fun e (_ : e ∈ Finset.univ) => hle e
  rw [sum_work_floquet hM hK₀ hx hv hp heq hx₁ hv₁] at this
  linarith

/-- Positive dissipation from one instant of strictly dissipating motion (`D ⪰ 0`). -/
@[tmio T, powerlib_foundation] theorem dissipation_pos {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ w, 0 ≤ w ⬝ᵥ (D *ᵥ w)) {v : ℝ → Fin n → ℝ} (hvc : Continuous v) {t₀ t₁ : ℝ}
    (h01 : t₀ < t₁) (hc : ∃ c ∈ Icc t₀ t₁, 0 < v c ⬝ᵥ (D *ᵥ v c)) :
    0 < dissipation D v t₀ t₁ :=
  intervalIntegral.integral_pos h01
    (hvc.dotProduct (continuous_const.matrix_mulVec hvc)).continuousOn (fun _ _ => hD _) hc

/-! ## Reading the work from branch quantities; the dissipating energy flow -/

/-- **Measurement reading.** If the branch flow of the element obeys `P(t) = (k + q(t)) βᵀx(t)`
(any nominal stiffness `k`), then `W = −∫ P βᵀẋ + (k/2) [(βᵀx)²]_{t₀}^{t₁}`; over a window where
`(βᵀx)²` returns, `W = −∫ P βᵀẋ` is read from the branch flow and the branch velocity alone. -/
@[tmio T, powerlib_foundation] theorem work_eq_flow {x v : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) {q : ℝ → ℝ} (hq : Continuous q)
    {β : Fin n → ℝ} {k : ℝ} {P : ℝ → ℝ} (hP : ∀ t, P t = (k + q t) * (β ⬝ᵥ x t)) (t₀ t₁ : ℝ) :
    work q β x v t₀ t₁ = -(∫ t in t₀..t₁, P t * (β ⬝ᵥ v t)) +
      k / 2 * ((β ⬝ᵥ x t₁) ^ 2 - (β ⬝ᵥ x t₀) ^ 2) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have h := work_add hxc hvc (q₁ := fun _ => k) (q₂ := q) continuous_const hq β t₀ t₁
  rw [work_const hx hvc (q := fun _ => k) (c := k) (fun _ _ => rfl)] at h
  have hP' : work (fun t => k + q t) β x v t₀ t₁ = -(∫ t in t₀..t₁, P t * (β ⬝ᵥ v t)) := by
    rw [work, ← intervalIntegral.integral_neg]
    congr 1
    funext t
    rw [hP t]
  linarith

/-- Dissipating energy flow (DEF) out of node `k` into the network over `[t₀, t₁]`:
`∫ (K(t) x)_k ẋ_k`, the network power of node `k` integrated against its velocity. -/
def nodeDEF (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (x v : ℝ → Fin n → ℝ) (k : Fin n) (t₀ t₁ : ℝ) :
    ℝ :=
  ∫ t in t₀..t₁, (K t *ᵥ x t) k * v t k

/-- The DEF of a node with diagonal inertia and damping (`m_k ẍ_k + d_k ẋ_k + (K(t)x)_k = u_k`):
`DEF_k = ∫ u_k ẋ_k − d_k ∫ ẋ_k² − (m_k/2) [ẋ_k²]_{t₀}^{t₁}`. -/
@[tmio T, powerlib_foundation] theorem nodeDEF_eq {m d : Fin n → ℝ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {x v a u : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) (hK : Continuous K)
    (hu : Continuous u) (heq : ∀ t, diagonal m *ᵥ a t + diagonal d *ᵥ v t + K t *ᵥ x t = u t)
    (k : Fin n) (t₀ t₁ : ℝ) :
    nodeDEF K x v k t₀ t₁ = (∫ t in t₀..t₁, u t k * v t k) - d k * (∫ t in t₀..t₁, v t k ^ 2) -
      m k / 2 * (v t₁ k ^ 2 - v t₀ k ^ 2) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hnode : ∀ t, m k * a t k + d k * v t k + (K t *ᵥ x t) k = u t k := by
    intro t
    have := congrFun (heq t) k
    simpa only [Pi.add_apply, mulVec_diagonal] using this
  have cK : Continuous fun t => (K t *ᵥ x t) k * v t k :=
    ((continuous_apply k).comp (hK.matrix_mulVec hxc)).mul ((continuous_apply k).comp hvc)
  have cu : Continuous fun t => u t k * v t k :=
    ((continuous_apply k).comp hu).mul ((continuous_apply k).comp hvc)
  have cv : Continuous fun t => v t k ^ 2 := ((continuous_apply k).comp hvc).pow 2
  have cdv : Continuous fun t => d k * v t k ^ 2 := continuous_const.mul cv
  have c12 : Continuous fun t => u t k * v t k - d k * v t k ^ 2 := cu.sub cdv
  have c123 : Continuous fun t =>
      u t k * v t k - d k * v t k ^ 2 - (K t *ᵥ x t) k * v t k := c12.sub cK
  have hd : ∀ t, HasDerivAt (fun s => m k / 2 * v s k ^ 2)
      (u t k * v t k - d k * v t k ^ 2 - (K t *ᵥ x t) k * v t k) t := by
    intro t
    convert ((hasDerivAt_pi.mp (hv t) k).pow 2).const_mul (m k / 2) using 1
    rw [← hnode t]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (c123.intervalIntegrable t₀ t₁)
  rw [intervalIntegral.integral_sub (c12.intervalIntegrable _ _) (cK.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cu.intervalIntegrable _ _) (cdv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  rw [nodeDEF]
  linarith

/-- The node DEFs add up to the network power: `Σ_k DEF_k = ∫ ẋᵀ K(t) x`. -/
@[tmio T, powerlib_foundation] theorem sum_nodeDEF {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x v : ℝ → Fin n → ℝ} (hK : Continuous K) (hxc : Continuous x) (hvc : Continuous v)
    (t₀ t₁ : ℝ) :
    ∑ k, nodeDEF K x v k t₀ t₁ = ∫ t in t₀..t₁, v t ⬝ᵥ (K t *ᵥ x t) := by
  have ck : ∀ k, Continuous fun t => (K t *ᵥ x t) k * v t k := fun k =>
    ((continuous_apply k).comp (hK.matrix_mulVec hxc)).mul ((continuous_apply k).comp hvc)
  simp only [nodeDEF]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (ck k).intervalIntegrable _ _]
  congr 1
  funext t
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- A constant symmetric stiffness does work only through its potential:
`∫ ẋᵀ K₀ x = ½ [xᵀ K₀ x]_{t₀}^{t₁}`. -/
@[tmio T, powerlib_foundation] theorem integral_dotProduct_mulVec {K₀ : Matrix (Fin n) (Fin n) ℝ}
    (hK₀ : K₀ᵀ = K₀) {x v : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hvc : Continuous v) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, v t ⬝ᵥ (K₀ *ᵥ x t) = (x t₁ ⬝ᵥ (K₀ *ᵥ x t₁) - x t₀ ⬝ᵥ (K₀ *ᵥ x t₀)) / 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hd : ∀ t, HasDerivAt (fun s => x s ⬝ᵥ (K₀ *ᵥ x s) / 2) (v t ⬝ᵥ (K₀ *ᵥ x t)) t := by
    intro t
    have h := (EnergyBalance.hasDerivAt_dotProduct_mulVec (Q := fun _ => K₀) (Q' := fun _ => 0)
      (hx t) (hx t) (fun i j => hasDerivAt_const t (K₀ i j))).div_const 2
    convert h using 1
    simp only [zero_mulVec, dotProduct_zero, add_zero]
    rw [dotProduct_mulVec_symm hK₀ (x t) (v t)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hvc.dotProduct (continuous_const.matrix_mulVec hxc)).intervalIntegrable _ _)]
  ring

/-- The node DEFs of the element model: `Σ_k DEF_k = ½ [xᵀK₀x]_{t₀}^{t₁} − Σ_e W_e` (the network
returns the energy the modulated elements inject, less what it stores). -/
@[tmio T, powerlib_foundation] theorem sum_nodeDEF_stiffness {K₀ : Matrix (Fin n) (Fin n) ℝ}
    (hK₀ : K₀ᵀ = K₀) {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ} (hp : ∀ e, Continuous (p e))
    {x v : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t) (hvc : Continuous v) (t₀ t₁ : ℝ) :
    ∑ k, nodeDEF (stiffness K₀ b p) x v k t₀ t₁ =
      (x t₁ ⬝ᵥ (K₀ *ᵥ x t₁) - x t₀ ⬝ᵥ (K₀ *ᵥ x t₀)) / 2 - ∑ e, work (p e) (b e) x v t₀ t₁ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have c0 : Continuous fun t => v t ⬝ᵥ (K₀ *ᵥ x t) :=
    hvc.dotProduct (continuous_const.matrix_mulVec hxc)
  have ce : ∀ e, Continuous fun t => p e t * (b e ⬝ᵥ x t) * (b e ⬝ᵥ v t) := fun e =>
    ((hp e).mul (continuous_const.dotProduct hxc)).mul (continuous_const.dotProduct hvc)
  have csum : Continuous fun t => ∑ e, p e t * (b e ⬝ᵥ x t) * (b e ⬝ᵥ v t) :=
    continuous_finsetSum _ fun e _ => ce e
  rw [sum_nodeDEF (continuous_stiffness K₀ b hp) hxc hvc,
    ← integral_dotProduct_mulVec hK₀ hx hvc]
  have hsplit : ∀ t, v t ⬝ᵥ (stiffness K₀ b p t *ᵥ x t) =
      v t ⬝ᵥ (K₀ *ᵥ x t) + ∑ e, p e t * (b e ⬝ᵥ x t) * (b e ⬝ᵥ v t) := by
    intro t
    rw [← dotProduct_stiffness_sub, ← dotProduct_add, sub_mulVec, add_sub_cancel]
  simp only [hsplit]
  rw [intervalIntegral.integral_add (c0.intervalIntegrable _ _) (csum.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun e _ => (ce e).intervalIntegrable _ _]
  simp only [work, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  ring

/-- **DEF on a parametric oscillation.** Over a period of a periodic or antiperiodic solution of
`diag(m) ẍ + diag(d) ẋ + K(t) x = 0`, every node has `DEF_k = −d_k ∫ ẋ_k²` (no node injects energy
when `d ≥ 0`), and the node DEFs add up to `−∫ ẋᵀ diag(d) ẋ = −Σ_e W_e`. -/
@[tmio T, powerlib_foundation] theorem nodeDEF_parametric {m d : Fin n → ℝ}
    {K₀ : Matrix (Fin n) (Fin n) ℝ} (hK₀ : K₀ᵀ = K₀) {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ}
    (hp : ∀ e, Continuous (p e)) {x v a : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t)
    (heq : ∀ t, diagonal m *ᵥ a t + diagonal d *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0)
    {μ t₀ t₁ : ℝ} (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀) :
    (∀ k, nodeDEF (stiffness K₀ b p) x v k t₀ t₁ = -(d k * ∫ t in t₀..t₁, v t k ^ 2)) ∧
      ∑ k, nodeDEF (stiffness K₀ b p) x v k t₀ t₁ = -dissipation (diagonal d) v t₀ t₁ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  refine ⟨fun k => ?_, ?_⟩
  · rw [nodeDEF_eq (u := fun _ => 0) hx hv (continuous_stiffness K₀ b hp) continuous_const heq,
      hv₁]
    simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, Pi.smul_apply,
      smul_eq_mul]
    ring_nf
    rw [hμ]
    ring
  · rw [sum_nodeDEF_stiffness hK₀ hp hx hvc,
      sum_work_eq_dissipation (diagonal_transpose m) hK₀ hx hv hp heq hμ hx₁ hv₁, hx₁]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← sq, hμ]
    ring

/-- **DEF locates a forced source.** With a constant symmetric stiffness and an input at node `s`
only, over a period of a periodic or antiperiodic solution the source node emits
`DEF_s = Σ_{k ≠ s} d_k ∫ ẋ_k² ≥ 0` (for `d ≥ 0`) and every other node absorbs `d_k ∫ ẋ_k²`. -/
@[tmio T, powerlib_foundation] theorem nodeDEF_forced {m d : Fin n → ℝ}
    {K₀ : Matrix (Fin n) (Fin n) ℝ} (hK₀ : K₀ᵀ = K₀) {x v a u : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) (hu : Continuous u)
    (heq : ∀ t, diagonal m *ᵥ a t + diagonal d *ᵥ v t + K₀ *ᵥ x t = u t) {s : Fin n}
    (hus : ∀ t, ∀ k ≠ s, u t k = 0) {μ t₀ t₁ : ℝ} (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀)
    (hv₁ : v t₁ = μ • v t₀) :
    nodeDEF (fun _ => K₀) x v s t₀ t₁ =
      ∑ k ∈ Finset.univ.erase s, d k * ∫ t in t₀..t₁, v t k ^ 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hsum := sum_nodeDEF (K := fun _ => K₀) continuous_const hxc hvc t₀ t₁
  rw [integral_dotProduct_mulVec hK₀ hx hvc, hx₁] at hsum
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hsum
  rw [← mul_assoc, ← sq, hμ, one_mul, sub_self, zero_div] at hsum
  have hk : ∀ k ∈ Finset.univ.erase s,
      nodeDEF (fun _ => K₀) x v k t₀ t₁ = -(d k * ∫ t in t₀..t₁, v t k ^ 2) := by
    intro k hk
    rw [nodeDEF_eq hx hv continuous_const hu heq, hv₁]
    have hu0 : (fun t => u t k * v t k) = fun _ => 0 := by
      funext t
      rw [hus t k (Finset.ne_of_mem_erase hk), zero_mul]
    simp only [hu0, intervalIntegral.integral_zero, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [hμ]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), Finset.sum_congr rfl hk,
    Finset.sum_neg_distrib] at hsum
  linarith

/-- On a parametric oscillation every node with nonnegative damping has nonpositive DEF: the DEF
rule "a node with positive DEF is the source" never fires. -/
@[tmio T, powerlib_foundation] theorem nodeDEF_parametric_nonpos {m d : Fin n → ℝ}
    {K₀ : Matrix (Fin n) (Fin n) ℝ} (hK₀ : K₀ᵀ = K₀) {b : ι → Fin n → ℝ} {p : ι → ℝ → ℝ}
    (hp : ∀ e, Continuous (p e)) {x v a : ℝ → Fin n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t)
    (heq : ∀ t, diagonal m *ᵥ a t + diagonal d *ᵥ v t + stiffness K₀ b p t *ᵥ x t = 0)
    {μ t₀ t₁ : ℝ} (hμ : μ ^ 2 = 1) (hx₁ : x t₁ = μ • x t₀) (hv₁ : v t₁ = μ • v t₀)
    (h01 : t₀ ≤ t₁) {k : Fin n} (hd : 0 ≤ d k) :
    nodeDEF (stiffness K₀ b p) x v k t₀ t₁ ≤ 0 := by
  rw [(nodeDEF_parametric hK₀ hp hx hv heq hμ hx₁ hv₁).1 k, neg_nonpos]
  exact mul_nonneg hd (intervalIntegral.integral_nonneg h01 fun t _ => sq_nonneg _)

/-! ## Every symmetric stiffness is an element model -/

/-- Incidence vectors of the branch elements `(i, j) ↦ e_i − e_j` and the shunt elements
`i ↦ e_i`. -/
def branchShunt : (Fin n × Fin n) ⊕ Fin n → Fin n → ℝ
  | .inl ij => Pi.single ij.1 1 - Pi.single ij.2 1
  | .inr i => Pi.single i 1

/-- Parameters of the branch and shunt elements of `K(t) − K₀`: `−(K(t) − K₀)_ij / 2` on the
branch `(i, j)` (ordered pairs: each line counted twice) and the row sum `Σ_j (K(t) − K₀)_ij` on
the shunt `i`. -/
def branchShuntParam (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (K₀ : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × Fin n) ⊕ Fin n → ℝ → ℝ
  | .inl ij => fun t => -(K t - K₀) ij.1 ij.2 / 2
  | .inr i => fun t => ∑ j, (K t - K₀) i j

/-- Every symmetric stiffness family is an element model: `K(t) = K₀ + Σ` of its branch and
shunt elements (`branchShunt`, `branchShuntParam`), for symmetric `K(t)` and `K₀`; the
attribution theorems therefore hold for every symmetric `K(t)`, with the branch and shunt
elements of `K(t) − K₀`. -/
@[tmio T, powerlib_foundation] theorem stiffness_branchShunt {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {K₀ : Matrix (Fin n) (Fin n) ℝ} (hK : ∀ t, (K t)ᵀ = K t) (hK₀ : K₀ᵀ = K₀) (t : ℝ) :
    stiffness K₀ branchShunt (branchShuntParam K K₀) t = K t := by
  have hA' : ∀ i j, (K t - K₀) j i = (K t - K₀) i j := fun i j => by
    rw [← Matrix.transpose_apply (K t - K₀) i j, transpose_sub, hK, hK₀]
  suffices h : ∑ e, branchShuntParam K K₀ e t • vecMulVec (branchShunt e) (branchShunt e) =
      K t - K₀ by
    rw [stiffness, h, add_sub_cancel]
  set A := K t - K₀ with hAdef
  ext a c
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [← hAdef, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    branchShunt, branchShuntParam, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hA' c a]
  by_cases h : a = c
  · subst h
    have h1 : ∑ x, -A x a / 2 = ∑ x, -A a x / 2 :=
      Finset.sum_congr rfl fun x _ => by rw [hA' a x]
    have h2 : ∑ x, -A a x / 2 = -(∑ x, A a x) / 2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    simp only [ite_true]
    rw [h1, h2]
    ring
  · simp only [h, ite_false]
    ring

/-! ## Boundaries of the attribution -/

/-- **Reciprocity cannot be dropped.** A constant nonsymmetric (circulatory) stiffness
`K = [[ω², dω], [−dω, ω²]]` sustains the periodic oscillation `x = (cos ωt, sin ωt)` of
`ẍ + d ẋ + K x = 0` with `d > 0`: no element is modulated, `Kᵀ ≠ K`, and the dissipation over a
period `2π/ω` is `2π d ω > 0`. -/
@[tmio T, powerlib_foundation] theorem circulatory_sustained {ω d : ℝ} (hω : 0 < ω)
    (hd : 0 < d) :
    let x : ℝ → Fin 2 → ℝ := fun t => ![Real.cos (ω * t), Real.sin (ω * t)]
    let v : ℝ → Fin 2 → ℝ := fun t => ![-(ω * Real.sin (ω * t)), ω * Real.cos (ω * t)]
    let a : ℝ → Fin 2 → ℝ :=
      fun t => ![-(ω ^ 2 * Real.cos (ω * t)), -(ω ^ 2 * Real.sin (ω * t))]
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![ω ^ 2, d * ω; -(d * ω), ω ^ 2]
    (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
      (∀ t, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ a t + (d • 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v t +
        K *ᵥ x t = 0) ∧
      Kᵀ ≠ K ∧ Periodic x (2 * Real.pi / ω) ∧
      dissipation (d • 1) v 0 (2 * Real.pi / ω) = 2 * Real.pi * d * ω := by
  intro x v a K
  have hcos : ∀ t, HasDerivAt (fun s => Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul ω).cos
    simp only [id, mul_one] at h
    convert h using 1
    ring
  have hsin : ∀ t, HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul ω).sin
    simp only [id, mul_one] at h
    convert h using 1
    ring
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, fun t => ?_, ?_⟩
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hcos t
    · exact hsin t
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · show HasDerivAt (fun s => -(ω * Real.sin (ω * s))) (-(ω ^ 2 * Real.cos (ω * t))) t
      have h := ((hsin t).const_mul ω).neg
      convert h using 1
      ring
    · show HasDerivAt (fun s => ω * Real.cos (ω * s)) (-(ω ^ 2 * Real.sin (ω * t))) t
      have h := (hcos t).const_mul ω
      convert h using 1
      ring
  · ext i
    fin_cases i <;> simp [x, v, a, K, smul_mulVec, one_mulVec] <;> ring
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [K, transpose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one] at h01
    nlinarith [mul_pos hd hω]
  · have h2 : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
    funext i
    fin_cases i <;> simp [x, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hint : ∀ t, v t ⬝ᵥ ((d • 1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v t) = d * ω ^ 2 := by
      intro t
      simp only [v, smul_mulVec, one_mulVec, smul_eq_mul, dotProduct, Fin.sum_univ_two,
        cons_val_zero, cons_val_one, Pi.smul_apply]
      have := Real.sin_sq_add_cos_sq (ω * t)
      linear_combination d * ω ^ 2 * this
    simp only [dissipation, hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp

/-- **A constant element can inject energy on a growing mode.** `x(t) = eᵗ` solves `ẍ + p x = 0`
with the constant parameter `p = −1` (one element, `b = 1`, `K₀ = 0`, `D = 0`), is a Floquet
solution with multiplier `e^T` over `[0, T]`, and the constant element injects
`W = (e^{2T} − 1)/2 > 0`: the sign condition on constant elements in
`exists_modulated_source_floquet` cannot be dropped. -/
@[tmio T, powerlib_foundation] theorem growing_const_work {T : ℝ} (hT : 0 < T) :
    let x : ℝ → Fin 1 → ℝ := fun t _ => Real.exp t
    (∀ t, HasDerivAt x (x t) t) ∧
      (∀ t, (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x t + (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x t +
        stiffness 0 (fun _ : Unit => fun _ => (1 : ℝ)) (fun _ _ => -1) t *ᵥ x t = 0) ∧
      x T = Real.exp T • x 0 ∧
      work (fun _ => -1) (fun _ => 1) x x 0 T = (Real.exp (2 * T) - 1) / 2 ∧
      0 < work (fun _ => -1) (fun _ => 1) x x 0 T := by
  intro x
  have hx : ∀ t, HasDerivAt x (x t) t := fun t => hasDerivAt_pi.2 fun _ => Real.hasDerivAt_exp t
  have hxc : Continuous x := continuous_pi fun _ => Real.continuous_exp
  have hW : work (fun _ => -1) (fun _ => 1) x x 0 T = (Real.exp (2 * T) - 1) / 2 := by
    rw [work_const hx hxc (c := -1) (fun _ _ => rfl)]
    simp only [x, dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul, Real.exp_zero]
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  refine ⟨hx, fun t => ?_, ?_, hW, ?_⟩
  · rw [stiffness_mulVec]
    ext i
    simp [x, dotProduct]
  · funext i
    simp [x]
  · rw [hW]
    have : 1 < Real.exp (2 * T) := Real.one_lt_exp_iff.2 (by linarith)
    linarith

/-! ## An exact sustained parametric oscillation -/

/-- The solution `y(t) = cos ωt (1 + (κ/2) sin ωt cos ωt)` of the exact Hill instance
`ÿ + κω ẏ + q(t) y = 0` (`hillPump`). -/
def hillSol (ω κ t : ℝ) : ℝ :=
  Real.cos (ω * t) * (1 + κ / 2 * Real.sin (ω * t) * Real.cos (ω * t))

/-- `ẏ = −ω sin ωt + (κω/2)(cos³ ωt − 2 sin² ωt cos ωt)`. -/
def hillVel (ω κ t : ℝ) : ℝ :=
  -(ω * Real.sin (ω * t)) +
    κ * ω / 2 * (Real.cos (ω * t) ^ 3 - 2 * Real.sin (ω * t) ^ 2 * Real.cos (ω * t))

/-- `ÿ = −ω² cos ωt + (κω²/2)(2 sin³ ωt − 7 sin ωt cos² ωt)`. -/
def hillAcc (ω κ t : ℝ) : ℝ :=
  -(ω ^ 2 * Real.cos (ω * t)) +
    κ * ω ^ 2 / 2 * (2 * Real.sin (ω * t) ^ 3 - 7 * Real.sin (ω * t) * Real.cos (ω * t) ^ 2)

/-- The stiffness of the exact Hill instance (damping `c = κω`):
`q(t) = (ω² + c² − (3c²/2) cos² ωt + (9cω/2) sin ωt cos ωt)/(1 + (κ/2) sin ωt cos ωt)`. -/
def hillPump (ω κ t : ℝ) : ℝ :=
  (ω ^ 2 + (κ * ω) ^ 2 - 3 * (κ * ω) ^ 2 / 2 * Real.cos (ω * t) ^ 2 +
      9 * κ * ω ^ 2 / 2 * Real.sin (ω * t) * Real.cos (ω * t)) /
    (1 + κ / 2 * Real.sin (ω * t) * Real.cos (ω * t))

@[tmio T, powerlib_foundation] private theorem hill_denom_pos {ω κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ < 4) (t : ℝ) : 0 < 1 + κ / 2 * Real.sin (ω * t) * Real.cos (ω * t) := by
  have h := Real.sin_sq_add_cos_sq (ω * t)
  have hsc : -(1 / 2) ≤ Real.sin (ω * t) * Real.cos (ω * t) := by
    nlinarith [sq_nonneg (Real.sin (ω * t) + Real.cos (ω * t))]
  nlinarith

/-- The exact Hill instance: for `0 ≤ κ < 4`, `y = hillSol` is a solution of
`ÿ + κω ẏ + q(t) y = 0` with the continuous `(π/ω)`-periodic stiffness `q = hillPump`;
`y` and `ẏ` are `(π/ω)`-antiperiodic (a sustained half-frequency parametric oscillation with
damping `c = κω`), and `∫₀^{π/ω} ẏ² = π (32 + 5κ²) ω / 64`. -/
@[tmio T, powerlib_foundation] theorem hill_exact {ω κ : ℝ} (hω : 0 < ω) (hκ0 : 0 ≤ κ)
    (hκ : κ < 4) :
    (∀ t, HasDerivAt (hillSol ω κ) (hillVel ω κ t) t) ∧
      (∀ t, HasDerivAt (hillVel ω κ) (hillAcc ω κ t) t) ∧
      (∀ t, hillAcc ω κ t + κ * ω * hillVel ω κ t + hillPump ω κ t * hillSol ω κ t = 0) ∧
      Continuous (hillPump ω κ) ∧ Periodic (hillPump ω κ) (Real.pi / ω) ∧
      Antiperiodic (hillSol ω κ) (Real.pi / ω) ∧ Antiperiodic (hillVel ω κ) (Real.pi / ω) ∧
      ∫ t in (0 : ℝ)..Real.pi / ω, hillVel ω κ t ^ 2 = Real.pi * (32 + 5 * κ ^ 2) * ω / 64 := by
  have hS : ∀ t, HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul ω).sin
    simp only [id, mul_one] at h
    convert h using 1
    ring
  have hC : ∀ t, HasDerivAt (fun s => Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul ω).cos
    simp only [id, mul_one] at h
    convert h using 1
    ring
  have hshift : ∀ t, ω * (t + Real.pi / ω) = ω * t + Real.pi := fun t => by field_simp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · have h := (hC t).mul ((((hS t).mul (hC t)).const_mul (κ / 2)).const_add 1)
    refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)) ?_
    · simp only [hillSol, Pi.mul_apply]
      ring
    · simp only [hillVel, Pi.mul_apply]
      ring
  · have h := ((hS t).const_mul ω).neg.add
      ((((hC t).pow 3).sub ((((hS t).pow 2).mul (hC t)).const_mul 2)).const_mul (κ * ω / 2))
    refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)) ?_
    · simp only [hillVel, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
      ring
    · simp only [hillAcc, Pi.pow_apply]
      push_cast
      ring
  · have hg := (hill_denom_pos (ω := ω) hκ0 hκ t).ne'
    have hqy : hillPump ω κ t * hillSol ω κ t =
        (ω ^ 2 + (κ * ω) ^ 2 - 3 * (κ * ω) ^ 2 / 2 * Real.cos (ω * t) ^ 2 +
          9 * κ * ω ^ 2 / 2 * Real.sin (ω * t) * Real.cos (ω * t)) * Real.cos (ω * t) := by
      rw [hillPump, hillSol, div_mul_eq_mul_div, div_eq_iff hg]
      ring
    rw [hqy, hillAcc, hillVel]
    linear_combination (κ * ω ^ 2 * Real.sin (ω * t) - κ ^ 2 * ω ^ 2 * Real.cos (ω * t)) *
      Real.sin_sq_add_cos_sq (ω * t)
  · have hc : Continuous fun t => Real.cos (ω * t) := Real.continuous_cos.comp
      (continuous_const.mul continuous_id)
    have hs : Continuous fun t => Real.sin (ω * t) := Real.continuous_sin.comp
      (continuous_const.mul continuous_id)
    exact Continuous.div (by fun_prop) (by fun_prop) fun t => (hill_denom_pos hκ0 hκ t).ne'
  · simp only [hillPump, hshift, Real.sin_add_pi, Real.cos_add_pi]
    ring
  · simp only [hillSol, hshift, Real.sin_add_pi, Real.cos_add_pi]
    ring
  · simp only [hillVel, hshift, Real.sin_add_pi, Real.cos_add_pi]
    ring
  · set A := ω ^ 2 / 2 + 5 * (κ * ω) ^ 2 / 64 with hA
    have hF : ∀ t, HasDerivAt (fun s => A * s + (3 * (κ * ω) / 4 * Real.cos (ω * s) ^ 4 -
        κ * ω * Real.cos (ω * s) ^ 2 + Real.sin (ω * s) * Real.cos (ω * s) *
          (3 * κ ^ 2 * ω / 8 * Real.cos (ω * s) ^ 4 - 9 * κ ^ 2 * ω / 32 * Real.cos (ω * s) ^ 2 +
            (5 * κ ^ 2 * ω / 64 - ω / 2)))) (hillVel ω κ t ^ 2) t := by
      intro t
      have h := ((hasDerivAt_id t).const_mul A).add
        (((((hC t).pow 4).const_mul (3 * (κ * ω) / 4)).sub
          (((hC t).pow 2).const_mul (κ * ω))).add
          (((hS t).mul (hC t)).mul (((((hC t).pow 4).const_mul (3 * κ ^ 2 * ω / 8)).sub
            (((hC t).pow 2).const_mul (9 * κ ^ 2 * ω / 32))).add_const
              (5 * κ ^ 2 * ω / 64 - ω / 2))))
      refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)) ?_
      · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
      · simp only [hillVel, hA, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
        push_cast
        linear_combination (κ ^ 2 * ω ^ 2 * Real.cos (ω * t) ^ 4 / 8 -
          κ ^ 2 * ω ^ 2 * Real.cos (ω * t) ^ 2 * Real.sin (ω * t) ^ 2 -
          5 * κ ^ 2 * ω ^ 2 * Real.cos (ω * t) ^ 2 / 32 -
          2 * κ * ω ^ 2 * Real.cos (ω * t) * Real.sin (ω * t) - 5 * κ ^ 2 * ω ^ 2 / 64 -
          ω ^ 2 / 2) * Real.sin_sq_add_cos_sq (ω * t)
    have hvc : Continuous fun t => hillVel ω κ t ^ 2 := by
      have hc : Continuous fun t => Real.cos (ω * t) := Real.continuous_cos.comp
        (continuous_const.mul continuous_id)
      have hs : Continuous fun t => Real.sin (ω * t) := Real.continuous_sin.comp
        (continuous_const.mul continuous_id)
      simp only [hillVel]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hvc.intervalIntegrable _ _)]
    have h1 : ω * (Real.pi / ω) = Real.pi := by field_simp
    simp only [h1, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, hA]
    field_simp
    ring
end powerlib.ParametricResonance.EnergyAttribution
