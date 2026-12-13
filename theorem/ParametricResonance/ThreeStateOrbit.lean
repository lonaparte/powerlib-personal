import theorem.ParametricResonance.SmoothOrbitStability
import theorem.ParametricResonance.PortDisturbance

/-! # End-to-end Floquet statements for three-state cores from their eigen-data

The end-to-end statements of `ForcedOrbitFloquet`, `SmoothForcedOrbit`, `SmoothOrbitStability` and
`PortDisturbance` take the real modal coordinates of `∂ₓF(q₀)` (the modal premise: `P`, `Q`,
`Q A₀ P = diag(complexSymm(0, Ω), A_s)`, `ρ(e^{TA_s}) < 1`). For three states the premise follows
from eigen-data alone (`BlockAveraging.stable_modal_three`): the pair `±jΩ` with right/left
eigenvectors `r`, `u` (`u r = 1`) and a real pole `λ₃ < 0` with eigenvectors `r₃`, `u₃`
(`u₃ r₃ = 1`). Here every end-to-end statement is given for three-state cores in these terms:
with `λ₁ = u A₀' r` and `g = u A₁ r̄`, `Re λ₁ < 0` and `|g/2| < |λ₁|` give a forced orbit with all
Floquet multipliers inside the unit circle (and local exponential stability), `|λ₁| < |g/2|`
gives Floquet instability, for all small `ε > 0`.

Scope.
* Generic: three-state systems, drive at `ω = 2Ω`; the forced linear system with a nonlinear
  remainder (`orbit_floquet_three_*`), `C³` fields with a scalar input `V̂ cos 2Ωt`
  (`smooth_orbit_*_three_*`), with an input in any normed space acting harmonically to first
  order (`*_three_*_vec`), and grid-synchronized models under a port-disturbance chart
  (`orbit_phasor_port_three_*`).
* Generic mathematics; no model family.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}`, `g_m = l_mᴴ A₁ r_m*`,
first-order averaging); the modal premise from `BlockAveraging.stable_modal_three`.

Results.
* `orbit_floquet_three_stable`, `orbit_floquet_three_unstable` — the forced linear system with a
  nonlinear remainder (`ForcedOrbit.orbit_floquet_stable`, `orbit_floquet_unstable`).
* `smooth_orbit_floquet_three_stable`, `smooth_orbit_floquet_three_unstable`,
  `smooth_orbit_exp_three_stable` — `C³` fields with a scalar input.
* `smooth_orbit_floquet_three_stable_vec`, `smooth_orbit_floquet_three_unstable_vec`,
  `smooth_orbit_exp_three_stable_vec` — `C³` fields with an input in a normed space.
* `orbit_phasor_port_three_stable`, `orbit_phasor_port_three_unstable` — grid-synchronized models
  under a port-disturbance chart (`PortDisturbance.orbit_phasor_port_stable`, `_unstable`).

Corrections.
None: corollaries.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open TwoToOne (modReal)
open BlockAveraging (stable_modal_three)

/-! ### The forced linear system with a nonlinear remainder -/

/-- Three-state cores, end-to-end stability: `ForcedOrbit.orbit_floquet_stable` with the modal
coordinates of `stable_modal_three` (pair `±jΩ`: `r`, `u`, `u r = 1`; real pole `λ₃ < 0`: `r₃`,
`u₃`, `u₃ r₃ = 1`; drive at `2Ω`). `Re λ₁ < 0`, `|g/2| < |λ₁|` (`λ₁ = u A₀' r`, `g = u A₁ r̄`): the
forced orbit exists, is unique in the ball of radius `cε`, and has all Floquet multipliers inside
the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem orbit_floquet_three_stable {A : Matrix (Fin 3) (Fin 3) ℝ}
    {T : ℝ} {b : ℝ → Fin 3 → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Dx : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {Du : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → Fin 3 → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {Ω l3 : ℝ} (hΩ : 0 < Ω) (hl3 : l3 < 0) (hTΩ : T = 2 * Real.pi / (2 * Ω))
    {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ) (A1 : Matrix (Fin 3) (Fin 3) ℂ)
    (hlink : ∀ t, Dx (yp t) + Du t = A0' + modReal A1 (2 * Ω) t)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (A1 *ᵥ star r) / 2‖ ^ 2 < ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + T) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + T) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
            ‖μ‖ < 1 := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ :=
    stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (T := 2 * Real.pi / (2 * Ω))
      (by positivity)
  exact orbit_floquet_stable hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
    (by positivity : 0 < 2 * Ω) hTΩ hPQ hQP As (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero])
    hsr A0' A1 hlink hs hg

/-- Three-state cores, end-to-end parametric instability: `|λ₁| < |g/2|` makes the variational
equation of the forced orbit Floquet unstable for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem orbit_floquet_three_unstable
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    {T : ℝ} {b : ℝ → Fin 3 → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {Dx : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}
    {Du : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → Fin 3 → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {Ω l3 : ℝ} (hΩ : 0 < Ω) (hl3 : l3 < 0) (hTΩ : T = 2 * Real.pi / (2 * Ω))
    {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ) (A1 : Matrix (Fin 3) (Fin 3) ℂ)
    (hlink : ∀ t, Dx (yp t) + Du t = A0' + modReal A1 (2 * Ω) t)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 < ‖u ⬝ᵥ (A1 *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + T) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + T) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        Periodic.FloquetUnstable (fun t => Jf ε t (y t)) T := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ :=
    stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (T := 2 * Real.pi / (2 * Ω))
      (by positivity)
  exact orbit_floquet_unstable hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
    (by positivity : 0 < 2 * Ω) hTΩ hPQ hQP As (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero])
    hsr A0' A1 hlink hg

/-! ### `C³` fields with a scalar input `V̂ cos 2Ωt` -/

/-- Three-state `C³` fields with a scalar input, end-to-end stability: the eigen-data of
`∂ₓF(q₀)` (pair `±jΩ`, real pole `λ₃ < 0`) replace the modal premise of
`smooth_orbit_floquet_stable`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_three_stable
    {F : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω) {l3 : ℝ} (hl3 : l3 < 0) {r u : Fin 3 → ℂ}
    {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 :=
  smooth_orbit_floquet_stable hF hF0 hΩ
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hs hg

/-- Three-state `C³` fields with a scalar input, end-to-end parametric instability:
`|λ₁| < |g/2|`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_three_unstable
    {F : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω) {l3 : ℝ} (hl3 : l3 < 0) {r u : Fin 3 → ℂ}
    {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) :=
  smooth_orbit_floquet_unstable hF hF0 hΩ
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hg

/-- Three-state `C³` fields with a scalar input, end-to-end orbital stability: in the stable case
the forced orbit is locally exponentially stable for the nonlinear driven system. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_exp_three_stable
    {F : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω) {l3 : ℝ} (hl3 : l3 < 0) {r u : Fin 3 → ℂ}
    {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
        ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
          ε • (A0' *ᵥ v)) (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ :=
  smooth_orbit_exp_stable hF hF0 hΩ
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hs hg

/-! ### `C³` fields with an input in a normed space -/

section Vec

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Three-state `C³` fields with an input `w₀ + ε d(t)` acting harmonically at `2Ω` to first
order, end-to-end stability (`smooth_orbit_floquet_stable_vec` from eigen-data). -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_three_stable_vec
    {F : (Fin 3 → ℝ) × W → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : Fin 3 → ℂ}
    {G : Matrix (Fin 3) (Fin 3) ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {l3 : ℝ} (hl3 : l3 < 0)
    {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 :=
  smooth_orbit_floquet_stable_vec hF hF0 hΩ hd hdp hβ hG
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hs hg

/-- Three-state `C³` fields with an input in a normed space, end-to-end parametric instability:
`|λ₁| < |g/2|`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_three_unstable_vec
    {F : (Fin 3 → ℝ) × W → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : Fin 3 → ℂ}
    {G : Matrix (Fin 3) (Fin 3) ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {l3 : ℝ} (hl3 : l3 < 0)
    {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJV F q0 d A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) :=
  smooth_orbit_floquet_unstable_vec hF hF0 hΩ hd hdp hβ hG
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hg

/-- Three-state `C³` fields with an input in a normed space, end-to-end orbital stability: in
the stable case the forced orbit is locally exponentially stable. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_exp_three_stable_vec
    {F : (Fin 3 → ℝ) × W → Fin 3 → ℝ} {q0 : (Fin 3 → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0)
    (hF0 : F q0 = 0) {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : Fin 3 → ℂ}
    {G : Matrix (Fin 3) (Fin 3) ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {l3 : ℝ} (hl3 : l3 < 0)
    {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX F q0 *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX F q0 = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v)) (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ :=
  smooth_orbit_exp_stable_vec hF hF0 hΩ hd hdp hβ hG
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hs hg

end Vec

end powerlib.ParametricResonance.ForcedOrbit

namespace powerlib.ParametricResonance.PortDisturbance
open Complex Matrix Filter Topology
open ForcedOrbit
open BlockAveraging (stable_modal_three)

variable {W : Type*} [Fintype W]

/-- Three-state grid-synchronized models under a port-disturbance chart, end-to-end stability:
`orbit_phasor_port_stable` with the modal premise from the eigen-data of `∂ₓG(x₀, u₀)` (pair
`±jΩ`: `r`, `u`, `u r = 1`; real pole `λ₃ < 0`: `r₃`, `u₃`, `u₃ r₃ = 1`). -/
@[tmio T, powerlib_foundation] theorem orbit_phasor_port_three_stable
    {G : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {x0 : Fin 3 → ℝ} {u0 : ℝ}
    (hG : ContDiffAt ℝ 3 G (x0, u0)) (hG0 : G (x0, u0) = 0) (e : Fin 3 → ℝ)
    {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = ![u0, 0])
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ) {Ω : ℝ} (hΩ : 0 < Ω)
    {l3 : ℝ} (hl3 : l3 < 0) {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : (matX G (x0, u0)).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX G (x0, u0)).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX G (x0, u0) *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX G (x0, u0) = l3 • u3)
    (hur3 : u3 ⬝ᵥ r3 = 1) {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX G (x0, u0)).map (algebraMap ℝ ℂ) *ᵥ z =
      v • ofv (fderiv ℝ G (x0, u0) (0, 1)) - ((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx G (x0, u0)) z + v • (smM1 G (x0, u0)).map (algebraMap ℝ ℂ)) *ᵥ
        star r) / 2‖ ^ 2 < ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (a : Fin 3 → ℂ), a ≠ 0 →
          (Periodic.monodromy (fun t => smJV (reparam (phasor G e) Φ) (x0, 0) (harm w (2 * Ω)) A0'
            ε t (y t)) (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ a = μ • a → ‖μ‖ < 1 :=
  orbit_phasor_port_stable hG hG0 e hΦ hΦ0 hvθ hΩ
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hs hg

/-- Three-state grid-synchronized models under a port-disturbance chart, end-to-end parametric
instability: `|λ₁| < |g/2|`. -/
@[tmio T, powerlib_foundation] theorem orbit_phasor_port_three_unstable
    {G : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ} {x0 : Fin 3 → ℝ} {u0 : ℝ}
    (hG : ContDiffAt ℝ 3 G (x0, u0)) (hG0 : G (x0, u0) = 0) (e : Fin 3 → ℝ)
    {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = ![u0, 0])
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ) {Ω : ℝ} (hΩ : 0 < Ω)
    {l3 : ℝ} (hl3 : l3 < 0) {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : (matX G (x0, u0)).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX G (x0, u0)).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : matX G (x0, u0) *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* matX G (x0, u0) = l3 • u3)
    (hur3 : u3 ⬝ᵥ r3 = 1) {z : Fin 3 → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX G (x0, u0)).map (algebraMap ℝ ℂ) *ᵥ z =
      v • ofv (fderiv ℝ G (x0, u0) (0, 1)) - ((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx G (x0, u0)) z + v • (smM1 G (x0, u0)).map (algebraMap ℝ ℂ)) *ᵥ
        star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable
          (fun t => smJV (reparam (phasor G e) Φ) (x0, 0) (harm w (2 * Ω)) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) :=
  orbit_phasor_port_unstable hG hG0 e hΦ hΦ0 hvθ hΩ
    (stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (by positivity)) hz A0' hg

end powerlib.ParametricResonance.PortDisturbance
