import theorem.ParametricResonance.BlockNegativeDamping
import theorem.ParametricResonance.SmoothForcedOrbit

/-! # Negative first-order damping along a forced orbit: Floquet instability at every pump depth

`theorem/ParametricResonance/BlockNegativeDamping.lean` proves that negative first-order damping
(`Re λ₁ > 0`, `λ₁ = u A₀' r`) makes `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` Floquet unstable for all
small `ε > 0`, whatever the pump `A₁`. The variational equation along the forced orbit of a
nonlinear periodically driven system is of this form up to `O(ε²)`
(`ForcedOrbit.orbit_variational`: `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)` with `R_ε`
continuous and uniformly bounded). This file carries the instability through the remainder and
along the forced orbit (level L0 of the assumption hierarchy, at the level of the variational
equation):

* the core and the physical system with remainder (`averagingR_unstable_damping`,
  `physical_unstable_R_damping`: `BlockAveragingRemainder.monodromy_blocks_R` and
  `NegativeDamping.block_unstable_trace`);
* the forced orbit of `ẏ = A y + ε b(t) + N_ε(t, y)` (`orbit_floquet_unstable_damping`) and of a
  `C³` vector field with a modulated input `w₀ + εV̂ cos ωt` and a state perturbation `εA₀'`
  (`smooth_orbit_floquet_unstable_damping`): the forced orbit exists for all small `ε > 0`
  (`ForcedOrbit.forced_orbit`) and, with `Re(u A₀' r) > 0`, the variational equation along every
  such orbit is Floquet unstable, for every input amplitude `V̂` (the first-order forced response
  enters only the pump `A₁`, which the verdict does not involve).

Scope.
* Generic: finite state spaces, sup norms; the hypotheses of `ForcedOrbit.orbit_floquet_unstable`
  and `ForcedOrbit.smooth_orbit_floquet_unstable` with the threshold hypothesis replaced by
  `Re λ₁ > 0`; real modal coordinates of the critical matrix with a stable remainder `A_s`,
  `ρ(e^{TA_s}) < 1`, `T = 2π/ω`; statements for all sufficiently small `ε > 0`.
* The Floquet multipliers of the variational equation along the orbit are decided; the
  instability of the nonlinear solutions near the orbit then follows from Lyapunov's first method
  for periodic orbits (`Periodic.unstable_of_floquet`, `theorem/Periodic/OrbitalInstability.lean`),
  which is not restated here.
* Generic mathematics; no model family.

Source: `NegativeDamping.block_unstable_trace`, `BlockAveragingRemainder.monodromy_blocks_R`,
`ForcedOrbit.orbit_variational`, `ForcedOrbit.smooth_estimates`, `ForcedOrbit.smooth_link`,
`ForcedOrbit.exists_minv_of_modal`; the nonlinear item of
`theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` (Model boundary: "the nonlinear pumped
machine"), here for its first verdict at the level of a generic smooth model.

Results.
* `averagingR_unstable_damping`, `physical_unstable_R_damping` — with an `O(ε²)` remainder.
* `orbit_floquet_unstable_damping`, `smooth_orbit_floquet_unstable_damping` — along the forced
  orbit.

Corrections.
None: an extension.

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.NegativeDamping

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (fullR shiftRe shiftIm expS physJ physJR physLeft physRight modX)
open TwoToOne (base left right)
open ForcedOrbit (matX smJ smA1)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Negative first-order damping with a remainder.** For
`BlockAveraging.fullR s d ω A_s A₁ B R ε` (`fullB` plus `ε² R_ε(t)`, `R_ε` continuous and bounded
uniformly for small `ε`) with `s − shiftRe B < 0` and `ρ(e^{TA_s}) < 1`: Floquet unstable for all
small `ε > 0`, whatever the pump. -/
@[tmio T, powerlib_foundation] theorem averagingR_unstable_damping {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hs : s - shiftRe B < 0)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (fullR s d ω As A B Rm ε) (2 * Real.pi / ω) := by
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks_R s d hω As A B Rm hRc hRb
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have h := block_unstable_trace (Y := Y) hT
    (Ms := slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
      (Element.pump A.toBlocks₁₁ left right / 2))
    (by rw [trace_slowFlowMatrix]; linarith) hρ hC
  filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT one_pos,
    BlockAveraging.eventually_lt_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  obtain ⟨ρ, hρm, hρ1⟩ := hε P Q R S hP hQ hR hS
  exact ⟨ρ, by rw [heq]; exact hρm, hρ1⟩

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Negative first-order damping in physical coordinates, with a remainder.** As
`physical_unstable_damping` for `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)`, `R_ε` continuous and
bounded uniformly for small `ε`: `Re λ₁ > 0` gives Floquet instability for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_unstable_R_damping {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hs : 0 < (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJR A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) := by
  rw [BlockAveraging.shift_conj P Q A0'] at hs
  have hs' : 0 - shiftRe (Q * A0' * P) < 0 := by simp at hs; linarith
  obtain ⟨hRc', hRb'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hRc hRb
  have h := averagingR_unstable_damping (d := 0) hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
    (fun ε t => Q * Rm ε t * P) hε1 hRc' hRb' hs' hρ
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT hε1] with ε hε ⟨hε0, hεe⟩
  obtain ⟨ρ, hρ, hn1⟩ := hε
  refine ⟨ρ, ?_, hn1⟩
  have hfun : physJR A0c A0' A1 Rm ω ε = fun t => P * fullR 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
      (fun ε t => Q * Rm ε t * P) ε t * Q :=
    funext fun t => BlockAveraging.physJR_eq hPQ hA0 A0' A1 Rm ε t
  rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
    (BlockAveraging.continuous_fullR _ _ _ _ _ _ _ _ (hRc' ε hε0 hεe.le)) hPQ hQP hT]
  rw [Periodic.monodromy, zero_add] at hρ
  exact BlockAveraging.spectrum_conj hQP hρ

/-- **Negative first-order damping along a forced orbit.** For `ẏ = A y + ε b(t) + N_ε(t, y)` with
the hypotheses of `ForcedOrbit.orbit_floquet_unstable` (the forced orbit, its Jacobian
`J_ε(t, y) = A + D_x y + ε D_u(t) + O(‖y‖² + ε²)` and the link `D_x y_p + D_u = A₀' +
Re{A₁ e^{jωt}}`), with `Re λ₁ > 0` (`λ₁ = u A₀' r`) in place of the threshold: for all small
`ε > 0` the forced orbit exists, and the variational equation along every forced orbit in the
ball of radius `cε` is Floquet unstable, whatever `A₁`. -/
@[tmio T, powerlib_foundation] theorem orbit_floquet_unstable_damping {A Minv : Matrix X X ℝ}
    {T : ℝ} (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hlink : ∀ t, Dx (yp t) + Du t = A0' + modX A1 ω t)
    (hs : 0 < (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        Periodic.FloquetUnstable (fun t => Jf ε t (y t)) T := by
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ :=
    ForcedOrbit.orbit_variational hT hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc
      hJ hpp hpd A0' A1 hlink
  have h := physical_unstable_R_damping hω hPQ hQP As hA0 A0' A1 Rm hε1 hRc hRb hs hsr
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3, hTω]
    exact hε

/-- **Negative first-order damping along the forced orbit of a smooth model.** For a vector field
`F(x, w)` of class `C³` at an equilibrium `F(q₀) = 0`, the input `w₀ + εV̂ cos ωt` and the state
perturbation `εA₀'`, with real modal coordinates of `∂ₓF(q₀)` (the pair `±jω/2`, a stable block
with `ρ(e^{TA_s}) < 1`), the first-order forced response `z` and `Re(u A₀' r) > 0`: for all small
`ε > 0` the forced orbit exists in a ball of radius `cε`, and the variational equation along
every such orbit is Floquet unstable, for every amplitude `V̂`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_unstable_damping
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hs : 0 < (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
          (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) := by
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    ForcedOrbit.smooth_estimates hF hF0 Vh ω A0'
  obtain ⟨Minv, hL, hR⟩ := ForcedOrbit.exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := ForcedOrbit.smooth_link F q0 hω.ne' hz A0'
  have h := orbit_floquet_unstable_damping (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0
    hNL hKJ hKD hDx hDu hJc hJ hpp hpd hω rfl hPQ hQP As hA0 hsr A0' (smA1 F q0 Vh z) hlink hs
  simp only [ForcedOrbit.smN_rhs] at h
  exact h

end Physical

end powerlib.ParametricResonance.NegativeDamping
