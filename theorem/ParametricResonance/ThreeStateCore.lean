import theorem.ParametricResonance.BlockCoreClosedForm

/-! # A three-state core on its first-order boundary, decided in closed form

`BlockCoreClosedForm.block_boundary` decides the first-order boundary of every block core by the
sign of `BlockCoreClosedForm.blockMixed`. This file evaluates it for the simplest core with a
stable block: the critical pair `−εs ± j(ω/2 − εd)` pumped by `ε Re{A₁₁ e^{jωt}}`, one stable real
mode `a` (`Y = Fin 1`, `E = e^{Ta}`, `T = 2π/ω`), coupled to the pair by a constant `O(ε)` column
`β` (stable mode → pair) and row `γ` (pair → stable mode); the stable mode may carry its own
modulation `c` and shift `b`, which do not enter at this order.

For one real mode the rotating Sylvester solution is `Z (aI − (ω/2)J)⁻¹`
(`BlockCoreClosedForm.sylv_fin_one`, `BlockCoreClosedForm.lamInv`), the modulated couplings vanish
and `N_eff = N₂(stdForm s d ω A₁₁) − T P(βγ) (aI − (ω/2)J)⁻¹` (`P` the rotating average, the part
commuting with `J`): the one-period gain `e^{Ta}` of the stable mode drops out, and the stable mode
acts through the rotating resolvent `(a − jω/2)⁻¹` alone — the second-order eigenvalue shift of
the critical pair by adiabatic elimination of the stable mode. The decisive quantity is
`coreMixed = d|g'|²/(4ω) + 2 Re{(s − jd)(p + jq)/(a − jω/2)}`,
`p + jq = ((β₀γ₀ + β₁γ₁) + j(β₁γ₀ − β₀γ₁))/2`, `g' = SecondOrder.antiPump A₁₁`
(`blockMixed_coreAB`), and the verdict is an explicit inequality in the entries of the core
(`three_state_boundary`).

Scope.
* Core: `BlockAveraging.fullN s d ω [a] (coreA A₁₁ c) (coreB β γ b) 0 ε` — pump only on the critical
  block (`A₁₂ = A₂₁ = 0`), constant coupling `β`, `γ`, no first-order shift of the pair
  (`B₁₁ = 0`, so `shiftRe = shiftIm = 0`); `a < 0` for `ρ(E) < 1`; the boundary
  `s² + d² = |g/2|²`, `s > 0`; statements for all small `ε > 0`.
* Not covered here: modulated coupling, a first-order shift of the pair, larger stable blocks —
  `BlockCoreClosedForm.block_boundary`; `coreMixed = 0` is decided at third order in closed form by
  `ThreeStateThirdOrderGeneral.three_state_core_third_order`
  (`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`).
* Generic mathematics; no model family. No engineering instance is given here; the flux-decay
  (Heffron–Phillips) machine with a pumped synchronizing coefficient is
  `theorem/PowerSystem/Synchronous/FluxDecayParametric.lean`.

Source: the wave-6 question of this library (a closed form of `BlockBoundary.effSecond` for a
concrete core); `BlockCoreClosedForm.block_boundary`, `BlockCoreClosedForm.blockMixed`
(`theorem/ParametricResonance/BlockCoreClosedForm.lean`); second-order perturbation of a critical
eigenvalue by a coupled stable mode (Kato, *Perturbation Theory for Linear Operators*, the
reduction process).

Results.
* `coreA`, `coreB` — the core.
* `coreMixed`, `blockMixed_coreAB` — the decisive quantity, `blockMixed = coreMixed` on the core.
* `three_state_boundary` — the boundary verdict by the sign of `coreMixed`.

Corrections.
The expected form `N_eff = (N₂)_crit + T² F̄₁₂F̄₂₁ e^{Ta}/(1 + e^{Ta})` (with the critical block of
the second Picard term taken alone) is not what the computation gives: the Schur term
`(1 + E) L βγ L` (`L = (aI − (ω/2)J)⁻¹`) is cancelled by the `E`-dependent part of the excursion
term contained in `(N₂)₁₁`, and `N_eff` does not depend on `e^{Ta}`
(`BlockCoreClosedForm.effSecond_eq_sub`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateCore

open Matrix Complex Filter Topology
open TwoToOne (left right)
open BlockAveraging (fullN shiftRe shiftIm)
open BlockCoreClosedForm (blockMixed)

/-! ## The three-state core: a pumped pair coupled to one stable real mode -/

section Core

/-- The modulation of the core: the pump `A₁₁` on the critical pair and a modulation `c` of the
stable mode; no modulated coupling between them. -/
def coreA (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks A₁₁ 0 0 !![c]

/-- The constant `O(ε)` part of the core: the pair is fed by the stable mode through the column
`β` and feeds it through the row `γ`; `b` shifts the stable mode. -/
def coreB (β : Matrix (Fin 2) (Fin 1) ℝ) (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) :
    Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks 0 β γ !![b]

/-- **The decisive quantity of the three-state core** on its first-order boundary:
`d|g'|²/(4ω) + 2(s(pa − qν) + d(pν + qa))/(a² + ν²)`, `ν = ω/2`, with the anti-resonant pump
`g' = SecondOrder.antiPump A₁₁` and the rotation-invariant part `p I + q J` of the coupling
`βγ`: `p = (β₀γ₀ + β₁γ₁)/2`, `q = (β₁γ₀ − β₀γ₁)/2`. -/
def coreMixed (s d ω a : ℝ) (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) : ℝ :=
  d * ‖SecondOrder.antiPump A₁₁‖ ^ 2 / (4 * ω) +
    2 * (s * ((β 0 0 * γ 0 0 + β 1 0 * γ 0 1) / 2 * a - (β 1 0 * γ 0 0 - β 0 0 * γ 0 1) / 2 *
        (ω / 2)) +
      d * ((β 0 0 * γ 0 0 + β 1 0 * γ 0 1) / 2 * (ω / 2) +
        (β 1 0 * γ 0 0 - β 0 0 * γ 0 1) / 2 * a)) / (a ^ 2 + (ω / 2) ^ 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **On the three-state core the block quantity is `coreMixed`**: for the pumped pair coupled by
a constant column `β` and row `γ` to one real stable mode `a` (`coreA`, `coreB`),
`blockMixed s d ω [a] (coreA A₁₁ c) (coreB β γ b) = coreMixed s d ω a A₁₁ β γ`. -/
@[tmio T, powerlib_foundation] theorem blockMixed_coreAB {ω : ℝ} (hω : 0 < ω) (s d a : ℝ)
    (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) :
    blockMixed s d ω !![a] (coreA A₁₁ c) (coreB β γ b) = coreMixed s d ω a A₁₁ β γ := by
  have h1 : a ^ 2 + (ω / 2) ^ 2 ≠ 0 := by positivity
  have h1' : a ^ 2 + (-(ω / 2)) ^ 2 ≠ 0 := by rw [neg_sq]; positivity
  have h9 : a ^ 2 + (3 * ω / 2) ^ 2 ≠ 0 := by positivity
  rw [BlockCoreClosedForm.blockMixed, BlockCoreClosedForm.couplingP,
    BlockCoreClosedForm.couplingN, BlockCoreClosedForm.sylv_fin_one h1,
    BlockCoreClosedForm.sylv_fin_one h1', BlockCoreClosedForm.sylv_fin_one h9,
    coreMixed]
  simp [BlockCoreClosedForm.critMixed, BlockCoreClosedForm.projC, BlockCoreClosedForm.antiShift,
    BlockCoreClosedForm.upPlus, BlockCoreClosedForm.upMinus, BlockCoreClosedForm.lowMinus,
    BlockCoreClosedForm.lowThree, BlockCoreClosedForm.fundSkew, BlockCoreClosedForm.lamInv,
    coreA, coreB, Transform.J, Element.pump, SecondOrder.antiPump, left, right, shiftRe, shiftIm,
    Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Complex.sq_norm,
    Complex.normSq_apply, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, Matrix.of_apply]
  ring

/-- **The three-state core on its first-order boundary, decided in closed form.** For the core
`BlockAveraging.fullN s d ω [a] (coreA A₁₁ c) (coreB β γ b) 0 ε` — the critical pair
`−εs ± j(ω/2 − εd)` pumped by `ε Re{A₁₁ e^{jωt}}`, one stable real mode `a < 0`, and the constant
coupling `ε(β, γ)` between them — on the first-order boundary `s² + d² = |g/2|²`, `s > 0`
(`g = u A₁₁ r̄`): for all small `ε > 0`, `coreMixed > 0` puts every Floquet multiplier inside the
unit circle and `coreMixed < 0` gives Floquet instability, where
`coreMixed = d|g'|²/(4ω) + 2(s(pa − qω/2) + d(pω/2 + qa))/(a² + ω²/4)`
`= d|g'|²/(4ω) + 2 Re{(s − jd)(p + jq)/(a − jω/2)}`. The stable mode shifts the second-order
verdict through the rotating resolvent `(a − jω/2)⁻¹`; its one-period gain `e^{Ta}`, its own
modulation `c` and shift `b` drop out. The case `Y = Fin 1` of
`BlockCoreClosedForm.block_boundary` (`blockMixed_coreAB`). -/
@[tmio T, powerlib_foundation] theorem three_state_boundary {s d ω a : ℝ} (hω : 0 < ω)
    (ha : a < 0) (A₁₁ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (β : Matrix (Fin 2) (Fin 1) ℝ)
    (γ : Matrix (Fin 1) (Fin 2) ℝ) (b : ℝ) (hs : 0 < s)
    (hb : s ^ 2 + d ^ 2 = ‖Element.pump A₁₁ left right / 2‖ ^ 2) :
    (0 < coreMixed s d ω a A₁₁ β γ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (fullN s d ω !![a] (coreA A₁₁ c) (coreB β γ b) 0 ε) (2 * Real.pi / ω)
          0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (coreMixed s d ω a A₁₁ β γ < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (fullN s d ω !![a] (coreA A₁₁ c) (coreB β γ b) 0 ε) (2 * Real.pi / ω)) := by
  have hre : shiftRe (coreB β γ b) = 0 := by simp [shiftRe, coreB]
  have him : shiftIm (coreB β γ b) = 0 := by simp [shiftIm, coreB]
  have hA : (coreA A₁₁ c).toBlocks₁₁ = A₁₁ := toBlocks_fromBlocks₁₁ _ _ _ _
  have h := BlockCoreClosedForm.block_boundary (s := s) (d := d) hω !![a] (coreA A₁₁ c)
    (coreB β γ b)
    (by rw [hre, sub_zero]; exact hs) (by rw [hre, him, sub_zero, sub_zero, hA]; exact hb)
    (BlockAveraging.spectralRadius_expS_fin_one_lt_one ha (by positivity))
  rwa [blockMixed_coreAB hω] at h

end Core

end powerlib.ParametricResonance.ThreeStateCore
