import theorem.NormalForm.Hopf
import theorem.Potential.DoubleWell

/-! # Radial linearization rate at the Hopf cycle

The radial amplitude equation `ṙ = μ r + l₁ r³` of the truncated Hopf normal form has the cycle
radius `R = √(−μ/l₁)` as an equilibrium with linearization rate `−2μ`. For the normal form of a
limit cycle used by the periodogram method this identifies the parameters of the limit-cycle
row of Table 3-1: amplitude `λ = √γ`, frequency `α = ω_h`, and amplitude-relaxation rate
`2γ = 2λ²` (the rate of the amplitude fluctuation `p` in (3-28) and (3-36)).

Scope.
* The truncated Hopf normal form `Hopf.Params` / `Hopf.field` of
  `theorem/NormalForm/Hopf.lean`: deterministic, continuous time, no noise, no `O(|z|⁴)`
  remainder. Its polar form (`Hopf.radius_hasDerivWithinAt`: `ṙ = μr + l₁r³` along solutions;
  `Hopf.angular_identity`: `θ̇ = ω₀ + κr²`), the invariant circle, its frequency and its
  attraction (`Hopf.supercritical_isAttractingLimitCycle`) are used from there, not restated.
* The noise terms of (3-26)–(3-28) and the report's claim that the amplitude fluctuation is an
  Ornstein–Uhlenbeck process are outside the scope: only the deterministic linearization rate
  that (3-28) assigns to that process is proved here. A normal form, not an engineering model.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.6.1,
eqs. (3-26)–(3-28) and Table 3-1 (limit-cycle row).

Results.
* `radialField` — `r ↦ μr + l₁r³`, the radial field of `Hopf.radius_hasDerivWithinAt`, the
  double-well gradient `Potential.doubleWellGrad (−μ) l₁` of `theorem/Potential/DoubleWell.lean`.
* `radialField_radius`, `hasDerivAt_radialField_radius` — for `l₁ ≠ 0` and `−μ/l₁ ≥ 0` the cycle
  radius `R = √(−μ/l₁)` is an equilibrium of the radial field and its linearization rate there
  is `−2μ` (exactly, not to leading order): `Potential.doubleWellGrad_of_sq`,
  `Potential.hasDerivAt_doubleWellGrad_of_sq` at `a = −μ`, `b = l₁`.
* `tr110Params`, `tr110_limitCycle`, `tr110_radialRate` — for (3-26) without noise, `ż = (γ + iω_h) z − |z|² z`
  (`μ = γ`, `ω₀ = ω_h`, `l₁ = −1`, `κ = 0`) and `γ > 0`: radius `√γ`, cycle frequency `ω_h`, and
  radial rate `−2γ = −2(√γ)²`, i.e. `λ = √γ`, `α = ω_h` and the OU rate `2λ²` of (3-36). With
  `ω_h ≠ 0` the cycle is an attracting limit cycle by `Hopf.supercritical_isAttractingLimitCycle`
  (`μ = γ > 0`, `l₁ = −1 < 0`).
-/

noncomputable section
namespace powerlib.NormalForm.Hopf

/-- The radial field `r ↦ μ r + l₁ r³` of the truncated Hopf normal form: the double-well
gradient `Potential.doubleWellGrad (−μ) l₁`. -/
abbrev radialField (p : Params) (r : ℝ) : ℝ := Potential.doubleWellGrad (-p.μ) p.l₁ r

/-- The cycle radius is an equilibrium of the radial field (`Potential.doubleWellGrad_of_sq`). -/
@[tmio M, powerlib_foundation] theorem radialField_radius (p : Params) (hl : p.l₁ ≠ 0)
    (hR : 0 ≤ -p.μ / p.l₁) : radialField p (radius p) = 0 :=
  Potential.doubleWellGrad_of_sq hl (radius_sq p hR)

/-- **Radial linearization rate at the cycle**: `d/dr (μr + l₁r³)` at `R = √(−μ/l₁)` is `−2μ`
(`Potential.hasDerivAt_doubleWellGrad_of_sq`). -/
@[tmio M, powerlib_foundation] theorem hasDerivAt_radialField_radius (p : Params) (hl : p.l₁ ≠ 0)
    (hR : 0 ≤ -p.μ / p.l₁) : HasDerivAt (radialField p) (-2 * p.μ) (radius p) :=
  (Potential.hasDerivAt_doubleWellGrad_of_sq hl (radius_sq p hR)).congr_deriv (by ring)

/-- Parameters of TR-110 (3-26) without noise: `μ = γ`, `ω₀ = ω_h`, `l₁ = −1`, `κ = 0`. -/
def tr110Params (γ ωh : ℝ) : Params := ⟨γ, ωh, -1, 0⟩

/-- **Table 3-1, limit-cycle row: amplitude and frequency.** For `ż = (γ + iω_h) z − |z|² z`,
`γ ≥ 0`: the cycle radius is `√γ` (`λ`) and the cycle frequency is `ω_h` (`α`). -/
@[tmio M, powerlib_foundation] theorem tr110_limitCycle (γ ωh : ℝ) :
    radius (tr110Params γ ωh) = √γ ∧ frequency (tr110Params γ ωh) = ωh :=
  ⟨by simp [radius, tr110Params], by simp [frequency, tr110Params]⟩

/-- **Table 3-1, limit-cycle row: amplitude-relaxation rate.** For `γ > 0` the radial
linearization rate at the cycle is `−2γ = −2(√γ)²` (the OU rate `2λ²` of the amplitude
fluctuation). -/
@[tmio M, powerlib_foundation] theorem tr110_radialRate {γ : ℝ} (hγ : 0 < γ) (ωh : ℝ) :
    HasDerivAt (radialField (tr110Params γ ωh)) (-2 * √γ ^ 2) (radius (tr110Params γ ωh)) := by
  rw [Real.sq_sqrt hγ.le]
  exact hasDerivAt_radialField_radius (tr110Params γ ωh) (by simp [tr110Params])
    (by simp [tr110Params]; exact hγ.le)

end powerlib.NormalForm.Hopf
