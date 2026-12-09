import theorem.Dynamics.State

/-! # The two-state grid-forming swing behind a quasi-static line: common parameters

The parameter record shared by the two port readings of the reduced two-state grid-forming (GFM)
converter — a voltage source behind a quasi-static line, synchronized by a
virtual-synchronous-machine swing law: the set-point port
(`theorem/GridTiedConverter/GFM/Discrete/SwingPort.lean`) and the grid-frequency port
(`theorem/GridTiedConverter/GFM/Discrete/DualPort.lean`). Each reading extends the record with its
own sign of the line coefficient (`A > 0`, `A ≥ 0`) and chooses its own field and output.

Model boundary.
* State `x = (δ, Δω) : Dynamics.State 2`, in this order: angle of the internal voltage relative to
  the grid voltage (rad) and angular-frequency deviation from the nominal frequency (rad/s); per
  unit, dq frame rotating at the nominal frequency, stiff grid `V∠0`.
* Parameters: virtual inertia `M > 0`, damping `D ≥ 0`, the export-positive active power of the
  quasi-static line `P(δ) = c₀ + A sin(δ − α)` (`c₀ = E² R/|Z|²`, `A = E V/|Z|`,
  `α = atan2(R, X)`), set-point `P_ref`; the sign of `A` is left to the reading.
* A model is a parameter set with a selected angle `δ*`, read in the coordinates
  `z = x − (δ*, 0)`.
* Excluded: power filter, reactive-power/voltage loop (constant `E`), inner loops, line dynamics,
  current limiting, PLL, delays, PWM.

Source: work-sync GFM study note t9 (scratchpad `gfm/t9-discrete/REPORT-coord.md`); base model
`gfm/base-model.md`, Layer 1.

Results.
* `SwingLine.Params` (the common parameters), `SwingLine.Params.power` (the power
  characteristic), `SwingLine.Model` (a parameter set of a reading with a selected angle),
  `SwingLine.Model.point` (the selected point `(δ*, 0)`). Definitions only.
-/

noncomputable section

namespace powerlib.GFM.SwingLine

open powerlib.Dynamics (State)

/-- Common parameters of the two-state GFM swing synchronization behind a quasi-static line:
inertia `M > 0`, damping `D ≥ 0`, the power characteristic `P(δ) = c₀ + A sin(δ − α)` (the sign of
`A` is fixed by each port reading), and the active-power set-point `P_ref`. -/
structure Params where
  M : ℝ
  D : ℝ
  c0 : ℝ
  A : ℝ
  α : ℝ
  Pref : ℝ
  M_pos : 0 < M
  D_nonneg : 0 ≤ D

attribute [powerlib_domain] Params.M_pos Params.D_nonneg

/-- The export-positive active power of the quasi-static line, `P(δ) = c₀ + A sin(δ − α)`. -/
def Params.power (g : Params) (δ : ℝ) : ℝ := g.c0 + g.A * Real.sin (δ - g.α)

/-- A model of a port reading with parameter record `P`: a parameter set with a selected angle
`δ*`. -/
structure Model (P : Type) where
  /-- The parameters. -/
  p : P
  /-- The selected angle `δ*`. -/
  δs : ℝ

/-- The selected point `(δ*, 0)`. -/
def Model.point {P : Type} (m : Model P) : State 2 := WithLp.toLp 2 ![m.δs, 0]

end powerlib.GFM.SwingLine
