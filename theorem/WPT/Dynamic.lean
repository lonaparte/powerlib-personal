import theorem.WPT.DynamicSS
import theorem.WPT.DynamicLCC

/-! # Quasi-static dynamic (in-motion) inductive power transfer

A receiver coil moves along a track of transmitter coils. Its position `x` along the track sets the
mutual inductance `M x` of the coil pair through a given coupling profile `M : ℝ → ℝ`; every other
parameter of the link is fixed. Read quasi-statically, the link at position `x` is the stationary
link of `theorem/WPT/Link.lean` and `theorem/WPT/Compensation.lean` with mutual inductance `M x`.
Two design facts of the track follow. On a series–series (SS) track with lossy windings, every
operating point with a nonzero primary current, at every position, runs at most at the maximum
efficiency `η_max` of the peak coupling `M̄ ≥ |M x|`. A tuned double-sided LCC track with a
lossless secondary winding delivers at position `x` the power `R_L (ωM(x))² |V|²/(X₁X₂)²`: the
power profile along the track is `M(x)²` times a factor that does not depend on the position, and
the load enters only that factor, so the shape of the profile is the same for every load. The time
integral of the profile over a pass along `[a, b]` at constant speed `v > 0` is
`R_L (ω|V|/(X₁X₂))² (1/v) ∫_a^b M(x)² dx`.

The development is split into proof layers: the track (`theorem/WPT/DynamicTrack.lean`), the SS
track (`theorem/WPT/DynamicSS.lean`) and the LCC track (`theorem/WPT/DynamicLCC.lean`); this module
imports them all.

Model boundary.
* Track: the receiver position `x : ℝ` along the track; a coupling profile `M : ℝ → ℝ` gives the
  mutual inductance `M x` of the coil pair at `x` (`trackCoils`, `trackLCC`). The winding
  resistances, self-inductances, compensation elements, load, angular frequency `ω` and source
  voltage `V` are fixed and do not depend on the position.
* Quasi-static: at every position the link is in sinusoidal steady state, the phasor equations
  `Link.Solves` of the SS link `ssLink` or `LCC.Solves` of the double-sided LCC network at the
  mutual inductance `M x`. This reading presumes motion much slower than the electrical
  dynamics; no hypothesis of the theorems expresses or checks that. The
  boundaries of `theorem/WPT/Link.lean` and `theorem/WPT/Compensation.lean` apply at each position
  (ideal sinusoidal voltage source, resistive load, linear coils; no inverter, rectifier,
  harmonics or control).
* Excluded: the switching transients of energizing and de-energizing track segments, the
  electrical dynamics of the resonant tanks during the motion, speed-induced effects, and the
  parametric excitation of the circuit by a fast-varying coupling `M(x(t))`.
* SS track: positive winding resistances, `ω ≠ 0`, load `R_L ≥ 0`, operating points with nonzero
  primary current. LCC track: tuning `LCC.Tuned X₁ X₂` (it does not involve `M`), lossless
  secondary winding, `ω, X₁, X₂ ≠ 0`.
* The pass: constant speed `v > 0`, position `a + v t` at time `t`, the times `0 ≤ t ≤ (b − a)/v`
  for `a ≤ b`; its energy is read as the time integral of the quasi-static power profile
  `lccPower`. The identity is one of Mathlib interval integrals and holds for every coupling
  profile (a non-integrable integrand has integral zero on both sides); it is a statement about
  the energy only when `M²` is interval integrable on `[a, b]`.

Source: roadway-powered and in-motion inductive power transfer for transportation (Covic and Boys,
*IEEE J. Emerg. Sel. Topics Power Electron.* 1 (2013) 28–41; Choi, Gu, Jeong and Rim, *IEEE J.
Emerg. Sel. Topics Power Electron.* 3 (2015) 18–36); the stationary SS and double-sided LCC links
of `theorem/WPT/Link.lean` and `theorem/WPT/Compensation.lean`.

Results.
* `theorem/WPT/DynamicTrack.lean`: `trackCoils` (the coil pair with mutual inductance `M x`),
  `trackLCC` (the LCC network whose coil pair has mutual inductance `M x`).
* `theorem/WPT/DynamicSS.lean`: `ssTrack_efficiency_le` (with `|M x| ≤ M̄` for every `x`, every
  operating point with nonzero primary current at every position has efficiency at most `η_max`
  at `(ωM̄)²`, from `ssLink_efficiency_le` and `Link.maxEfficiency_strictMono`).
* `theorem/WPT/DynamicLCC.lean`: `lccPower` (the power profile `R_L (ωM(x))² |V|²/(X₁X₂)²`),
  `lccTrack_outputPower` (the output power at position `x` is `lccPower` at `x`, from
  `LCC.outputCurrent_eq`), `lccPower_eq` (`lccPower = R_L (ω|V|/(X₁X₂))² M(x)²`: proportional to
  `M(x)²` with a factor independent of the position), `lccPower_passEnergy` (the time integral of
  `lccPower` over a pass along `[a, b]` at speed `v > 0` is
  `R_L (ω|V|/(X₁X₂))² (1/v) ∫_a^b M(x)² dx`).
-/
