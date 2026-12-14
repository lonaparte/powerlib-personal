import theorem.ParametricResonance.TwoStateThirdOrder
import theorem.ParametricResonance.ForcedOrbitSecond

/-! # Two-state forced orbits with `Δ = 0`: `Δ₃` of both signs and zero

On the degenerate first-order boundary `Δ = 0` the forced orbit is decided by the sign of `Δ₃`
(`ForcedOrbitThird.orbit_boundary_third`). For the forced Duffing oscillator `Δ₃ > 0` on `Δ = 0`,
and the question was whether `Δ₃ > 0` holds for every two-state forced system. It does not. This
file computes `Δ` and `Δ₃` exactly for the family
`ẍ + x + x² + β x³ − δ x ẋ² = 3ε cos 2t − ε ẋ` (damping `σ = 1/2`, zero detuning, drive on the
first-order boundary): `Δ = 0` and
`Δ₃ = π²(5563 − 1728b + 8640d + 6480b² − 17280bd + 11520d²)/11520` (`b = β`, `d = δ`), which
takes both signs and vanishes on a conic.

* The system in modal coordinates `z = (x, −ẋ)`: `ż = base(0, 1) z + ε(0, −3 cos 2t) + ε A₀' z +
  Q(z, z) + C(z, z, z)`, `Q(z, z) = (0, z₁²)`, `C(z, z, z) = (0, b z₁³ − d z₁ z₂²)` (`ω = 2`,
  `T = π`); the forced responses `y₁ = (−cos 2t, −2 sin 2t)`, `y₂`, `y₃` (`cexY1`, `cexY2`,
  `cexY3`, verified to solve `ẏₖ = A yₖ + hₖ`, `cex_responses`); the variational data
  `A₁ = A₀' + 2Q(y₁, ·)`, `A₂ = 2Q(y₂, ·) + 3C(y₁, y₁, ·)`, `A₃ = 2Q(y₃, ·) + 6C(y₁, y₂, ·)`
  (`cexA1`, `cexA2`, `cexA3`) and their rotating-frame forms `R(−t) Aₖ R(t)` (`cexF`, `cexG`,
  `cexH`).
* The averaged matrices (`cex_primitives`, `cex_averages`): explicit near-identity coefficients
  `U₁`, `U₂`, `U₃` (trigonometric polynomials of degree `≤ 8`, `cexP1`, `cexP2`, `cexP3`) verify
  the averaging recursion of `TwoStateThird.avg_of_prim`, with `Λ₁ = [[−1/2, −1/2], [−1/2, −1/2]]`
  and `Λ₂`, `Λ₃` affine in `(b, d)` (`cexL2`, `cexL3`).
* The verdicts: `two_state_family` (`λ₁ = −1/2`, `g = −j`: the boundary `|λ₁| = |g/2|`;
  `Δ = π mixedDet(Λ₁, Λ₂) = 0`; `Δ₃ = π²(det Λ₂ + mixedDet(Λ₁, Λ₃))` in closed form, through
  `TwoStateThird.two_state_boundary_avg`); `two_state_counterexample` (`b = −2`, `d = −3/2`:
  `Δ₃ = −(3941/11520) π² < 0`); `two_state_degenerate` (`b = −5563/4752`, `d = −5563/6336`:
  `Δ₃ = 0`); `two_state_duffing` (`d = 0`, every `b`: `Δ₃ > 0`).

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model. The decisive quantities are
  exact (polynomials in `b`, `d` times `π²`).
* The analytic hypotheses of `ForcedOrbitThird.smooth_orbit_boundary_third` (the iterated Fréchet
  derivatives of this polynomial field) are discharged in
  `theorem/ParametricResonance/TwoStateCounterexampleOrbit.lean`: the field `cexField` has these
  data (`cex_smooth_data`), the forced orbit is unstable for `Δ₃ < 0` and stable for `Δ₃ > 0` at
  L0 (`two_state_family_L0`, `two_state_counterexample_unstable`, `two_state_duffing_stable`),
  and `μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴) = −1 + (Δ₃/π) ε³ + O(ε⁴)`
  (`two_state_family_multiplier`) lies below `−1` for `Δ₃ < 0`.
* At the degenerate point `Δ = Δ₃ = 0` the first two coefficients `κ₁`, `κ₂` of
  `SeriesAllOrders.orbit_all_orders` vanish (`SeriesAllOrders.physSeries_kappa_low`); the next
  nonvanishing one decides: the variational matrix along the forced orbit of an analytic field is
  a power series in `ε` (`ForcedOrbitAnalytic.jacobian_series`,
  `SmoothAllOrders.smooth_orbit_all_orders`, `SmoothAllOrders.analytic_kappa_low`; for this family
  `TwoStateConicAllOrders.two_state_conic_all_orders`, with `κ₃ = 0` by reversibility,
  `TwoStateReversible.two_state_kappa_three`).
* Numerically (a research note, not a theorem): the critical multiplier of the actual forced
  orbit at `b = −2`, `d = −3/2` is `μ_c ≈ −1 − 1.0747 ε³` (`(3941/11520) π = 1.07474`); at the
  degenerate point `μ_c + 1 ≈ 1.2540 ε⁵` (`κ₃ = 0` is proved,
  `TwoStateReversible.two_state_kappa_three`; `κ₄ ≈ −1.254`).

Source: the open question of the wave-10 report of this library (whether `Δ₃ > 0` always holds for
two states; the forced Duffing oscillator has `Δ₃ > 0` on both branches of `Δ = 0`);
`TwoStateThird.frameThirdR_avg`, `TwoStateThird.two_state_boundary_avg`,
`TwoStateThird.avg_congr`, `TwoStateThird.avg_of_prim`, `ForcedOrbitSecond.orbitMixed`,
`RemainderThird.physThird`; third-order perturbation of a forced periodic orbit (Nayfeh–Mook,
*Nonlinear Oscillations*, Ch. 5).

Results.
* `rot_eq` — the rotation in entries.
* `cexY1`, `cexY2`, `cexY3`, `cexA1`, `cexA2`, `cexA3`, `cexF`, `cexG`, `cexH`, `cexP1`, `cexP2`,
  `cexP3`, `cexL1`, `cexL2`, `cexL3`, `cexA0'`, `cexA1c`, `cexR2`, `cexR3` — the data.
* `cex_responses`, `cex_primitives`, `cex_averages` — the forced responses and the averaged
  matrices.
* `two_state_family` — `Δ = 0` and `Δ₃` in closed form on the family.
* `two_state_counterexample`, `two_state_degenerate`, `two_state_duffing` — `Δ₃ < 0`, `Δ₃ = 0`,
  `Δ₃ > 0`.

Corrections.
* `Δ₃ > 0` is not a property of every two-state forced system on `Δ = 0`: it holds for the forced
  Duffing oscillator, but a cubic term `x ẋ²` can make it negative or zero.

Family and connection conclusions.
None: static evidence on periodically forced ODEs (normalized forced oscillators; Floquet data).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateCounterexample

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open TwoStateThird
open Transform (rot)
open TwoToOne (left right)
open Transform (complexSymm)
open BlockAveraging (physLeft physRight)

/-! ## Explicit `2 × 2` matrix functions -/

@[tmio T, powerlib_foundation] private theorem mat2_decomp (a b c d : ℝ) :
    !![a, b; c, d] = a • !![(1 : ℝ), 0; 0, 0] + b • !![(0 : ℝ), 1; 0, 0] +
      c • !![(0 : ℝ), 0; 1, 0] + d • !![(0 : ℝ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[tmio T, powerlib_foundation] private theorem hasDerivAt_mat2 {a b c d : ℝ → ℝ}
    {a' b' c' d' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun t => !![a t, b t; c t, d t]) !![a', b'; c', d'] t := by
  have h := (((ha.smul_const !![(1 : ℝ), 0; 0, 0]).add (hb.smul_const !![(0 : ℝ), 1; 0, 0])).add
    (hc.smul_const !![(0 : ℝ), 0; 1, 0])).add (hd.smul_const !![(0 : ℝ), 0; 0, 1])
  rw [mat2_decomp a' b' c' d']
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => mat2_decomp _ _ _ _)

@[tmio T, powerlib_foundation] private theorem continuous_mat2 {a b c d : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => !![a t, b t; c t, d t]) := by
  have e : (fun t => !![a t, b t; c t, d t]) = fun t => a t • !![(1 : ℝ), 0; 0, 0] +
      b t • !![(0 : ℝ), 1; 0, 0] + c t • !![(0 : ℝ), 0; 1, 0] + d t • !![(0 : ℝ), 0; 0, 1] :=
    funext fun t => mat2_decomp _ _ _ _
  rw [e]
  fun_prop

/-- A matrix function is differentiable with the derivative of its entries. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_of_entries
    {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h00 : HasDerivAt (fun t => P t 0 0) (D 0 0) t) (h01 : HasDerivAt (fun t => P t 0 1) (D 0 1)
        t)
    (h10 : HasDerivAt (fun t => P t 1 0) (D 1 0) t)
    (h11 : HasDerivAt (fun t => P t 1 1) (D 1 1) t) : HasDerivAt P D t := by
  have h := hasDerivAt_mat2 h00 h01 h10 h11
  rw [← Matrix.eta_fin_two D] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => Matrix.eta_fin_two (P s))

/-- The rotation in entries: `R(θ) = [[cos θ, −sin θ], [sin θ, cos θ]]`. -/
@[tmio T, powerlib_foundation] theorem rot_eq (θ : ℝ) :
    rot θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Transform.J]

/-! ## The forced responses and the rotating-frame data -/

/-- The first-order forced response `y₁ = (−cos 2t, −2 sin 2t)` (in `cos t`, `sin t`). -/
def cexY1 (t : ℝ) : Fin 2 → ℝ :=
  ![(-2 : ℝ) * Real.cos t ^ 2 + (1 : ℝ),
    (-4 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1)]

/-- The second-order forced response `y₂` (it does not depend on the cubic coefficients). -/
def cexY2 (t : ℝ) : Fin 2 → ℝ :=
  ![(4 / 15 : ℝ) * Real.cos t ^ 4 + (-4 / 15 : ℝ) * Real.cos t ^ 2 + (4 / 3 : ℝ) * (Real.cos t ^
      1 * Real.sin t ^ 1) + (-7 / 15 : ℝ),
    (16 / 15 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-8 / 3 : ℝ) * Real.cos t ^ 2 + (-8 / 15
        : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (4 / 3 : ℝ)]

/-- The third-order forced response `y₃` for the cubic coefficients `b`, `d`. -/
def cexY3 (b d t : ℝ) : Fin 2 → ℝ :=
  ![((-8 / 35 : ℝ) * b + (-32 / 35 : ℝ) * d + (-16 / 525 : ℝ)) * Real.cos t ^ 6 + ((12 / 35 : ℝ)
      * b + (48 / 35 : ℝ) * d + (8 / 175 : ℝ)) * Real.cos t ^ 4 + (-32 / 75 : ℝ) * (Real.cos t ^
      3 * Real.sin t ^ 1) + ((-22 / 35 : ℝ) * b + (16 / 105 : ℝ) * d + (796 / 525 : ℝ)) *
      Real.cos t ^ 2 + (16 / 75 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((9 / 35 : ℝ) * b +
      (-32 / 105 : ℝ) * d + (-134 / 175 : ℝ)),
    ((-48 / 35 : ℝ) * b + (-192 / 35 : ℝ) * d + (-32 / 175 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^
        1) + (128 / 75 : ℝ) * Real.cos t ^ 4 + ((48 / 35 : ℝ) * b + (192 / 35 : ℝ) * d + (32 /
        175 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-128 / 75 : ℝ) * Real.cos t ^ 2 + ((-44
        / 35 : ℝ) * b + (32 / 105 : ℝ) * d + (1592 / 525 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^
        1) + (16 / 75 : ℝ)]

/-- The near-identity coefficient `U₁` (an explicit primitive). -/
def cexP1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) * Real.cos t ^ 4 + (-1 : ℝ) * Real.cos t ^ 2 + (1 / 2 : ℝ) * (Real.cos t ^ 1 *
      Real.sin t ^ 1),
      (-1 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (1 / 2 : ℝ) * Real.cos t ^ 2 + (3 / 2 : ℝ) *
          (Real.cos t ^ 1 * Real.sin t ^ 1) + (-1 / 2 : ℝ);
      (-1 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (1 / 2 : ℝ) * Real.cos t ^ 2 + (-1 / 2 : ℝ)
          * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-1 / 2 : ℝ),
      (-1 : ℝ) * Real.cos t ^ 4 + (1 : ℝ) * Real.cos t ^ 2 + (-1 / 2 : ℝ) * (Real.cos t ^ 1 *
          Real.sin t ^ 1)]

/-- The near-identity coefficient `U₂`. -/
def cexP2 (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((-2 : ℝ) * b + (-16 / 3 : ℝ) * d + (-19 / 45 : ℝ)) * Real.cos t ^ 6 + ((3 : ℝ) * b + (10 :
      ℝ) * d + (121 / 120 : ℝ)) * Real.cos t ^ 4 + (-5 / 12 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^
      1) + ((-3 / 2 : ℝ) * b + (-4 : ℝ) * d + (-8 / 15 : ℝ)) * Real.cos t ^ 2 + (-1 / 6 : ℝ) *
      (Real.cos t ^ 1 * Real.sin t ^ 1) + ((1 / 2 : ℝ) * b + (-2 / 3 : ℝ) * d + (-19 / 360 : ℝ)),
      ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-11
          / 12 : ℝ) * Real.cos t ^ 4 + ((-7 / 2 : ℝ) * b + (-22 / 3 : ℝ) * d + (-131 / 360 : ℝ))
          * (Real.cos t ^ 3 * Real.sin t ^ 1) + (19 / 12 : ℝ) * Real.cos t ^ 2 + ((9 / 4 : ℝ) * b
          + (1 : ℝ) * d + (-149 / 240 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-2 / 3 : ℝ);
      ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-5
          / 12 : ℝ) * Real.cos t ^ 4 + ((-1 / 2 : ℝ) * b + (-10 / 3 : ℝ) * d + (-173 / 360 : ℝ))
          * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-1 / 4 : ℝ) * Real.cos t ^ 2 + ((3 / 4 : ℝ) * b
          + (-1 : ℝ) * d + (-5 / 16 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (2 / 3 : ℝ),
      ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ)) * Real.cos t ^ 6 + ((-3 : ℝ) * b + (-6 :
          ℝ) * d + (-31 / 120 : ℝ)) * Real.cos t ^ 4 + (11 / 12 : ℝ) * (Real.cos t ^ 3 * Real.sin
          t ^ 1) + ((3 / 2 : ℝ) * b + (-7 / 15 : ℝ)) * Real.cos t ^ 2 + (-1 / 3 : ℝ) * (Real.cos
          t ^ 1 * Real.sin t ^ 1) + ((-1 / 2 : ℝ) * b + (2 / 3 : ℝ) * d + (109 / 360 : ℝ))]

/-- The near-identity coefficient `U₃`. -/
def cexP3 (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((51 / 35 : ℝ) * b + (142 / 21 : ℝ) * d + (1181 / 12600 : ℝ)) * Real.cos t ^ 8 + ((-239 / 70
      : ℝ) * b + (-1616 / 105 : ℝ) * d + (-5267 / 12600 : ℝ)) * Real.cos t ^ 6 + ((23 / 12 : ℝ) *
      b + (58 / 9 : ℝ) * d + (257 / 600 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((46 / 35 :
      ℝ) * b + (324 / 35 : ℝ) * d + (509 / 6300 : ℝ)) * Real.cos t ^ 4 + ((-25 / 24 : ℝ) * b +
      (-149 / 18 : ℝ) * d + (-11429 / 7200 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((9 / 14 :
      ℝ) * b + (32 / 105 : ℝ) * d + (767 / 3150 : ℝ)) * Real.cos t ^ 2 + ((-5 / 4 : ℝ) * b + (7 /
      3 : ℝ) * d + (1277 / 720 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((-14 / 15 : ℝ) * d),
      ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ)) * (Real.cos t ^ 7 *
          Real.sin t ^ 1) + ((35 / 12 : ℝ) * b + (82 / 9 : ℝ) * d + (1151 / 1800 : ℝ)) * Real.cos
          t ^ 6 + ((93 / 35 : ℝ) * b + (4027 / 315 : ℝ) * d + (-2077 / 75600 : ℝ)) * (Real.cos t
          ^ 5 * Real.sin t ^ 1) + ((-53 / 8 : ℝ) * b + (-35 / 2 : ℝ) * d + (-6929 / 7200 : ℝ)) *
          Real.cos t ^ 4 + ((251 / 560 : ℝ) * b + (-1427 / 252 : ℝ) * d + (244921 / 302400 : ℝ))
          * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((33 / 8 : ℝ) * b + (19 / 2 : ℝ) * d + (2071 /
          7200 : ℝ)) * Real.cos t ^ 2 + ((-2903 / 1120 : ℝ) * b + (293 / 840 : ℝ) * d + (-164291
          / 201600 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((-5 / 12 : ℝ) * b + (-10 / 9 : ℝ)
          * d + (127 / 3600 : ℝ));
      ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ)) * (Real.cos t ^ 7 *
          Real.sin t ^ 1) + ((23 / 12 : ℝ) * b + (58 / 9 : ℝ) * d + (257 / 600 : ℝ)) * Real.cos t
          ^ 6 + ((12 / 7 : ℝ) * b + (2363 / 315 : ℝ) * d + (4667 / 15120 : ℝ)) * (Real.cos t ^ 5
          * Real.sin t ^ 1) + ((-5 / 8 : ℝ) * b + (-41 / 6 : ℝ) * d + (-10753 / 7200 : ℝ)) *
          Real.cos t ^ 4 + ((499 / 560 : ℝ) * b + (361 / 1260 : ℝ) * d + (96233 / 302400 : ℝ)) *
          (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-7 / 8 : ℝ) * b + (3 / 2 : ℝ) * d + (1483 / 1440
          : ℝ)) * Real.cos t ^ 2 + ((111 / 160 : ℝ) * b + (-3 / 8 : ℝ) * d + (71 / 640 : ℝ)) *
          (Real.cos t ^ 1 * Real.sin t ^ 1) + ((-5 / 12 : ℝ) * b + (-10 / 9 : ℝ) * d + (127 /
          3600 : ℝ)),
      ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ)) * Real.cos t ^ 8 + ((169 /
          70 : ℝ) * b + (408 / 35 : ℝ) * d + (-181 / 4200 : ℝ)) * Real.cos t ^ 6 + ((-35 / 12 :
          ℝ) * b + (-82 / 9 : ℝ) * d + (-1151 / 1800 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) +
          ((24 / 35 : ℝ) * b + (-454 / 105 : ℝ) * d + (1073 / 1400 : ℝ)) * Real.cos t ^ 4 + ((73
          / 24 : ℝ) * b + (113 / 18 : ℝ) * d + (141 / 800 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^
          1) + ((-23 / 14 : ℝ) * b + (38 / 105 : ℝ) * d + (-7933 / 12600 : ℝ)) * Real.cos t ^ 2 +
          ((1 / 4 : ℝ) * b + (-1 / 3 : ℝ) * d + (-109 / 720 : ℝ)) * (Real.cos t ^ 1 * Real.sin t
          ^ 1) + ((-14 / 15 : ℝ) * d)]

/-- The averaged matrix `Λ₁`. -/
def cexL1 : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 / 2 : ℝ), (-1 / 2 : ℝ); (-1 / 2 : ℝ), (-1 / 2 : ℝ)]

/-- The averaged matrix `Λ₂`. -/
def cexL2 (b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![(7 / 12 : ℝ), ((-3 / 4 : ℝ) * b + (1 : ℝ) *
    d + (9 / 16 : ℝ)); ((3 / 4 : ℝ) * b + (-1 : ℝ) * d + (-9 / 16 : ℝ)), (-7 / 12 : ℝ)]

/-- The averaged matrix `Λ₃`. -/
def cexL3 (b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![((3 / 8 : ℝ) * b + (-1 / 2 : ℝ) * d + (-59 /
    96 : ℝ)), ((151 / 160 : ℝ) * b + (-17 / 24 : ℝ) * d + (727 / 5760 : ℝ)); ((71 / 160 : ℝ) * b
    + (-1 / 24 : ℝ) * d + (5111 / 5760 : ℝ)), ((-3 / 8 : ℝ) * b + (1 / 2 : ℝ) * d + (59 / 96 :
    ℝ))]

/-- The `O(ε)` part of the variational matrix in modal coordinates, `A₀' + 2Q(y₁, ·)`. -/
def cexA1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2 * cexY1 t 0, -1]

/-- The `O(ε²)` part `2Q(y₂, ·) + 3C(y₁, y₁, ·)` of the variational matrix (cubic `b z₁³ − d z₁
    z₂²`). -/
def cexA2 (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2 * cexY2 t 0 + 3 * b * cexY1 t 0 ^ 2 - d * cexY1 t 1 ^ 2, -2 * d * cexY1 t 0 * cexY1
      t 1]

/-- The `O(ε³)` part `2Q(y₃, ·) + 6C(y₁, y₂, ·)` of the variational matrix. -/
def cexA3 (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2 * cexY3 b d t 0 + 6 * b * cexY1 t 0 * cexY2 t 0 - 2 * d * cexY1 t 1 * cexY2 t 1,
    -2 * d * (cexY1 t 0 * cexY2 t 1 + cexY2 t 0 * cexY1 t 1)]

/-- The rotating-frame data `F = R(−t) A₁ R(t)`, `G = R(−t) A₂ R(t)`, `H = R(−t) A₃ R(t)`. -/
def cexF (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA1 t * rot t

/-- The rotating-frame `O(ε²)` data. -/
def cexG (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA2 b d t * rot t

/-- The rotating-frame `O(ε³)` data. -/
def cexH (b d t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA3 b d t * rot t

@[tmio T, powerlib_foundation] private theorem cexY1_d0 (t : ℝ) :
    HasDerivAt (fun t => cexY1 t 0) (((complexSymm 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) :
        Fin 2
        → ℝ) 0) t := by
  refine (((((Real.hasDerivAt_cos t).pow 2).const_mul (-2 : ℝ)).add (hasDerivAt_const t (1 :
      ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((0) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(0)) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY1_d1 (t : ℝ) :
    HasDerivAt (fun t => cexY1 t 1) (((complexSymm 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) :
        Fin 2
        → ℝ) 1) t := by
  refine (((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-4 :
      ℝ))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY2_d0 (t : ℝ) :
    HasDerivAt (fun t => cexY2 t 0) (((complexSymm 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1])
        :
        Fin 2 → ℝ) 0) t := by
  refine (((((((Real.hasDerivAt_cos t).pow 4).const_mul (4 / 15 : ℝ)).add (((Real.hasDerivAt_cos
      t).pow 2).const_mul (-4 / 15 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul (4 / 3 : ℝ))).add (hasDerivAt_const t (-7 / 15 :
      ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-4 / 3 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-4 / 3 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY2_d1 (t : ℝ) :
    HasDerivAt (fun t => cexY2 t 1) (((complexSymm 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1])
        :
        Fin 2 → ℝ) 1) t := by
  refine ((((((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (16
      / 15 : ℝ)).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-8 / 3 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-8 / 15 :
      ℝ))).add (hasDerivAt_const t (4 / 3 : ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-16 / 5 : ℝ) * Real.cos t ^ 2 + (8 / 15 : ℝ)) *
        Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-16 / 5 : ℝ) * Real.cos t ^ 2 + (8 / 15 : ℝ))) *
        Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY3_d0 (b d t : ℝ) :
    HasDerivAt (fun t => cexY3 b d t 0) (((complexSymm 0 1 *ᵥ cexY3 b d t + ![0, 2 * cexY1 t 0 *
        cexY2 t
        0 + b * cexY1 t 0 ^ 3 - d * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) : Fin 2 → ℝ) 0) t :=
        by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul ((-8 / 35 : ℝ) * b + (-32 / 35 : ℝ) * d
      + (-16 / 525 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul ((12 / 35 : ℝ) * b + (48
      / 35 : ℝ) * d + (8 / 175 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul (-32 / 75 : ℝ))).add (((Real.hasDerivAt_cos
      t).pow 2).const_mul ((-22 / 35 : ℝ) * b + (16 / 105 : ℝ) * d + (796 / 525 : ℝ)))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (16 / 75 :
      ℝ))).add (hasDerivAt_const t ((9 / 35 : ℝ) * b + (-32 / 105 : ℝ) * d + (-134 / 175 :
      ℝ))))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((32 / 25 : ℝ) * Real.cos t ^ 2 + (-16 / 75 : ℝ)) *
        Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((32 / 25 : ℝ) * Real.cos t ^ 2 + (-16 / 75 : ℝ))) *
        Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY3_d1 (b d t : ℝ) :
    HasDerivAt (fun t => cexY3 b d t 1) (((complexSymm 0 1 *ᵥ cexY3 b d t + ![0, 2 * cexY1 t 0 *
        cexY2 t
        0 + b * cexY1 t 0 ^ 3 - d * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) : Fin 2 → ℝ) 1) t :=
        by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      ((-48 / 35 : ℝ) * b + (-192 / 35 : ℝ) * d + (-32 / 175 : ℝ))).add (((Real.hasDerivAt_cos
      t).pow 4).const_mul (128 / 75 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((48 / 35 : ℝ) * b + (192 / 35 : ℝ) * d + (32 /
      175 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-128 / 75 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-44 / 35
      : ℝ) * b + (32 / 105 : ℝ) * d + (1592 / 525 : ℝ)))).add (hasDerivAt_const t (16 / 75 :
      ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Transform.complexSymm,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((48 / 7 : ℝ) * b + (-32 / 7 : ℝ) * d + (32 / 35 : ℝ)) * Real.cos t ^
        4 + ((-144 / 35 : ℝ) * b + (-16 / 35 : ℝ) * d + (-96 / 175 : ℝ)) * Real.cos t ^ 2 + ((44
        / 35 : ℝ) * b + (-32 / 105 : ℝ) * d + (-1592 / 525 : ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((48 / 7 : ℝ) * b + (-32 / 7 : ℝ) * d + (32 / 35 : ℝ)) * Real.cos t
        ^ 4 + ((-144 / 35 : ℝ) * b + (-16 / 35 : ℝ) * d + (-96 / 175 : ℝ)) * Real.cos t ^ 2 +
        ((44 / 35 : ℝ) * b + (-32 / 105 : ℝ) * d + (-1592 / 525 : ℝ)))) * Real.sin_sq_add_cos_sq
        t)

@[tmio T, powerlib_foundation] private theorem cexP1_d00 (t : ℝ) :
    HasDerivAt (fun t => cexP1 t 0 0)
      (((cexF t - cexL1) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) t := by
  refine ((((((Real.hasDerivAt_cos t).pow 4).const_mul (1 : ℝ)).add (((Real.hasDerivAt_cos t).pow
      2).const_mul (-1 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin
      t).pow 1)).const_mul (1 / 2 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexA1, cexY1, cexL1, rot_eq, Matrix.mul_apply, Fin.sum_univ_two,
      -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((1 / 2 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((1 / 2 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP1_d01 (t : ℝ) :
    HasDerivAt (fun t => cexP1 t 0 1)
      (((cexF t - cexL1) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) t := by
  refine ((((((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1
      : ℝ)).add (((Real.hasDerivAt_cos t).pow 2).const_mul (1 / 2 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (3 / 2 :
      ℝ))).add (hasDerivAt_const t (-1 / 2 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexA1, cexY1, cexL1, rot_eq, Matrix.mul_apply, Fin.sum_univ_two,
      -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-1 : ℝ) * Real.cos t ^ 2 + (1 / 2 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-1 : ℝ) * Real.cos t ^ 2 + (1 / 2 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP1_d10 (t : ℝ) :
    HasDerivAt (fun t => cexP1 t 1 0)
      (((cexF t - cexL1) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) t := by
  refine ((((((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1
      : ℝ)).add (((Real.hasDerivAt_cos t).pow 2).const_mul (1 / 2 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1 / 2 :
      ℝ))).add (hasDerivAt_const t (-1 / 2 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexA1, cexY1, cexL1, rot_eq, Matrix.mul_apply, Fin.sum_univ_two,
      -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((3 : ℝ) * Real.cos t ^ 2 + (1 / 2 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((3 : ℝ) * Real.cos t ^ 2 + (1 / 2 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP1_d11 (t : ℝ) :
    HasDerivAt (fun t => cexP1 t 1 1)
      (((cexF t - cexL1) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) t := by
  refine ((((((Real.hasDerivAt_cos t).pow 4).const_mul (-1 : ℝ)).add (((Real.hasDerivAt_cos
      t).pow 2).const_mul (1 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1 / 2 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexA1, cexY1, cexL1, rot_eq, Matrix.mul_apply, Fin.sum_univ_two,
      -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((1 / 2 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((1 / 2 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d00 (b d t : ℝ) :
    HasDerivAt (fun t => cexP2 b d t 0 0)
      (((cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2 b d) : Matrix (Fin 2) (Fin 2) ℝ)
          0 0) t := by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul ((-2 : ℝ) * b + (-16 / 3 : ℝ) * d +
      (-19 / 45 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul ((3 : ℝ) * b + (10 : ℝ) * d
      + (121 / 120 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul (-5 / 12 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul ((-3 / 2 : ℝ)
      * b + (-4 : ℝ) * d + (-8 / 15 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1 / 6 : ℝ))).add (hasDerivAt_const t ((1 / 2 :
      ℝ) * b + (-2 / 3 : ℝ) * d + (-19 / 360 : ℝ))))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((32 : ℝ) * d) *
        (Real.cos t ^ 3 * Real.sin t ^ 1) + (-11 / 12 : ℝ) * Real.cos t ^ 2 + ((-8 : ℝ) * d + (-1
        / 2 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-5 / 6 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((32 : ℝ) * d) *
        (Real.cos t ^ 3 * Real.sin t ^ 1) + (-11 / 12 : ℝ) * Real.cos t ^ 2 + ((-8 : ℝ) * d + (-1
        / 2 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-5 / 6 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d01 (b d t : ℝ) :
    HasDerivAt (fun t => cexP2 b d t 0 1)
      (((cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2 b d) : Matrix (Fin 2) (Fin 2) ℝ)
          0 1) t := by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ))).add (((Real.hasDerivAt_cos t).pow
      4).const_mul (-11 / 12 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-7 / 2 : ℝ) * b + (-22 / 3 : ℝ) * d + (-131 /
      360 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (19 / 12 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul ((9 / 4 :
      ℝ) * b + (1 : ℝ) * d + (-149 / 240 : ℝ)))).add (hasDerivAt_const t (-2 / 3 :
      ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ)) * Real.cos t ^ 4 + (1
        : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-16 : ℝ) * d) * (Real.cos t ^ 2 * Real.sin t
        ^ 2) + ((-3 / 2 : ℝ) * b + (-2 : ℝ) * d + (-53 / 120 : ℝ)) * Real.cos t ^ 2 + (19 / 6 :
        ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((3 / 4 : ℝ) * b + (-1 : ℝ) * d + (-13 / 16 :
        ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ)) * Real.cos t ^ 4 +
        (1 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-16 : ℝ) * d) * (Real.cos t ^ 2 *
        Real.sin t ^ 2) + ((-3 / 2 : ℝ) * b + (-2 : ℝ) * d + (-53 / 120 : ℝ)) * Real.cos t ^ 2 +
        (19 / 6 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((3 / 4 : ℝ) * b + (-1 : ℝ) * d + (-13
        / 16 : ℝ)))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d10 (b d t : ℝ) :
    HasDerivAt (fun t => cexP2 b d t 1 0)
      (((cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2 b d) : Matrix (Fin 2) (Fin 2) ℝ)
          1 0) t := by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 / 45 : ℝ))).add (((Real.hasDerivAt_cos t).pow
      4).const_mul (-5 / 12 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-1 / 2 : ℝ) * b + (-10 / 3 : ℝ) * d + (-173 /
      360 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-1 / 4 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul ((3 / 4 :
      ℝ) * b + (-1 : ℝ) * d + (-5 / 16 : ℝ)))).add (hasDerivAt_const t (2 / 3 : ℝ)))).congr_deriv
      ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ) * Real.cos t ^ 6 + ((-10 : ℝ) * b + (16 / 3 : ℝ) * d + (-19 /
        9 : ℝ)) * Real.cos t ^ 4 + ((3 / 2 : ℝ) * b + (2 : ℝ) * d + (113 / 120 : ℝ)) * Real.cos t
        ^ 2 + ((-3 / 4 : ℝ) * b + (1 : ℝ) * d + (5 / 16 : ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ) * Real.cos t ^ 6 + ((-10 : ℝ) * b + (16 / 3 : ℝ) * d + (-19
        / 9 : ℝ)) * Real.cos t ^ 4 + ((3 / 2 : ℝ) * b + (2 : ℝ) * d + (113 / 120 : ℝ)) * Real.cos
        t ^ 2 + ((-3 / 4 : ℝ) * b + (1 : ℝ) * d + (5 / 16 : ℝ)))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d11 (b d t : ℝ) :
    HasDerivAt (fun t => cexP2 b d t 1 1)
      (((cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2 b d) : Matrix (Fin 2) (Fin 2) ℝ)
          1 1) t := by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul ((2 : ℝ) * b + (16 / 3 : ℝ) * d + (19 /
      45 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul ((-3 : ℝ) * b + (-6 : ℝ) * d +
      (-31 / 120 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul (11 / 12 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul ((3 / 2 : ℝ) *
      b + (-7 / 15 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul (-1 / 3 : ℝ))).add (hasDerivAt_const t ((-1 / 2 : ℝ) * b + (2 / 3 : ℝ) * d +
      (109 / 360 : ℝ))))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((1 : ℝ) * Real.cos t ^ 4 + ((-16 : ℝ) * d) * (Real.cos t ^ 3 *
        Real.sin t ^ 1) + (5 / 12 : ℝ) * Real.cos t ^ 2 + (1 / 3 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((1 : ℝ) * Real.cos t ^ 4 + ((-16 : ℝ) * d) * (Real.cos t ^ 3 *
        Real.sin t ^ 1) + (5 / 12 : ℝ) * Real.cos t ^ 2 + (1 / 3 : ℝ))) * Real.sin_sq_add_cos_sq
        t)

@[tmio T, powerlib_foundation] private theorem cexP3_d00 (b d t : ℝ) :
    HasDerivAt (fun t => cexP3 b d t 0 0)
      (((cexH b d t + cexF t * cexP2 b d t + cexG b d t * cexP1 t - cexP1 t * cexL2 b d - cexP2 b
          d t * cexL1 - cexL3 b d) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) t := by
  refine (((((((((((Real.hasDerivAt_cos t).pow 8).const_mul ((51 / 35 : ℝ) * b + (142 / 21 : ℝ) *
      d + (1181 / 12600 : ℝ))).add (((Real.hasDerivAt_cos t).pow 6).const_mul ((-239 / 70 : ℝ) *
      b + (-1616 / 105 : ℝ) * d + (-5267 / 12600 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow
      5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul ((23 / 12 : ℝ) * b + (58 / 9 : ℝ) * d +
      (257 / 600 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 4).const_mul ((46 / 35 : ℝ) * b + (324
      / 35 : ℝ) * d + (509 / 6300 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-25 / 24 : ℝ) * b + (-149 / 18 : ℝ) * d +
      (-11429 / 7200 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 2).const_mul ((9 / 14 : ℝ) * b +
      (32 / 105 : ℝ) * d + (767 / 3150 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-5 / 4 : ℝ) * b + (7 / 3 : ℝ) * d + (1277 /
      720 : ℝ)))).add (hasDerivAt_const t ((-14 / 15 : ℝ) * d)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((-20 : ℝ) * b + (-64 / 3 : ℝ) * d + (-20 / 9 : ℝ)) * (Real.cos t ^ 7
        * Real.sin t ^ 1) + ((16 : ℝ) * d) * (Real.cos t ^ 5 * Real.sin t ^ 3) + ((12 : ℝ) * b +
        (-344 / 15 : ℝ) * d + (91 / 30 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((8 : ℝ) * d +
        (-8 / 3 : ℝ)) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((8 : ℝ) * d) * (Real.cos t ^ 3 *
        Real.sin t ^ 3) + ((35 / 12 : ℝ) * b + (82 / 9 : ℝ) * d + (1151 / 1800 : ℝ)) * Real.cos t
        ^ 4 + ((-1 : ℝ) * b + (28 : ℝ) * d + (193 / 180 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1)
        + ((-20 / 3 : ℝ) * d + (-4 / 3 : ℝ)) * (Real.cos t ^ 2 * Real.sin t ^ 2) + ((3 / 8 : ℝ) *
        b + (-25 / 6 : ℝ) * d + (-197 / 480 : ℝ)) * Real.cos t ^ 2 + ((2 / 3 : ℝ) * d + (-199 /
        120 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((1 / 4 : ℝ) * b + (-1 / 3 : ℝ) * d +
        (-19 / 720 : ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((-20 : ℝ) * b + (-64 / 3 : ℝ) * d + (-20 / 9 : ℝ)) * (Real.cos t ^
        7 * Real.sin t ^ 1) + ((16 : ℝ) * d) * (Real.cos t ^ 5 * Real.sin t ^ 3) + ((12 : ℝ) * b
        + (-344 / 15 : ℝ) * d + (91 / 30 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((8 : ℝ) * d
        + (-8 / 3 : ℝ)) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((8 : ℝ) * d) * (Real.cos t ^ 3 *
        Real.sin t ^ 3) + ((35 / 12 : ℝ) * b + (82 / 9 : ℝ) * d + (1151 / 1800 : ℝ)) * Real.cos t
        ^ 4 + ((-1 : ℝ) * b + (28 : ℝ) * d + (193 / 180 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1)
        + ((-20 / 3 : ℝ) * d + (-4 / 3 : ℝ)) * (Real.cos t ^ 2 * Real.sin t ^ 2) + ((3 / 8 : ℝ) *
        b + (-25 / 6 : ℝ) * d + (-197 / 480 : ℝ)) * Real.cos t ^ 2 + ((2 / 3 : ℝ) * d + (-199 /
        120 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((1 / 4 : ℝ) * b + (-1 / 3 : ℝ) * d +
        (-19 / 720 : ℝ)))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d01 (b d t : ℝ) :
    HasDerivAt (fun t => cexP3 b d t 0 1)
      (((cexH b d t + cexF t * cexP2 b d t + cexG b d t * cexP1 t - cexP1 t * cexL2 b d - cexP2 b
          d t * cexL1 - cexL3 b d) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) t := by
  refine ((((((((((((Real.hasDerivAt_cos t).pow 7).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ))).add
      (((Real.hasDerivAt_cos t).pow 6).const_mul ((35 / 12 : ℝ) * b + (82 / 9 : ℝ) * d + (1151 /
      1800 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((93 / 35 : ℝ) * b + (4027 / 315 : ℝ) * d + (-2077 / 75600 : ℝ)))).add
      (((Real.hasDerivAt_cos t).pow 4).const_mul ((-53 / 8 : ℝ) * b + (-35 / 2 : ℝ) * d + (-6929
      / 7200 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((251 / 560 : ℝ) * b + (-1427 / 252 : ℝ) * d + (244921 / 302400 : ℝ)))).add
      (((Real.hasDerivAt_cos t).pow 2).const_mul ((33 / 8 : ℝ) * b + (19 / 2 : ℝ) * d + (2071 /
      7200 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((-2903 / 1120 : ℝ) * b + (293 / 840 : ℝ) * d + (-164291 / 201600 : ℝ)))).add
      (hasDerivAt_const t ((-5 / 12 : ℝ) * b + (-10 / 9 : ℝ) * d + (127 / 3600 :
      ℝ))))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((-16 : ℝ) * d) * (Real.cos t ^ 6 * Real.sin t ^ 2) + ((-51 / 35 : ℝ)
        * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ)) * Real.cos t ^ 6 + ((-4 : ℝ) * b + (16 /
        3 : ℝ) * d + (-158 / 45 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((728 / 15 : ℝ) * d)
        * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((8 : ℝ) * d) * (Real.cos t ^ 3 * Real.sin t ^ 3) +
        ((11 / 5 : ℝ) * b + (391 / 45 : ℝ) * d + (971 / 10800 : ℝ)) * Real.cos t ^ 4 + ((-27 / 2
        : ℝ) * b + (-142 / 3 : ℝ) * d + (1589 / 1800 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) +
        ((-244 / 15 : ℝ) * d + (-4 / 3 : ℝ)) * (Real.cos t ^ 2 * Real.sin t ^ 2) + ((223 / 560 :
        ℝ) * b + (-409 / 420 : ℝ) * d + (142783 / 100800 : ℝ)) * Real.cos t ^ 2 + ((35 / 4 : ℝ) *
        b + (47 / 3 : ℝ) * d + (-473 / 1200 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) + ((-111 /
        160 : ℝ) * b + (3 / 8 : ℝ) * d + (-1493 / 1920 : ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((-16 : ℝ) * d) * (Real.cos t ^ 6 * Real.sin t ^ 2) + ((-51 / 35 :
        ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ)) * Real.cos t ^ 6 + ((-4 : ℝ) * b +
        (16 / 3 : ℝ) * d + (-158 / 45 : ℝ)) * (Real.cos t ^ 5 * Real.sin t ^ 1) + ((728 / 15 : ℝ)
        * d) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((8 : ℝ) * d) * (Real.cos t ^ 3 * Real.sin t ^
        3) + ((11 / 5 : ℝ) * b + (391 / 45 : ℝ) * d + (971 / 10800 : ℝ)) * Real.cos t ^ 4 + ((-27
        / 2 : ℝ) * b + (-142 / 3 : ℝ) * d + (1589 / 1800 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^
        1) + ((-244 / 15 : ℝ) * d + (-4 / 3 : ℝ)) * (Real.cos t ^ 2 * Real.sin t ^ 2) + ((223 /
        560 : ℝ) * b + (-409 / 420 : ℝ) * d + (142783 / 100800 : ℝ)) * Real.cos t ^ 2 + ((35 / 4
        : ℝ) * b + (47 / 3 : ℝ) * d + (-473 / 1200 : ℝ)) * (Real.cos t ^ 1 * Real.sin t ^ 1) +
        ((-111 / 160 : ℝ) * b + (3 / 8 : ℝ) * d + (-1493 / 1920 : ℝ)))) * Real.sin_sq_add_cos_sq
        t)

@[tmio T, powerlib_foundation] private theorem cexP3_d10 (b d t : ℝ) :
    HasDerivAt (fun t => cexP3 b d t 1 0)
      (((cexH b d t + cexF t * cexP2 b d t + cexG b d t * cexP1 t - cexP1 t * cexL2 b d - cexP2 b
          d t * cexL1 - cexL3 b d) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) t := by
  refine ((((((((((((Real.hasDerivAt_cos t).pow 7).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ) * d + (-1181 / 12600 : ℝ))).add
      (((Real.hasDerivAt_cos t).pow 6).const_mul ((23 / 12 : ℝ) * b + (58 / 9 : ℝ) * d + (257 /
      600 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((12 / 7 : ℝ) * b + (2363 / 315 : ℝ) * d + (4667 / 15120 : ℝ)))).add
      (((Real.hasDerivAt_cos t).pow 4).const_mul ((-5 / 8 : ℝ) * b + (-41 / 6 : ℝ) * d + (-10753
      / 7200 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((499 / 560 : ℝ) * b + (361 / 1260 : ℝ) * d + (96233 / 302400 : ℝ)))).add
      (((Real.hasDerivAt_cos t).pow 2).const_mul ((-7 / 8 : ℝ) * b + (3 / 2 : ℝ) * d + (1483 /
      1440 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow
      1)).const_mul ((111 / 160 : ℝ) * b + (-3 / 8 : ℝ) * d + (71 / 640 : ℝ)))).add
      (hasDerivAt_const t ((-5 / 12 : ℝ) * b + (-10 / 9 : ℝ) * d + (127 / 3600 :
      ℝ))))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((-20 : ℝ) * b + (-64 / 3 : ℝ) * d + (-20 / 9 : ℝ)) * Real.cos t ^ 8 +
        ((16 : ℝ) * d) * (Real.cos t ^ 6 * Real.sin t ^ 2) + ((111 / 5 : ℝ) * b + (122 / 5 : ℝ) *
        d + (6641 / 1800 : ℝ)) * Real.cos t ^ 6 + ((8 : ℝ) * d + (-8 / 3 : ℝ)) * (Real.cos t ^ 5
        * Real.sin t ^ 1) + ((8 : ℝ) * d) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((-67 / 7 : ℝ) *
        b + (-599 / 63 : ℝ) * d + (-7123 / 15120 : ℝ)) * Real.cos t ^ 4 + ((-20 / 3 : ℝ) * d +
        (-4 / 3 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-1497 / 560 : ℝ) * b + (-27 / 140 :
        ℝ) * d + (-263393 / 100800 : ℝ)) * Real.cos t ^ 2 + ((-111 / 160 : ℝ) * b + (3 / 8 : ℝ) *
        d + (-71 / 640 : ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((-20 : ℝ) * b + (-64 / 3 : ℝ) * d + (-20 / 9 : ℝ)) * Real.cos t ^ 8
        + ((16 : ℝ) * d) * (Real.cos t ^ 6 * Real.sin t ^ 2) + ((111 / 5 : ℝ) * b + (122 / 5 : ℝ)
        * d + (6641 / 1800 : ℝ)) * Real.cos t ^ 6 + ((8 : ℝ) * d + (-8 / 3 : ℝ)) * (Real.cos t ^
        5 * Real.sin t ^ 1) + ((8 : ℝ) * d) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((-67 / 7 : ℝ)
        * b + (-599 / 63 : ℝ) * d + (-7123 / 15120 : ℝ)) * Real.cos t ^ 4 + ((-20 / 3 : ℝ) * d +
        (-4 / 3 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-1497 / 560 : ℝ) * b + (-27 / 140 :
        ℝ) * d + (-263393 / 100800 : ℝ)) * Real.cos t ^ 2 + ((-111 / 160 : ℝ) * b + (3 / 8 : ℝ) *
        d + (-71 / 640 : ℝ)))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d11 (b d t : ℝ) :
    HasDerivAt (fun t => cexP3 b d t 1 1)
      (((cexH b d t + cexF t * cexP2 b d t + cexG b d t * cexP1 t - cexP1 t * cexL2 b d - cexP2 b
          d t * cexL1 - cexL3 b d) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) t := by
  refine (((((((((((Real.hasDerivAt_cos t).pow 8).const_mul ((-51 / 35 : ℝ) * b + (-142 / 21 : ℝ)
      * d + (-1181 / 12600 : ℝ))).add (((Real.hasDerivAt_cos t).pow 6).const_mul ((169 / 70 : ℝ)
      * b + (408 / 35 : ℝ) * d + (-181 / 4200 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 5).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((-35 / 12 : ℝ) * b + (-82 / 9 : ℝ) * d + (-1151
      / 1800 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 4).const_mul ((24 / 35 : ℝ) * b + (-454 /
      105 : ℝ) * d + (1073 / 1400 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 3).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((73 / 24 : ℝ) * b + (113 / 18 : ℝ) * d + (141 /
      800 : ℝ)))).add (((Real.hasDerivAt_cos t).pow 2).const_mul ((-23 / 14 : ℝ) * b + (38 / 105
      : ℝ) * d + (-7933 / 12600 : ℝ)))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul ((1 / 4 : ℝ) * b + (-1 / 3 : ℝ) * d + (-109 /
      720 : ℝ)))).add (hasDerivAt_const t ((-14 / 15 : ℝ) * d)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((((-16 : ℝ) * d) * (Real.cos t ^ 7 * Real.sin t ^ 1) + ((-4 : ℝ) * b +
        (16 / 3 : ℝ) * d + (-158 / 45 : ℝ)) * Real.cos t ^ 6 + ((728 / 15 : ℝ) * d) * (Real.cos t
        ^ 5 * Real.sin t ^ 1) + ((8 : ℝ) * d) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((13 / 12 :
        ℝ) * b + (-16 / 9 : ℝ) * d + (102 / 25 : ℝ)) * Real.cos t ^ 4 + ((-244 / 15 : ℝ) * d +
        (-4 / 3 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-3 / 8 : ℝ) * b + (-19 / 6 : ℝ) * d
        + (-443 / 480 : ℝ)) * Real.cos t ^ 2 + ((-1 / 4 : ℝ) * b + (1 / 3 : ℝ) * d + (109 / 720 :
        ℝ))) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(((-16 : ℝ) * d) * (Real.cos t ^ 7 * Real.sin t ^ 1) + ((-4 : ℝ) * b
        + (16 / 3 : ℝ) * d + (-158 / 45 : ℝ)) * Real.cos t ^ 6 + ((728 / 15 : ℝ) * d) * (Real.cos
        t ^ 5 * Real.sin t ^ 1) + ((8 : ℝ) * d) * (Real.cos t ^ 4 * Real.sin t ^ 2) + ((13 / 12 :
        ℝ) * b + (-16 / 9 : ℝ) * d + (102 / 25 : ℝ)) * Real.cos t ^ 4 + ((-244 / 15 : ℝ) * d +
        (-4 / 3 : ℝ)) * (Real.cos t ^ 3 * Real.sin t ^ 1) + ((-3 / 8 : ℝ) * b + (-19 / 6 : ℝ) * d
        + (-443 / 480 : ℝ)) * Real.cos t ^ 2 + ((-1 / 4 : ℝ) * b + (1 / 3 : ℝ) * d + (109 / 720 :
        ℝ)))) * Real.sin_sq_add_cos_sq t)

/-- **The forced responses.** `y₁`, `y₂`, `y₃` are periodic solutions of `ẏ₁ = A y₁ + b`,
`ẏ₂ = A y₂ + h₂`, `ẏ₃ = A y₃ + h₃` with `A = complexSymm 0 1`, `b = (0, −3 cos 2t)`,
`h₂ = Q(y₁, y₁) + A₀' y₁` and `h₃ = 2Q(y₁, y₂) + C(y₁, y₁, y₁) + A₀' y₂` for the quadratic
`Q(z, z) = (0, z₁²)`, the cubic `C(z, z, z) = (0, b z₁³ − d z₁ z₂²)` and `A₀' z = (0, −z₂)`. -/
@[tmio T, powerlib_foundation] theorem cex_responses (b d : ℝ) :
    (∀ t, HasDerivAt cexY1 (complexSymm 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) t) ∧
    (∀ t, HasDerivAt cexY2 (complexSymm 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1]) t) ∧
    (∀ t, HasDerivAt (cexY3 b d) (complexSymm 0 1 *ᵥ cexY3 b d t + ![0, 2 * cexY1 t 0 * cexY2 t 0 +
      b * cexY1 t 0 ^ 3 - d * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) t) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩ <;> refine hasDerivAt_pi.2 fun i => ?_ <;>
    fin_cases i
  exacts [cexY1_d0 _, cexY1_d1 _, cexY2_d0 _, cexY2_d1 _, cexY3_d0 b d _, cexY3_d1 b d _]

/-- **The near-identity coefficients.** `U₁ = cexP1`, `U₂ = cexP2`, `U₃ = cexP3` are primitives of
the averaging recursion of the rotating-frame data with the averaged matrices
`Λ₁ = cexL1`, `Λ₂ = cexL2`, `Λ₃ = cexL3`. -/
@[tmio T, powerlib_foundation] theorem cex_primitives (b d : ℝ) :
    (∀ t, HasDerivAt cexP1 (cexF t - cexL1) t) ∧
    (∀ t, HasDerivAt (cexP2 b d) (cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2 b d) t)
        ∧
    (∀ t, HasDerivAt (cexP3 b d) (cexH b d t + cexF t * cexP2 b d t + cexG b d t * cexP1 t -
      cexP1 t * cexL2 b d - cexP2 b d t * cexL1 - cexL3 b d) t) := by
  refine ⟨fun t => hasDerivAt_of_entries (cexP1_d00 t) (cexP1_d01 t) (cexP1_d10 t) (cexP1_d11 t),
    fun t => hasDerivAt_of_entries (cexP2_d00 b d t) (cexP2_d01 b d t) (cexP2_d10 b d t)
      (cexP2_d11 b d t),
    fun t => hasDerivAt_of_entries (cexP3_d00 b d t) (cexP3_d01 b d t) (cexP3_d10 b d t)
      (cexP3_d11 b d t)⟩
/-! ## The averaged matrices -/

@[tmio T, powerlib_foundation] private theorem cex_endpoints (b d : ℝ) :
    cexP1 0 = 0 ∧ cexP1 Real.pi = 0 ∧ cexP2 b d 0 = 0 ∧ cexP2 b d Real.pi = 0 ∧ cexP3 b d 0 = 0 ∧
      cexP3 b d Real.pi = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> norm_num [cexP1, cexP2, cexP3] <;> ring)

@[tmio T, powerlib_foundation] private theorem cex_continuous (b d : ℝ) :
    Continuous cexF ∧ Continuous (cexG b d) ∧ Continuous (cexH b d) ∧ Continuous cexP1 ∧
      Continuous (cexP2 b d) ∧ Continuous (cexA2 b d) ∧ Continuous (cexA3 b d) := by
  have hr : Continuous (fun t : ℝ => rot t) := by
    simp only [rot_eq]
    exact continuous_mat2 Real.continuous_cos Real.continuous_sin.neg Real.continuous_sin
      Real.continuous_cos
  have hr' : Continuous (fun t : ℝ => rot (-t)) := hr.comp continuous_neg
  have a0 : Continuous fun t => cexY1 t 0 := by
    simp only [cexY1, Matrix.cons_val_zero]; fun_prop
  have a1 : Continuous fun t => cexY1 t 1 := by
    simp only [cexY1, Matrix.cons_val_one, Matrix.head_cons]; fun_prop
  have b0 : Continuous fun t => cexY2 t 0 := by
    simp only [cexY2, Matrix.cons_val_zero]; fun_prop
  have b1 : Continuous fun t => cexY2 t 1 := by
    simp only [cexY2, Matrix.cons_val_one, Matrix.head_cons]; fun_prop
  have c0 : Continuous fun t => cexY3 b d t 0 := by
    simp only [cexY3, Matrix.cons_val_zero]; fun_prop
  have hA1 : Continuous cexA1 :=
    continuous_mat2 continuous_const continuous_const (by fun_prop) continuous_const
  have hA2 : Continuous (cexA2 b d) := continuous_mat2 continuous_const continuous_const
    (by fun_prop) (by fun_prop)
  have hA3 : Continuous (cexA3 b d) := continuous_mat2 continuous_const continuous_const
    (by fun_prop) (by fun_prop)
  obtain ⟨p1, p2, -⟩ := cex_primitives b d
  exact ⟨(hr'.matrix_mul hA1).matrix_mul hr, (hr'.matrix_mul hA2).matrix_mul hr,
    (hr'.matrix_mul hA3).matrix_mul hr,
    continuous_iff_continuousAt.2 fun t => (p1 t).continuousAt,
    continuous_iff_continuousAt.2 fun t => (p2 t).continuousAt, hA2, hA3⟩

/-- **The averaged matrices of the counterexample.** Over one period `T = π`:
`Λ₁ = avgOne F π = cexL1`, `Λ₂ = avgTwo F G π = cexL2`, `Λ₃ = avgThree F G H π = cexL3`
(`TwoStateThird.avg_of_prim` with the explicit primitives of `cex_primitives`). -/
@[tmio T, powerlib_foundation] theorem cex_averages (b d : ℝ) :
    avgOne cexF Real.pi = cexL1 ∧ avgTwo cexF (cexG b d) Real.pi = cexL2 b d ∧
      avgThree cexF (cexG b d) (cexH b d) Real.pi = cexL3 b d := by
  obtain ⟨h1, h2, h3⟩ := cex_primitives b d
  obtain ⟨e10, e1π, e20, e2π, e30, e3π⟩ := cex_endpoints b d
  obtain ⟨cF, cG, cH, cP1, cP2, -, -⟩ := cex_continuous b d
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨a1, p1⟩ := avg_of_prim cF hπ h1 e10 e1π
  have hA1 : avgOne cexF Real.pi = cexL1 := a1
  have hU1 : ∀ t, primOne cexF Real.pi t = cexP1 t := fun t => by rw [primOne, hA1]; exact p1 t
  have hI2 : intTwo cexF (cexG b d) Real.pi =
      fun t => cexG b d t + cexF t * cexP1 t - cexP1 t * cexL1 :=
    funext fun t => by rw [intTwo, hU1, hA1]
  obtain ⟨a2, p2⟩ := avg_of_prim (g := intTwo cexF (cexG b d) Real.pi)
    (by rw [hI2]; exact (cG.add (cF.matrix_mul cP1)).sub (cP1.matrix_mul continuous_const)) hπ
    (fun t => by rw [hI2]; exact h2 t) e20 e2π
  have hA2 : avgTwo cexF (cexG b d) Real.pi = cexL2 b d := a2
  have hU2 : ∀ t, primTwo cexF (cexG b d) Real.pi t = cexP2 b d t := fun t => by
    rw [primTwo, hA2]; exact p2 t
  have hI3 : intThree cexF (cexG b d) (cexH b d) Real.pi = fun t => cexH b d t + cexF t * cexP2 b
      d t +
      cexG b d t * cexP1 t - cexP1 t * cexL2 b d - cexP2 b d t * cexL1 :=
    funext fun t => by rw [intThree, hU1, hU2, hA1, hA2]
  obtain ⟨a3, -⟩ := avg_of_prim (g := intThree cexF (cexG b d) (cexH b d) Real.pi)
    (by rw [hI3]; exact ((((cH.add (cF.matrix_mul cP2)).add (cG.matrix_mul cP1)).sub
      (cP1.matrix_mul continuous_const)).sub (cP2.matrix_mul continuous_const))) hπ
    (fun t => by rw [hI3]; exact h3 t) e30 e3π
  exact ⟨hA1, hA2, a3⟩

/-! ## The forced system and its decisive quantities -/

/-- The state perturbation `A₀' z = (0, −z₂)` (damping `σ = 1/2`) on `ℝ^{Fin 2 ⊕ ∅} ≅ ℝ²`. -/
def cexA0' : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ := fromBlocks !![0, 0; 0, -1] 0 0 0

/-- The pump `A₁ᶜ` of the modulation `2Q(y₁(t), ·) = Re{A₁ᶜ e^{2jt}}`. -/
def cexA1c : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℂ := fromBlocks !![0, 0; -2, 0] 0 0 0

/-- The `O(ε²)` part of the variational matrix on `ℝ^{Fin 2 ⊕ ∅}`. -/
def cexR2 (b d t : ℝ) : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ := fromBlocks (cexA2 b d t) 0 0 0

/-- The `O(ε³)` part of the variational matrix on `ℝ^{Fin 2 ⊕ ∅}`. -/
def cexR3 (b d t : ℝ) : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ := fromBlocks (cexA3 b d t) 0 0 0

@[tmio T, powerlib_foundation] private theorem cex_lambda :
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ)) = -1 / 2 ∧
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA1c *ᵥ
      star (physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))) = -Complex.I := by
  constructor
  · simp [physLeft, physRight, cexA0', dotProduct, Matrix.mulVec, Matrix.vecMul,
      Fintype.sum_sum_type, left, right, Fin.sum_univ_two]
    try ring_nf
    try (rw [Complex.I_sq]; ring)
  · simp [physLeft, physRight, cexA1c, dotProduct, Matrix.mulVec, Matrix.vecMul,
      Fintype.sum_sum_type, left, right, Fin.sum_univ_two]
    try ring

@[tmio T, powerlib_foundation] private theorem cex_blk (b d : ℝ) :
    (∀ t ∈ Icc 0 Real.pi, blk (BlockAveraging.Fzc 0 0 2 Real.pi (0 : Matrix Empty Empty ℝ)
      ((1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) * cexA1c *
        (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ))
      (1 * cexA0' * 1)) t = cexF t) ∧
    (∀ t ∈ Icc 0 Real.pi, blk (RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
      (fun t => 1 * cexR2 b d t * 1)) t = cexG b d t) ∧
    (∀ t ∈ Icc 0 Real.pi, blk (RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
      (fun t => 1 * cexR3 b d t * 1)) t = cexH b d t) := by
  have h2 : ∀ t : ℝ, 2 * t / 2 = t := fun t => by ring
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [blk, BlockAveraging.Fzc, BlockAveraging.clampT_of_mem ht, BlockAveraging.Fz_toBlocks₁₁,
      TwoToOne.stdForm, h2]
    have hm : (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [hm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, cexF]
    have hs : slowFlowMatrix 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
    rw [hs, zero_add, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TwoToOne.modReal, NormalForm.pumpRe, cexA1, cexA1c, cexA0', cexY1, Real.cos_two_mul] <;>
          ring
  · rw [blk, RemainderSecond.frameConj, BlockAveraging.clampT_of_mem ht,
      RemainderSecond.psi_conj_toBlocks₁₁, h2, cexG]
    simp [cexR2]
  · rw [blk, RemainderSecond.frameConj, BlockAveraging.clampT_of_mem ht,
      RemainderSecond.psi_conj_toBlocks₁₁, h2, cexH]
    simp [cexR3]

/-- **The family `ẍ + x + x² + β x³ − δ x ẋ² = 3ε cos 2t − ε ẋ` on the branch of zero
detuning.** In the modal coordinates `z = (x, −ẋ)` the cubic is `C(z, z, z) = (0, b z₁³ − d z₁
    z₂²)`
with `b = β`, `d = δ` (`ω = 2`, `T = π`, `σ = 1/2`, `V̂ = 3`: `|λ₁| = |g/2|`); with the forced
responses of `cex_responses` and the variational data `A₁ = A₀' + 2Q(y₁, ·)`, `A₂ = cexR2 b d`,
`A₃ = cexR3 b d`, for all `b`, `d`: `λ₁ = −1/2`, `g = −j`, `Δ = orbitMixed … = 0` and
`Δ₃ = physThird … = π² (5563 − 1728b + 8640d + 6480b² − 17280bd + 11520d²)/11520`, an indefinite
quadratic form in `(1, b, d)` (the closed form `π²σ⁴(5563a⁴ − 1728a²b + …)/(720a⁴)` at `a = 1`,
`σ = 1/2`). -/
@[tmio T, powerlib_foundation] theorem two_state_family (b d : ℝ) :
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ)) = -1 / 2 ∧
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA1c *ᵥ
      star (physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))) = -Complex.I ∧
    ForcedOrbitSecond.orbitMixed (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 b d) = 0 ∧
    RemainderThird.physThird (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 b d) (cexR3 b d) =
      Real.pi ^ 2 * (5563 - 1728 * b + 8640 * d + 6480 * b ^ 2 - 17280 * b * d + 11520 * d ^ 2) /
        11520 := by
  obtain ⟨hlam, hg⟩ := cex_lambda
  obtain ⟨hFe, hGe, hHe⟩ := cex_blk b d
  obtain ⟨-, -, -, -, -, cA2, cA3⟩ := cex_continuous b d
  obtain ⟨m1, m2, m3⟩ := cex_averages b d
  have hT : 2 * Real.pi / 2 = Real.pi := by ring
  have hR2 : Continuous (fun t => (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) * cexR2 b d t *
      1) := by
    simp only [Matrix.one_mul, Matrix.mul_one, cexR2]
    exact cA2.matrix_fromBlocks continuous_const continuous_const continuous_const
  have hR3 : Continuous (fun t => (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) * cexR3 b d t *
      1) := by
    simp only [Matrix.one_mul, Matrix.mul_one, cexR3]
    exact cA3.matrix_fromBlocks continuous_const continuous_const continuous_const
  set F := BlockAveraging.Fzc 0 0 2 Real.pi (0 : Matrix Empty Empty ℝ)
    ((1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) * cexA1c *
      (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ)) (1 * cexA0' * 1)
    with hFd
  set G := RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
    (fun t => 1 * cexR2 b d t * 1) with hGd
  set H := RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
    (fun t => 1 * cexR3 b d t * 1) with hHd
  have hF : Continuous F := BlockAveraging.continuous_Fzc 0 0 2 Real.pi _ _ _
  have hG : Continuous G := RemainderSecond.continuous_frameConj 2 Real.pi _ hR2
  have hH : Continuous H := RemainderSecond.continuous_frameConj 2 Real.pi _ hR3
  obtain ⟨l1, l2, l3⟩ := avg_congr Real.pi_pos.le hFe hGe hHe
  rw [m1] at l1
  rw [m2] at l2
  rw [m3] at l3
  set E := BlockAveraging.expS (0 : Matrix Empty Empty ℝ) Real.pi
  have hdet : (avgOne (blk F) Real.pi).det = 0 := by
    rw [l1]; norm_num [cexL1, Matrix.det_fin_two]
  have hmix : mixedDet (avgOne (blk F) Real.pi) (avgTwo (blk F) (blk G) Real.pi) = 0 := by
    rw [l1, l2]
    simp [cexL1, cexL2, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have h12 : ∀ t, (F t).toBlocks₁₂ = 0 := fun t => by ext i j; exact j.elim
  have h21 : ∀ t, (F t).toBlocks₂₁ = 0 := fun t => by ext i j; exact i.elim
  obtain ⟨b1, b2⟩ := two_state_boundary_avg hF hG hH h12 h21 Real.pi_ne_zero E hdet
  obtain ⟨a1, -, -⟩ := frameThirdR_avg hF hG hH h12 h21 Real.pi_ne_zero E
  refine ⟨hlam, hg, ?_, ?_⟩
  · have hM : slowFlowMatrix (-(physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ
          (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
            physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))).re)
        (-(physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ
          (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
            physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))).im)
        (physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA1c *ᵥ
          star (physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))) / 2) =
        (Real.pi⁻¹ • ∫ t in (0 : ℝ)..Real.pi, F t).toBlocks₁₁ := by
      rw [a1, l1, hlam, hg]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [slowFlowMatrix, cexL1]
    have hG11 := RemainderSecond.integral_frameConj_toBlocks₁₁ 2 Real.pi_pos.le
      (0 : Matrix Empty Empty ℝ) hR2
    rw [ForcedOrbitSecond.orbitMixed, hT, hM, ← hG11, b1, l1, l2]
    simp [cexL1, cexL2, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  · rw [RemainderThird.physThird, hT, b2 hmix, l1, l2, l3]
    simp only [cexL1, cexL2, cexL3, Matrix.det_fin_two, mixedDet, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
    ring


/-- **A two-state forced orbit with `Δ = 0` and `Δ₃ < 0`.** For
`ẍ + x + x² − 2x³ + (3/2) x ẋ² = 3ε cos 2t − ε ẋ` (`b = −2`, `d = −3/2` in `two_state_family`):
`λ₁ = −1/2`, `g = −j` (the first-order boundary), `Δ = 0` and `Δ₃ = −(3941/11520) π² < 0`:
`Δ₃ > 0` does not hold for every two-state forced system on `Δ = 0`. -/
@[tmio T, powerlib_foundation] theorem two_state_counterexample :
    ForcedOrbitSecond.orbitMixed (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 (-2) (-3 / 2)) = 0 ∧
    RemainderThird.physThird (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 (-2) (-3 / 2)) (cexR3 (-2) (-3 / 2)) =
      -(3941 / 11520) * Real.pi ^ 2 := by
  obtain ⟨-, -, h1, h2⟩ := two_state_family (-2) (-3 / 2)
  exact ⟨h1, by rw [h2]; ring⟩

/-- **The degenerate point `Δ = Δ₃ = 0`.** For `b = −5563/4752`, `d = −5563/6336` (on the line
`d = 3b/4`, where `Δ₃ ∝ 5563 + 4752b`): `Δ = 0` and `Δ₃ = 0`; the third-order theorems do not
decide. -/
@[tmio T, powerlib_foundation] theorem two_state_degenerate :
    ForcedOrbitSecond.orbitMixed (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 (-5563 / 4752) (-5563 / 6336)) = 0 ∧
    RemainderThird.physThird (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 (-5563 / 4752) (-5563 / 6336))
      (cexR3 (-5563 / 4752) (-5563 / 6336)) = 0 := by
  obtain ⟨-, -, h1, h2⟩ := two_state_family (-5563 / 4752) (-5563 / 6336)
  exact ⟨h1, by rw [h2]; ring⟩

/-- **The Duffing control.** Without the `x ẋ²` term (`d = 0`, any cubic stiffness `b`):
`Δ = 0` and `Δ₃ = π²(6480b² − 1728b + 5563)/11520 > 0` (negative discriminant) — the forced
Duffing oscillator on this branch has a stable forced orbit at third order. -/
@[tmio T, powerlib_foundation] theorem two_state_duffing (b : ℝ) :
    ForcedOrbitSecond.orbitMixed (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 b 0) = 0 ∧
    0 < RemainderThird.physThird (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c (cexR2 b 0) (cexR3 b 0) := by
  obtain ⟨-, -, h1, h2⟩ := two_state_family b 0
  refine ⟨h1, ?_⟩
  rw [h2]
  have hp : 0 < 5563 - 1728 * b + 6480 * b ^ 2 := by nlinarith [sq_nonneg (b - 2 / 15)]
  have hπ : 0 < Real.pi ^ 2 := by positivity
  have e : 5563 - 1728 * b + 8640 * 0 + 6480 * b ^ 2 - 17280 * b * 0 + 11520 * (0 : ℝ) ^ 2 =
      5563 - 1728 * b + 6480 * b ^ 2 := by ring
  rw [e]
  positivity


end powerlib.ParametricResonance.TwoStateCounterexample
