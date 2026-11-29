import theorem.ParametricResonance.TwoStateThirdOrder
import theorem.ParametricResonance.ForcedOrbitSecond

/-! # A two-state forced orbit with `Δ = 0` and `Δ₃ < 0`

On the degenerate first-order boundary `Δ = 0` the forced orbit is decided by the sign of `Δ₃`
(`ForcedOrbitThird.orbit_boundary_third`). For the forced Duffing oscillator both branches of
`Δ = 0` give `Δ₃ > 0` (a stable orbit), and the question was whether `Δ₃ > 0` holds for every
two-state forced system. It does not: this file computes `Δ` and `Δ₃` exactly for the forced
oscillator `ẍ + x + x² − 2x³ + (3/2) x ẋ² = 3ε cos 2t − ε ẋ` (quadratic and cubic stiffness and
a cubic `x ẋ²` term, damping `σ = 1/2`, zero detuning) and finds `Δ = 0`, `Δ₃ = −3941π²/11520`.

* The system in modal coordinates `z = (x, −ẋ)`: `ż = base(0, 1) z + ε(0, −3 cos 2t) + ε A₀' z +
  Q(z, z) + C(z, z, z)` (`ω = 2`, `T = π`); the forced responses `y₁ = (−cos 2t, −2 sin 2t)`,
  `y₂`, `y₃` (`cexY1`, `cexY2`, `cexY3`, verified to solve `ẏₖ = A yₖ + hₖ`, `cex_responses`); the
  variational data `A₁ = A₀' + 2Q(y₁, ·)`, `A₂ = 2Q(y₂, ·) + 3C(y₁, y₁, ·)`,
  `A₃ = 2Q(y₃, ·) + 6C(y₁, y₂, ·)` (`cexA1`, `cexA2`, `cexA3`) and their rotating-frame forms
  `R(−t) Aₖ R(t)` (`cexF`, `cexG`, `cexH`).
* The averaged matrices (`cex_primitives`, `cex_averages`): explicit near-identity coefficients
  `U₁`, `U₂`, `U₃` (trigonometric polynomials of degree `≤ 8`, `cexP1`, `cexP2`, `cexP3`) verify
  the averaging recursion of `TwoStateThird.avg_of_prim` with
  `Λ₁ = [[−1/2, −1/2], [−1/2, −1/2]]`, `Λ₂ = [[7/12, 9/16], [−9/16, −7/12]]`,
  `Λ₃ = [[−59/96, −805/1152], [359/5760, 59/96]]`.
* The verdict (`two_state_counterexample`): `λ₁ = −1/2`, `g = −j` (the boundary `|λ₁| = |g/2|`),
  `Δ = orbitMixed … = π mixedDet(Λ₁, Λ₂) = 0` and
  `Δ₃ = physThird … = π²(det Λ₂ + mixedDet(Λ₁, Λ₃)) = −(3941/11520) π²`
  (`TwoStateThird.two_state_boundary_avg`).

Scope.
* One explicit normalized forced oscillator (two states, no stable block), as a counterexample to
  the general claim `Δ₃ > 0` on `Δ = 0` for two states; generic mathematics, no engineering model.
* The decisive quantities are exact (rational multiples of `π²`); the analytic hypotheses of
  `ForcedOrbitThird.orbit_boundary_third` for this polynomial field (local Lipschitz bounds of the
  nonlinearity and of its Jacobian) are not discharged here, so the Floquet instability of the
  forced orbit is the conclusion of that theorem for this system, not a separate statement.
* Numerically (a research note, not a theorem): the critical multiplier of the actual forced
  orbit is `μ_c ≈ −1 − 1.0747 ε³` (`(3941/11520) π = 1.07474`); the same family on the line
  `δ = 3β/4` (cubic coefficients `β`, `δ`) has `Δ₃ ∝ 5563 + 4752 β`, so `β = −5563/4752` gives
  `Δ₃ = 0`; random quadratic-cubic two-state fields give both signs.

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
* `two_state_counterexample` — `Δ = 0` and `Δ₃ = −(3941/11520) π² < 0`.

Corrections.
* `Δ₃ > 0` is not a property of every two-state forced system on `Δ = 0`: it holds for the forced
  Duffing oscillator, but a cubic term `x ẋ²` can make it negative (and zero).

Family and connection conclusions.
None: static evidence on a periodically forced ODE (a normalized forced oscillator; Floquet data).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateCounterexample

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open TwoStateThird
open _root_.powerlib.ParametricResonance.NormalForm (rot quarter)
open TwoToOne (base left right)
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
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, quarter]

/-! ## The forced responses and the rotating-frame data -/

/-- The first-order forced response `y₁ = (−cos 2t, −2 sin 2t)` (in `cos t`, `sin t`). -/
def cexY1 (t : ℝ) : Fin 2 → ℝ :=
  ![(-2 : ℝ) * Real.cos t ^ 2 + (1 : ℝ),
    (-4 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1)]

/-- The second-order forced response `y₂`. -/
def cexY2 (t : ℝ) : Fin 2 → ℝ :=
  ![(4 / 15 : ℝ) * Real.cos t ^ 4 + (-4 / 15 : ℝ) * Real.cos t ^ 2 + (4 / 3 : ℝ) * (Real.cos t ^
      1 * Real.sin t ^ 1) + (-7 / 15 : ℝ),
    (16 / 15 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-8 / 3 : ℝ) * Real.cos t ^ 2 + (-8 / 15
        : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (4 / 3 : ℝ)]

/-- The third-order forced response `y₃`. -/
def cexY3 (t : ℝ) : Fin 2 → ℝ :=
  ![(944 / 525 : ℝ) * Real.cos t ^ 6 + (-472 / 175 : ℝ) * Real.cos t ^ 4 + (-32 / 75 : ℝ) *
      (Real.cos t ^ 3 * Real.sin t ^ 1) + (1336 / 525 : ℝ) * Real.cos t ^ 2 + (16 / 75 : ℝ) *
      (Real.cos t ^ 1 * Real.sin t ^ 1) + (-144 / 175 : ℝ),
    (1888 / 175 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (128 / 75 : ℝ) * Real.cos t ^ 4 +
        (-1888 / 175 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-128 / 75 : ℝ) * Real.cos t ^ 2
        + (2672 / 525 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (16 / 75 : ℝ)]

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

/-- The near-identity coefficient `U₂` (an explicit primitive). -/
def cexP2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(521 / 45 : ℝ) * Real.cos t ^ 6 + (-2399 / 120 : ℝ) * Real.cos t ^ 4 + (-5 / 12 : ℝ) *
      (Real.cos t ^ 3 * Real.sin t ^ 1) + (127 / 15 : ℝ) * Real.cos t ^ 2 + (-1 / 6 : ℝ) *
      (Real.cos t ^ 1 * Real.sin t ^ 1) + (-19 / 360 : ℝ),
      (-521 / 45 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-11 / 12 : ℝ) * Real.cos t ^ 4 +
          (6349 / 360 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (19 / 12 : ℝ) * Real.cos t ^ 2 +
          (-1589 / 240 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-2 / 3 : ℝ);
      (-521 / 45 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-5 / 12 : ℝ) * Real.cos t ^ 4 +
          (1987 / 360 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-1 / 4 : ℝ) * Real.cos t ^ 2 +
          (-5 / 16 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (2 / 3 : ℝ),
      (-521 / 45 : ℝ) * Real.cos t ^ 6 + (1769 / 120 : ℝ) * Real.cos t ^ 4 + (11 / 12 : ℝ) *
          (Real.cos t ^ 3 * Real.sin t ^ 1) + (-52 / 15 : ℝ) * Real.cos t ^ 2 + (-1 / 3 : ℝ) *
          (Real.cos t ^ 1 * Real.sin t ^ 1) + (109 / 360 : ℝ)]

/-- The near-identity coefficient `U₃` (an explicit primitive). -/
def cexP3 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-163339 / 12600 : ℝ) * Real.cos t ^ 8 + (371653 / 12600 : ℝ) * Real.cos t ^ 6 + (-7843 /
      600 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-103531 / 6300 : ℝ) * Real.cos t ^ 4 +
      (92971 / 7200 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (-4723 / 3150 : ℝ) * Real.cos t ^
      2 + (557 / 720 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (7 / 5 : ℝ),
      (163339 / 12600 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-33949 / 1800 : ℝ) * Real.cos t
          ^ 6 + (-1853557 / 75600 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (277471 / 7200 : ℝ)
          * Real.cos t ^ 4 + (2542441 / 302400 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) +
          (-159929 / 7200 : ℝ) * Real.cos t ^ 2 + (775309 / 201600 : ℝ) * (Real.cos t ^ 1 *
          Real.sin t ^ 1) + (9127 / 3600 : ℝ);
      (163339 / 12600 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-7843 / 600 : ℝ) * Real.cos t ^
          6 + (-217309 / 15120 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (72047 / 7200 : ℝ) *
          Real.cos t ^ 4 + (-572647 / 302400 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (763 /
          1440 : ℝ) * Real.cos t ^ 2 + (-457 / 640 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) +
          (9127 / 3600 : ℝ),
      (163339 / 12600 : ℝ) * Real.cos t ^ 8 + (-93901 / 4200 : ℝ) * Real.cos t ^ 6 + (33949 /
          1800 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (8233 / 1400 : ℝ) * Real.cos t ^ 4 +
          (-12259 / 800 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (26627 / 12600 : ℝ) * Real.cos
          t ^ 2 + (-109 / 720 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (7 / 5 : ℝ)]

/-- The averaged matrix `Λ₁`. -/
def cexL1 : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 / 2 : ℝ), (-1 / 2 : ℝ); (-1 / 2 : ℝ), (-1 / 2 : ℝ)]

/-- The averaged matrix `Λ₂`. -/
def cexL2 : Matrix (Fin 2) (Fin 2) ℝ := !![(7 / 12 : ℝ), (9 / 16 : ℝ); (-9 / 16 : ℝ), (-7 / 12 :
    ℝ)]

/-- The averaged matrix `Λ₃`. -/
def cexL3 : Matrix (Fin 2) (Fin 2) ℝ := !![(-59 / 96 : ℝ), (-805 / 1152 : ℝ); (359 / 5760 : ℝ),
    (59 / 96 : ℝ)]

/-- The `O(ε)` part of the variational matrix in modal coordinates, `A₀' + 2Q(y₁, ·)`. -/
def cexA1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2 * cexY1 t 0, -1]

/-- The `O(ε²)` part `2Q(y₂, ·) + 3C(y₁, y₁, ·)` of the variational matrix. -/
def cexA2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2 * cexY2 t 0 - 6 * cexY1 t 0 ^ 2 + 3 / 2 * cexY1 t 1 ^ 2, 3 * cexY1 t 0 * cexY1 t 1]

/-- The `O(ε³)` part `2Q(y₃, ·) + 6C(y₁, y₂, ·)` of the variational matrix. -/
def cexA3 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 2 * cexY3 t 0 - 12 * cexY1 t 0 * cexY2 t 0 + 3 * cexY1 t 1 * cexY2 t 1,
    3 * (cexY1 t 0 * cexY2 t 1 + cexY2 t 0 * cexY1 t 1)]

/-- The rotating-frame data `F = R(−t) A₁ R(t)`, `G = R(−t) A₂ R(t)`, `H = R(−t) A₃ R(t)`. -/
def cexF (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA1 t * rot t

/-- The rotating-frame `O(ε²)` data. -/
def cexG (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA2 t * rot t

/-- The rotating-frame `O(ε³)` data. -/
def cexH (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := rot (-t) * cexA3 t * rot t

@[tmio T, powerlib_foundation] private theorem cexY1_d0 (t : ℝ) :
    HasDerivAt (fun t => cexY1 t 0) (((base 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) : Fin 2
        → ℝ) 0) t := by
  refine (((((Real.hasDerivAt_cos t).pow 2).const_mul (-2 : ℝ)).add (hasDerivAt_const t (1 :
      ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination ((0) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-(0)) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY1_d1 (t : ℝ) :
    HasDerivAt (fun t => cexY1 t 1) (((base 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) : Fin 2
        → ℝ) 1) t := by
  refine (((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-4 :
      ℝ))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY2_d0 (t : ℝ) :
    HasDerivAt (fun t => cexY2 t 0) (((base 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1]) :
        Fin 2 → ℝ) 0) t := by
  refine (((((((Real.hasDerivAt_cos t).pow 4).const_mul (4 / 15 : ℝ)).add (((Real.hasDerivAt_cos
      t).pow 2).const_mul (-4 / 15 : ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul
      ((Real.hasDerivAt_sin t).pow 1)).const_mul (4 / 3 : ℝ))).add (hasDerivAt_const t (-7 / 15 :
      ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-4 / 3 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-4 / 3 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY2_d1 (t : ℝ) :
    HasDerivAt (fun t => cexY2 t 1) (((base 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1]) :
        Fin 2 → ℝ) 1) t := by
  refine ((((((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (16
      / 15 : ℝ)).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-8 / 3 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-8 / 15 :
      ℝ))).add (hasDerivAt_const t (4 / 3 : ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-16 / 5 : ℝ) * Real.cos t ^ 2 + (8 / 15 : ℝ)) *
        Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-16 / 5 : ℝ) * Real.cos t ^ 2 + (8 / 15 : ℝ))) *
        Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY3_d0 (t : ℝ) :
    HasDerivAt (fun t => cexY3 t 0) (((base 0 1 *ᵥ cexY3 t + ![0, 2 * cexY1 t 0 * cexY2 t 0 - 2 *
        cexY1 t 0 ^ 3 + 3 / 2 * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) : Fin 2 → ℝ) 0) t := by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul (944 / 525 : ℝ)).add
      (((Real.hasDerivAt_cos t).pow 4).const_mul (-472 / 175 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-32 / 75 : ℝ))).add
      (((Real.hasDerivAt_cos t).pow 2).const_mul (1336 / 525 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (16 / 75 : ℝ))).add
      (hasDerivAt_const t (-144 / 175 : ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((32 / 25 : ℝ) * Real.cos t ^ 2 + (-16 / 75 : ℝ)) *
        Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((32 / 25 : ℝ) * Real.cos t ^ 2 + (-16 / 75 : ℝ))) *
        Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexY3_d1 (t : ℝ) :
    HasDerivAt (fun t => cexY3 t 1) (((base 0 1 *ᵥ cexY3 t + ![0, 2 * cexY1 t 0 * cexY2 t 0 - 2 *
        cexY1 t 0 ^ 3 + 3 / 2 * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) : Fin 2 → ℝ) 1) t := by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (1888 / 175 : ℝ)).add (((Real.hasDerivAt_cos t).pow 4).const_mul (128 / 75 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1888 /
      175 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-128 / 75 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (2672 /
      525 : ℝ))).add (hasDerivAt_const t (16 / 75 : ℝ)))).congr_deriv ?_
  (simp [cexY1, cexY2, cexY3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, base,
      Real.cos_two_mul, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-208 / 35 : ℝ) * Real.cos t ^ 4 + (1464 / 175 : ℝ) * Real.cos t ^ 2 +
        (-2672 / 525 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-208 / 35 : ℝ) * Real.cos t ^ 4 + (1464 / 175 : ℝ) * Real.cos t ^ 2
        + (-2672 / 525 : ℝ))) * Real.sin_sq_add_cos_sq t)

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

@[tmio T, powerlib_foundation] private theorem cexP2_d00 (t : ℝ) :
    HasDerivAt (fun t => cexP2 t 0 0)
      (((cexG t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) t
          := by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul (521 / 45 : ℝ)).add
      (((Real.hasDerivAt_cos t).pow 4).const_mul (-2399 / 120 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-5 / 12 : ℝ))).add
      (((Real.hasDerivAt_cos t).pow 2).const_mul (127 / 15 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1 / 6 : ℝ))).add
      (hasDerivAt_const t (-19 / 360 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-48 : ℝ) * (Real.cos t
        ^ 3 * Real.sin t ^ 1) + (-11 / 12 : ℝ) * Real.cos t ^ 2 + (23 / 2 : ℝ) * (Real.cos t ^ 1
        * Real.sin t ^ 1) + (-5 / 6 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-48 : ℝ) * (Real.cos
        t ^ 3 * Real.sin t ^ 1) + (-11 / 12 : ℝ) * Real.cos t ^ 2 + (23 / 2 : ℝ) * (Real.cos t ^
        1 * Real.sin t ^ 1) + (-5 / 6 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d01 (t : ℝ) :
    HasDerivAt (fun t => cexP2 t 0 1)
      (((cexG t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) t
          := by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-521 / 45 : ℝ)).add (((Real.hasDerivAt_cos t).pow 4).const_mul (-11 / 12 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (6349 /
      360 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (19 / 12 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1589 /
      240 : ℝ))).add (hasDerivAt_const t (-2 / 3 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((-521 / 45 : ℝ) * Real.cos t ^ 4 + (1 : ℝ) * (Real.cos t ^ 3 *
        Real.sin t ^ 1) + (24 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (667 / 120 : ℝ) *
        Real.cos t ^ 2 + (19 / 6 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-13 / 16 : ℝ)) *
        Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((-521 / 45 : ℝ) * Real.cos t ^ 4 + (1 : ℝ) * (Real.cos t ^ 3 *
        Real.sin t ^ 1) + (24 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (667 / 120 : ℝ) *
        Real.cos t ^ 2 + (19 / 6 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-13 / 16 : ℝ))) *
        Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d10 (t : ℝ) :
    HasDerivAt (fun t => cexP2 t 1 0)
      (((cexG t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) t
          := by
  refine ((((((((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-521 / 45 : ℝ)).add (((Real.hasDerivAt_cos t).pow 4).const_mul (-5 / 12 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (1987 /
      360 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-1 / 4 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-5 / 16 :
      ℝ))).add (hasDerivAt_const t (2 / 3 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((4 : ℝ) * Real.cos t ^ 6 + (89 / 9 : ℝ) * Real.cos t ^ 4 + (-607 / 120
        : ℝ) * Real.cos t ^ 2 + (5 / 16 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((4 : ℝ) * Real.cos t ^ 6 + (89 / 9 : ℝ) * Real.cos t ^ 4 + (-607 /
        120 : ℝ) * Real.cos t ^ 2 + (5 / 16 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP2_d11 (t : ℝ) :
    HasDerivAt (fun t => cexP2 t 1 1)
      (((cexG t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) t
          := by
  refine (((((((((Real.hasDerivAt_cos t).pow 6).const_mul (-521 / 45 : ℝ)).add
      (((Real.hasDerivAt_cos t).pow 4).const_mul (1769 / 120 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (11 / 12 : ℝ))).add
      (((Real.hasDerivAt_cos t).pow 2).const_mul (-52 / 15 : ℝ))).add ((((Real.hasDerivAt_cos
      t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-1 / 3 : ℝ))).add
      (hasDerivAt_const t (109 / 360 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexA1, cexA2, cexY1, cexY2, cexP1, cexL1, cexL2, rot_eq, Matrix.mul_apply,
      Fin.sum_univ_two, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((1 : ℝ) * Real.cos t ^ 4 + (24 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^
        1) + (5 / 12 : ℝ) * Real.cos t ^ 2 + (1 / 3 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((1 : ℝ) * Real.cos t ^ 4 + (24 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^
        1) + (5 / 12 : ℝ) * Real.cos t ^ 2 + (1 / 3 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d00 (t : ℝ) :
    HasDerivAt (fun t => cexP3 t 0 0)
      (((cexH t + cexF t * cexP2 t + cexG t * cexP1 t - cexP1 t * cexL2 - cexP2 t * cexL1 -
          cexL3) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) t := by
  refine (((((((((((Real.hasDerivAt_cos t).pow 8).const_mul (-163339 / 12600 : ℝ)).add
      (((Real.hasDerivAt_cos t).pow 6).const_mul (371653 / 12600 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-7843 /
      600 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul (-103531 / 6300 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (92971 /
      7200 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-4723 / 3150 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (557 / 720
      : ℝ))).add (hasDerivAt_const t (7 / 5 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((628 / 9 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-24 : ℝ) *
        (Real.cos t ^ 5 * Real.sin t ^ 3) + (403 / 30 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) +
        (-44 / 3 : ℝ) * (Real.cos t ^ 4 * Real.sin t ^ 2) + (-12 : ℝ) * (Real.cos t ^ 3 *
        Real.sin t ^ 3) + (-33949 / 1800 : ℝ) * Real.cos t ^ 4 + (-7007 / 180 : ℝ) * (Real.cos t
        ^ 3 * Real.sin t ^ 1) + (26 / 3 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (2443 / 480 :
        ℝ) * Real.cos t ^ 2 + (-319 / 120 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-19 / 720 :
        ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((628 / 9 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-24 : ℝ) *
        (Real.cos t ^ 5 * Real.sin t ^ 3) + (403 / 30 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) +
        (-44 / 3 : ℝ) * (Real.cos t ^ 4 * Real.sin t ^ 2) + (-12 : ℝ) * (Real.cos t ^ 3 *
        Real.sin t ^ 3) + (-33949 / 1800 : ℝ) * Real.cos t ^ 4 + (-7007 / 180 : ℝ) * (Real.cos t
        ^ 3 * Real.sin t ^ 1) + (26 / 3 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (2443 / 480 :
        ℝ) * Real.cos t ^ 2 + (-319 / 120 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (-19 / 720 :
        ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d01 (t : ℝ) :
    HasDerivAt (fun t => cexP3 t 0 1)
      (((cexH t + cexF t * cexP2 t + cexG t * cexP1 t - cexP1 t * cexL2 - cexP2 t * cexL1 -
          cexL3) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) t := by
  refine ((((((((((((Real.hasDerivAt_cos t).pow 7).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (163339 / 12600 : ℝ)).add (((Real.hasDerivAt_cos t).pow 6).const_mul (-33949 / 1800 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-1853557 / 75600 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul (277471 / 7200 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (2542441 / 302400 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (-159929 / 7200 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (775309 / 201600 : ℝ))).add (hasDerivAt_const t (9127 / 3600 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((24 : ℝ) * (Real.cos t ^ 6 * Real.sin t ^ 2) + (163339 / 12600 : ℝ) *
        Real.cos t ^ 6 + (-158 / 45 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-364 / 5 : ℝ) *
        (Real.cos t ^ 4 * Real.sin t ^ 2) + (-12 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 3) +
        (-187309 / 10800 : ℝ) * Real.cos t ^ 4 + (177989 / 1800 : ℝ) * (Real.cos t ^ 3 * Real.sin
        t ^ 1) + (346 / 15 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (209743 / 100800 : ℝ) *
        Real.cos t ^ 2 + (-49673 / 1200 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (91 / 1920 :
        ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((24 : ℝ) * (Real.cos t ^ 6 * Real.sin t ^ 2) + (163339 / 12600 : ℝ)
        * Real.cos t ^ 6 + (-158 / 45 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-364 / 5 : ℝ) *
        (Real.cos t ^ 4 * Real.sin t ^ 2) + (-12 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 3) +
        (-187309 / 10800 : ℝ) * Real.cos t ^ 4 + (177989 / 1800 : ℝ) * (Real.cos t ^ 3 * Real.sin
        t ^ 1) + (346 / 15 : ℝ) * (Real.cos t ^ 2 * Real.sin t ^ 2) + (209743 / 100800 : ℝ) *
        Real.cos t ^ 2 + (-49673 / 1200 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 1) + (91 / 1920 :
        ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d10 (t : ℝ) :
    HasDerivAt (fun t => cexP3 t 1 0)
      (((cexH t + cexF t * cexP2 t + cexG t * cexP1 t - cexP1 t * cexL2 - cexP2 t * cexL1 -
          cexL3) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) t := by
  refine ((((((((((((Real.hasDerivAt_cos t).pow 7).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (163339 / 12600 : ℝ)).add (((Real.hasDerivAt_cos t).pow 6).const_mul (-7843 / 600 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-217309 / 15120 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul (72047 / 7200 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-572647 / 302400 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (763 / 1440 :
      ℝ))).add ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul
      (-457 / 640 : ℝ))).add (hasDerivAt_const t (9127 / 3600 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((628 / 9 : ℝ) * Real.cos t ^ 8 + (-24 : ℝ) * (Real.cos t ^ 6 *
        Real.sin t ^ 2) + (-139159 / 1800 : ℝ) * Real.cos t ^ 6 + (-44 / 3 : ℝ) * (Real.cos t ^ 5
        * Real.sin t ^ 1) + (-12 : ℝ) * (Real.cos t ^ 4 * Real.sin t ^ 2) + (497957 / 15120 : ℝ)
        * Real.cos t ^ 4 + (26 / 3 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (304687 / 100800 :
        ℝ) * Real.cos t ^ 2 + (457 / 640 : ℝ)) * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((628 / 9 : ℝ) * Real.cos t ^ 8 + (-24 : ℝ) * (Real.cos t ^ 6 *
        Real.sin t ^ 2) + (-139159 / 1800 : ℝ) * Real.cos t ^ 6 + (-44 / 3 : ℝ) * (Real.cos t ^ 5
        * Real.sin t ^ 1) + (-12 : ℝ) * (Real.cos t ^ 4 * Real.sin t ^ 2) + (497957 / 15120 : ℝ)
        * Real.cos t ^ 4 + (26 / 3 : ℝ) * (Real.cos t ^ 3 * Real.sin t ^ 1) + (304687 / 100800 :
        ℝ) * Real.cos t ^ 2 + (457 / 640 : ℝ))) * Real.sin_sq_add_cos_sq t)

@[tmio T, powerlib_foundation] private theorem cexP3_d11 (t : ℝ) :
    HasDerivAt (fun t => cexP3 t 1 1)
      (((cexH t + cexF t * cexP2 t + cexG t * cexP1 t - cexP1 t * cexL2 - cexP2 t * cexL1 -
          cexL3) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) t := by
  refine (((((((((((Real.hasDerivAt_cos t).pow 8).const_mul (163339 / 12600 : ℝ)).add
      (((Real.hasDerivAt_cos t).pow 6).const_mul (-93901 / 4200 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 5).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (33949 /
      1800 : ℝ))).add (((Real.hasDerivAt_cos t).pow 4).const_mul (8233 / 1400 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 3).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-12259 /
      800 : ℝ))).add (((Real.hasDerivAt_cos t).pow 2).const_mul (26627 / 12600 : ℝ))).add
      ((((Real.hasDerivAt_cos t).pow 1).mul ((Real.hasDerivAt_sin t).pow 1)).const_mul (-109 /
      720 : ℝ))).add (hasDerivAt_const t (7 / 5 : ℝ)))).congr_deriv ?_
  (simp [cexF, cexG, cexH, cexA1, cexA2, cexA3, cexY1, cexY2, cexY3, cexP1, cexP2, cexL1, cexL2,
      cexL3, rot_eq, Matrix.mul_apply, Fin.sum_univ_two, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]) <;>
  first
    | linear_combination (((24 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-158 / 45 : ℝ) *
        Real.cos t ^ 6 + (-364 / 5 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-12 : ℝ) *
        (Real.cos t ^ 4 * Real.sin t ^ 2) + (229 / 50 : ℝ) * Real.cos t ^ 4 + (346 / 15 : ℝ) *
        (Real.cos t ^ 3 * Real.sin t ^ 1) + (2197 / 480 : ℝ) * Real.cos t ^ 2 + (109 / 720 : ℝ))
        * Real.sin_sq_add_cos_sq t)
    | linear_combination ((-((24 : ℝ) * (Real.cos t ^ 7 * Real.sin t ^ 1) + (-158 / 45 : ℝ) *
        Real.cos t ^ 6 + (-364 / 5 : ℝ) * (Real.cos t ^ 5 * Real.sin t ^ 1) + (-12 : ℝ) *
        (Real.cos t ^ 4 * Real.sin t ^ 2) + (229 / 50 : ℝ) * Real.cos t ^ 4 + (346 / 15 : ℝ) *
        (Real.cos t ^ 3 * Real.sin t ^ 1) + (2197 / 480 : ℝ) * Real.cos t ^ 2 + (109 / 720 : ℝ)))
        * Real.sin_sq_add_cos_sq t)

/-- **The forced responses.** `y₁`, `y₂`, `y₃` are periodic solutions of `ẏ₁ = A y₁ + b`,
`ẏ₂ = A y₂ + h₂`, `ẏ₃ = A y₃ + h₃` with `A = base 0 1`, `b = (0, −3 cos 2t)`,
`h₂ = Q(y₁, y₁) + A₀' y₁` and `h₃ = 2Q(y₁, y₂) + C(y₁, y₁, y₁) + A₀' y₂` for the quadratic
`Q(z, z) = (0, z₁²)`, the cubic `C(z, z, z) = (0, −2z₁³ + (3/2) z₁ z₂²)` and `A₀' z = (0, −z₂)`.
    -/
@[tmio T, powerlib_foundation] theorem cex_responses :
    (∀ t, HasDerivAt cexY1 (base 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]) t) ∧
    (∀ t, HasDerivAt cexY2 (base 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1]) t) ∧
    (∀ t, HasDerivAt cexY3 (base 0 1 *ᵥ cexY3 t + ![0, 2 * cexY1 t 0 * cexY2 t 0 -
      2 * cexY1 t 0 ^ 3 + 3 / 2 * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]) t) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩ <;> refine hasDerivAt_pi.2 fun i => ?_ <;>
    fin_cases i
  exacts [cexY1_d0 _, cexY1_d1 _, cexY2_d0 _, cexY2_d1 _, cexY3_d0 _, cexY3_d1 _]

/-- **The near-identity coefficients.** `U₁ = cexP1`, `U₂ = cexP2`, `U₃ = cexP3` are primitives of
the averaging recursion of the rotating-frame data with the averaged matrices
`Λ₁ = cexL1`, `Λ₂ = cexL2`, `Λ₃ = cexL3`. -/
@[tmio T, powerlib_foundation] theorem cex_primitives :
    (∀ t, HasDerivAt cexP1 (cexF t - cexL1) t) ∧
    (∀ t, HasDerivAt cexP2 (cexG t + cexF t * cexP1 t - cexP1 t * cexL1 - cexL2) t) ∧
    (∀ t, HasDerivAt cexP3 (cexH t + cexF t * cexP2 t + cexG t * cexP1 t - cexP1 t * cexL2 -
      cexP2 t * cexL1 - cexL3) t) := by
  refine ⟨fun t => hasDerivAt_of_entries (cexP1_d00 t) (cexP1_d01 t) (cexP1_d10 t) (cexP1_d11 t),
    fun t => hasDerivAt_of_entries (cexP2_d00 t) (cexP2_d01 t) (cexP2_d10 t) (cexP2_d11 t),
    fun t => hasDerivAt_of_entries (cexP3_d00 t) (cexP3_d01 t) (cexP3_d10 t) (cexP3_d11 t)⟩
/-! ## The averaged matrices -/

@[tmio T, powerlib_foundation] private theorem cex_endpoints :
    cexP1 0 = 0 ∧ cexP1 Real.pi = 0 ∧ cexP2 0 = 0 ∧ cexP2 Real.pi = 0 ∧ cexP3 0 = 0 ∧
      cexP3 Real.pi = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> norm_num [cexP1, cexP2, cexP3])

@[tmio T, powerlib_foundation] private theorem cex_continuous :
    Continuous cexF ∧ Continuous cexG ∧ Continuous cexH ∧ Continuous cexP1 ∧
      Continuous cexP2 ∧ Continuous cexA2 ∧ Continuous cexA3 := by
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
  have c0 : Continuous fun t => cexY3 t 0 := by
    simp only [cexY3, Matrix.cons_val_zero]; fun_prop
  have hA1 : Continuous cexA1 :=
    continuous_mat2 continuous_const continuous_const (by fun_prop) continuous_const
  have hA2 : Continuous cexA2 := continuous_mat2 continuous_const continuous_const
    (by fun_prop) (by fun_prop)
  have hA3 : Continuous cexA3 := continuous_mat2 continuous_const continuous_const
    (by fun_prop) (by fun_prop)
  obtain ⟨p1, p2, -⟩ := cex_primitives
  exact ⟨(hr'.matrix_mul hA1).matrix_mul hr, (hr'.matrix_mul hA2).matrix_mul hr,
    (hr'.matrix_mul hA3).matrix_mul hr,
    continuous_iff_continuousAt.2 fun t => (p1 t).continuousAt,
    continuous_iff_continuousAt.2 fun t => (p2 t).continuousAt, hA2, hA3⟩

/-- **The averaged matrices of the counterexample.** Over one period `T = π`:
`Λ₁ = avgOne F π = cexL1`, `Λ₂ = avgTwo F G π = cexL2`, `Λ₃ = avgThree F G H π = cexL3`
(`TwoStateThird.avg_of_prim` with the explicit primitives of `cex_primitives`). -/
@[tmio T, powerlib_foundation] theorem cex_averages :
    avgOne cexF Real.pi = cexL1 ∧ avgTwo cexF cexG Real.pi = cexL2 ∧
      avgThree cexF cexG cexH Real.pi = cexL3 := by
  obtain ⟨h1, h2, h3⟩ := cex_primitives
  obtain ⟨e10, e1π, e20, e2π, e30, e3π⟩ := cex_endpoints
  obtain ⟨cF, cG, cH, cP1, cP2, -, -⟩ := cex_continuous
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨a1, p1⟩ := avg_of_prim cF hπ h1 e10 e1π
  have hA1 : avgOne cexF Real.pi = cexL1 := a1
  have hU1 : ∀ t, primOne cexF Real.pi t = cexP1 t := fun t => by rw [primOne, hA1]; exact p1 t
  have hI2 : intTwo cexF cexG Real.pi =
      fun t => cexG t + cexF t * cexP1 t - cexP1 t * cexL1 :=
    funext fun t => by rw [intTwo, hU1, hA1]
  obtain ⟨a2, p2⟩ := avg_of_prim (g := intTwo cexF cexG Real.pi)
    (by rw [hI2]; exact (cG.add (cF.matrix_mul cP1)).sub (cP1.matrix_mul continuous_const)) hπ
    (fun t => by rw [hI2]; exact h2 t) e20 e2π
  have hA2 : avgTwo cexF cexG Real.pi = cexL2 := a2
  have hU2 : ∀ t, primTwo cexF cexG Real.pi t = cexP2 t := fun t => by
    rw [primTwo, hA2]; exact p2 t
  have hI3 : intThree cexF cexG cexH Real.pi = fun t => cexH t + cexF t * cexP2 t +
      cexG t * cexP1 t - cexP1 t * cexL2 - cexP2 t * cexL1 :=
    funext fun t => by rw [intThree, hU1, hU2, hA1, hA2]
  obtain ⟨a3, -⟩ := avg_of_prim (g := intThree cexF cexG cexH Real.pi)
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
def cexR2 (t : ℝ) : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ := fromBlocks (cexA2 t) 0 0 0

/-- The `O(ε³)` part of the variational matrix on `ℝ^{Fin 2 ⊕ ∅}`. -/
def cexR3 (t : ℝ) : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ := fromBlocks (cexA3 t) 0 0 0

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

@[tmio T, powerlib_foundation] private theorem cex_blk :
    (∀ t ∈ Icc 0 Real.pi, blk (BlockAveraging.FzcB 0 0 2 Real.pi (0 : Matrix Empty Empty ℝ)
      ((1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) * cexA1c *
        (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ))
      (1 * cexA0' * 1)) t = cexF t) ∧
    (∀ t ∈ Icc 0 Real.pi, blk (RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
      (fun t => 1 * cexR2 t * 1)) t = cexG t) ∧
    (∀ t ∈ Icc 0 Real.pi, blk (RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
      (fun t => 1 * cexR3 t * 1)) t = cexH t) := by
  have h2 : ∀ t : ℝ, 2 * t / 2 = t := fun t => by ring
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [blk, BlockAveraging.FzcB, BlockAveraging.clampT_of_mem ht, BlockAveraging.FzB]
    have e : ∀ A B : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ, (A + B).toBlocks₁₁ =
        A.toBlocks₁₁ + B.toBlocks₁₁ := fun _ _ => rfl
    rw [e, BlockAveraging.Fz_toBlocks₁₁, RemainderSecond.psi_conj_toBlocks₁₁, TwoToOne.stdForm,
        h2]
    have hm : (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [hm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, cexF]
    have hs : slowFlowMatrix 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
    rw [hs, zero_add, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TwoToOne.modReal, cexA1, cexA1c, cexA0', cexY1, Real.cos_two_mul] <;> ring
  · rw [blk, RemainderSecond.frameConj, BlockAveraging.clampT_of_mem ht,
      RemainderSecond.psi_conj_toBlocks₁₁, h2, cexG]
    simp [cexR2]
  · rw [blk, RemainderSecond.frameConj, BlockAveraging.clampT_of_mem ht,
      RemainderSecond.psi_conj_toBlocks₁₁, h2, cexH]
    simp [cexR3]

/-- **A two-state forced orbit with `Δ = 0` and `Δ₃ < 0`.** For the forced oscillator
`ẍ + x + x² − 2x³ + (3/2) x ẋ² = 3ε cos 2t − ε ẋ` in the modal coordinates `z = (x, −ẋ)`
(`ż = base(0, 1) z + ε b(t) + ε A₀' z + Q(z, z) + C(z, z, z)`, `b = (0, −3 cos 2t)`,
`A₀' = diag(0, −1)`, `Q(z, z) = (0, z₁²)`, `C(z, z, z) = (0, −2z₁³ + (3/2) z₁ z₂²)`, `ω = 2`,
`T = π`), with the forced responses `y₁`, `y₂`, `y₃` of `cex_responses` and the variational data
`A₁ = A₀' + 2Q(y₁, ·)`, `A₂ = cexR2`, `A₃ = cexR3`: `λ₁ = −1/2`, `g = −j` (so `Re λ₁ < 0` and
`|λ₁| = |g/2|`: the first-order boundary), `Δ = orbitMixed … = 0` and
`Δ₃ = physThird … = −(3941/11520) π² < 0`: `Δ₃ > 0` does not hold for every two-state forced
system on `Δ = 0`. These are the decisive quantities of `ForcedOrbitThird.orbit_boundary_third`
(Floquet instability for `Δ₃ < 0`) and `ThirdMultiplier.orbit_critical_multiplier_third`
(`μ_c = −1 − (3941/11520) π ε³ + O(ε⁴)`) for this system. -/
@[tmio T, powerlib_foundation] theorem two_state_counterexample :
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ)) = -1 / 2 ∧
    physLeft (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) ⬝ᵥ (cexA1c *ᵥ
      star (physRight (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ))) = -Complex.I ∧
    ForcedOrbitSecond.orbitMixed (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c cexR2 = 0 ∧
    RemainderThird.physThird (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) 1
      (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c cexR2 cexR3 = -(3941 / 11520) * Real.pi ^ 2 := by
  obtain ⟨hlam, hg⟩ := cex_lambda
  obtain ⟨hFe, hGe, hHe⟩ := cex_blk
  obtain ⟨-, -, -, -, -, cA2, cA3⟩ := cex_continuous
  obtain ⟨m1, m2, m3⟩ := cex_averages
  have hT : 2 * Real.pi / 2 = Real.pi := by ring
  have hR2 : Continuous (fun t => (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) * cexR2 t * 1)
      := by
    simp only [Matrix.one_mul, Matrix.mul_one, cexR2]
    exact cA2.matrix_fromBlocks continuous_const continuous_const continuous_const
  have hR3 : Continuous (fun t => (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) * cexR3 t * 1)
      := by
    simp only [Matrix.one_mul, Matrix.mul_one, cexR3]
    exact cA3.matrix_fromBlocks continuous_const continuous_const continuous_const
  set F := BlockAveraging.FzcB 0 0 2 Real.pi (0 : Matrix Empty Empty ℝ)
    ((1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ) * cexA1c *
      (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ).map (algebraMap ℝ ℂ)) (1 * cexA0' * 1)
    with hFd
  set G := RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
    (fun t => 1 * cexR2 t * 1) with hGd
  set H := RemainderSecond.frameConj 2 Real.pi (0 : Matrix Empty Empty ℝ)
    (fun t => 1 * cexR3 t * 1) with hHd
  have hF : Continuous F := BlockAveraging.continuous_FzcB 0 0 2 Real.pi _ _ _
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
    norm_num [cexL1, cexL2, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨b1, b2⟩ := two_state_boundary_avg hF hG hH Real.pi_ne_zero E hdet
  obtain ⟨a1, -, -⟩ := frameThirdR_avg hF hG hH Real.pi_ne_zero E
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
    norm_num [cexL1, cexL2, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [RemainderThird.physThird, hT, b2 hmix, l1, l2, l3]
    norm_num [cexL1, cexL2, cexL3, Matrix.det_fin_two, mixedDet, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring


end powerlib.ParametricResonance.TwoStateCounterexample
