import theorem.ParametricResonance.TwoStateOrbitEighth
import theorem.ParametricResonance.TwoStateCounterexampleOrbit
import theorem.ParametricResonance.JacobianCoeffApprox

/-! # The two-state family: the variational matrix to order `ε⁸`

`TwoStateConicAllOrders.two_state_family_all_orders` writes the variational matrix along the small
forced orbits of the family `ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ`
(`TwoStateCounterexampleOrbit.cexField`, modal coordinates `z = (x, −ẋ)`, `ω = 2`, `T = π`) as a
power series `A + ε(A₀' + Re{A₁ e^{2jt}}) + ε² ∑ₙ εⁿ Rₙ(t)` and identifies `R₀ = cexR2`,
`R₁ = cexR3`. This file identifies `R₀, …, R₆` in closed form, by
`JacobianApprox.jacobian_coeff_approx` with `m = 6`, from the forced responses `y₁, …, y₈` of
`TwoStateCounterexample`, `TwoStateOrbitSixth` and `TwoStateOrbitEighth`:

* `cexYk` — the forced responses `y₁, …, y₈` as one sequence; `cexYa` — the truncated orbit
  `ỹ_ε = ∑ₖ₌₁⁸ εᵏ yₖ`, `π`-periodic, `‖ỹ_ε‖ = O(ε)`, solving the forced system up to a residual
  `ε⁹ (0, P(ε, t))` with an explicit polynomial `P` in `ε` and the responses;
* `cexS` — `Sₙ(t) = (0, 0; 2(yₙ₊₂)₀ + [3b Y₀² − d Y₁²]ₙ₊₂, −2d [Y₀ Y₁]ₙ₊₂)`, `[·]ₖ` the coefficient
  of `εᵏ` along `Y = ∑ⱼ εʲ yⱼ`: the variational matrix along `ỹ_ε` is
  `A + ε(A₀' + Re{A₁ e^{2jt}}) + ε² ∑ₙ₌₀⁶ εⁿ Sₙ(t) + ε⁹ N(ε, t)` exactly
  (`TwoStateCounterexampleOrbit.matX_cexField`);
* `two_state_jacobian_coeffs_eighth` — every geometrically bounded coefficient series `R` of the
  variational matrix along the forced orbits has `Rₙ = Sₙ` for `n ≤ 6` (with `S₀ = cexR2`,
  `S₁ = cexR3`).

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model.
* `R₀, …, R₆` only. The Picard coefficients of the critical exponent from these closed forms and
  the `kappaCoeff` recursion are in `TwoStatePicardFifth` and `TwoStateKappaFour` (`κ₄`, from
  `R₀, …, R₃`) and in `TwoStatePicardSixth`, `TwoStatePicardSeventh` and `TwoStateKappaSix`
  (`κ₆` and the sign at `u₀`).

Source: the open items of `theorem/ParametricResonance/TwoStateOrbitSixth.lean` (Scope: the
instance of `JacobianApprox.jacobian_coeff_approx` for this family is not derived there) and of
`theorem/ParametricResonance/TwoStateOrbitEighth.lean` (Scope: `R₅`, `R₆` by
`JacobianApprox.jacobian_coeff_approx` with `m = 6`); `JacobianApprox.jacobian_coeff_approx`,
`TwoStateCounterexampleOrbit.cex_smooth_data`, `ForcedOrbit.exists_minv_of_modal`,
`Periodic.exists_bound_of_periodic_param`, `TwoStateCounterexample.cexY1_zero`,
`TwoStateOrbitEighth.cex_responses_eighth`, `TwoStateOrbitEighth.cex_periodic_eighth`; regular
perturbation of periodic solutions (Hale, *Ordinary Differential Equations*, Ch. IV).

Results.
* `cexYk`, `cexYa`, `cexS` — the responses, the truncated orbit, the coefficients.
* `two_state_jacobian_coeffs_eighth` — `Rₙ = Sₙ` for `n ≤ 6`.

Corrections.
None: an extension (`R₂, …, R₆` of `TwoStateConicAllOrders.two_state_family_all_orders`).

Family and connection conclusions.
None: static evidence on periodically forced ODEs (variational matrix along the forced orbit).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateJacobianEighth

set_option maxSynthPendingDepth 3

open Matrix Set Filter Topology Complex
open scoped Matrix.Norms.Operator
open TwoStateCounterexample TwoStateCounterexampleOrbit TwoStateOrbitSixth TwoStateOrbitEighth
open ForcedOrbit (matX smJ smA1)
open BlockAveraging (physJ expS)
open Transform (complexSymm)

local notation "X₂" => Fin 2 ⊕ Empty

/-- The forced responses `y₁, …, y₈` of the family as one sequence (`yₖ = 0` otherwise). -/
def cexYk (b d : ℝ) : ℕ → ℝ → Fin 2 → ℝ
  | 1 => cexY1
  | 2 => cexY2
  | 3 => cexY3 b d
  | 4 => cexY4 b d
  | 5 => cexY5 b d
  | 6 => cexY6 b d
  | 7 => cexY7 b d
  | 8 => cexY8 b d
  | _ => fun _ => 0

/-- The truncated forced orbit `ỹ_ε(t) = ∑ₖ₌₁⁸ εᵏ yₖ(t)`. -/
def cexYa (b d ε t : ℝ) : X₂ → ℝ := lift2 (∑ k ∈ Finset.range 9, ε ^ k • cexYk b d k t)

/-- The coefficients `Sₙ(t) = (0, 0; 2(yₙ₊₂)₀ + [3b Y₀² − d Y₁²]ₙ₊₂, −2d [Y₀ Y₁]ₙ₊₂)` of the
variational matrix along the truncated orbit (`[·]ₖ` the coefficient of `εᵏ`). -/
def cexS (b d : ℝ) (n : ℕ) (t : ℝ) : Matrix X₂ X₂ ℝ :=
  fromBlocks !![0, 0; 2 * cexYk b d (n + 2) t 0 + ∑ i ∈ Finset.range (n + 3),
      (3 * b * cexYk b d i t 0 * cexYk b d (n + 2 - i) t 0 -
        d * cexYk b d i t 1 * cexYk b d (n + 2 - i) t 1),
    -(2 * d * ∑ i ∈ Finset.range (n + 3), cexYk b d i t 0 * cexYk b d (n + 2 - i) t 1)] 0 0 0

/-- The derivatives `ẏₖ = A yₖ + hₖ` of the forced responses (`cex_responses`,
`cex_responses_high`, `cex_responses_eighth`). -/
private def cexYd (b d : ℝ) : ℕ → ℝ → Fin 2 → ℝ
  | 1 => fun t => complexSymm 0 1 *ᵥ cexY1 t + ![0, -3 * Real.cos (2 * t)]
  | 2 => fun t => complexSymm 0 1 *ᵥ cexY2 t + ![0, cexY1 t 0 ^ 2 - cexY1 t 1]
  | 3 => fun t => complexSymm 0 1 *ᵥ cexY3 b d t + ![0, 2 * cexY1 t 0 * cexY2 t 0 + b * cexY1 t 0 ^
      3 - d * cexY1 t 0 * cexY1 t 1 ^ 2 - cexY2 t 1]
  | 4 => fun t => complexSymm 0 1 *ᵥ cexY4 b d t + ![0, 2 * cexY1 t 0 * cexY3 b d t 0 + cexY2 t 0 ^
      (2 : ℕ) + 3 * b * cexY1 t 0 * cexY1 t 0 * cexY2 t 0 - 2 * d * cexY1 t 0 * cexY1 t 1 * cexY2 t
      1 - d * cexY2 t 0 * cexY1 t 1 * cexY1 t 1 - cexY3 b d t 1]
  | 5 => fun t => complexSymm 0 1 *ᵥ cexY5 b d t + ![0, 2 * cexY1 t 0 * cexY4 b d t 0 + 2 * cexY2 t
      0 * cexY3 b d t 0 + 3 * b * cexY1 t 0 * cexY1 t 0 * cexY3 b d t 0 + 3 * b * cexY1 t 0 * cexY2
      t 0 * cexY2 t 0 - 2 * d * cexY1 t 0 * cexY1 t 1 * cexY3 b d t 1 - d * cexY1 t 0 * cexY2 t 1 *
      cexY2 t 1 - 2 * d * cexY2 t 0 * cexY1 t 1 * cexY2 t 1 - d * cexY3 b d t 0 * cexY1 t 1 * cexY1
      t 1 - cexY4 b d t 1]
  | 6 => fun t => complexSymm 0 1 *ᵥ cexY6 b d t + ![0, 2 * cexY1 t 0 * cexY5 b d t 0 + 2 * cexY2 t
      0 * cexY4 b d t 0 + cexY3 b d t 0 ^ (2 : ℕ) + 3 * b * cexY1 t 0 * cexY1 t 0 * cexY4 b d t 0 +
      6 * b * cexY1 t 0 * cexY2 t 0 * cexY3 b d t 0 + b * cexY2 t 0 * cexY2 t 0 * cexY2 t 0 - 2 * d
      * cexY1 t 0 * cexY1 t 1 * cexY4 b d t 1 - 2 * d * cexY1 t 0 * cexY2 t 1 * cexY3 b d t 1 - 2 *
      d * cexY2 t 0 * cexY1 t 1 * cexY3 b d t 1 - d * cexY2 t 0 * cexY2 t 1 * cexY2 t 1 - 2 * d *
      cexY3 b d t 0 * cexY1 t 1 * cexY2 t 1 - d * cexY4 b d t 0 * cexY1 t 1 * cexY1 t 1 - cexY5 b d
      t 1]
  | 7 => fun t => complexSymm 0 1 *ᵥ cexY7 b d t + ![0, 3 * b * cexY1 t 0 * cexY1 t 0 * cexY5 b d t
      0 + 6 * b * cexY1 t 0 * cexY2 t 0 * cexY4 b d t 0 + 3 * b * cexY1 t 0 * cexY3 b d t 0 * cexY3
      b d t 0 + 3 * b * cexY2 t 0 * cexY2 t 0 * cexY3 b d t 0 - 2 * d * cexY1 t 0 * cexY1 t 1 *
      cexY5 b d t 1 - 2 * d * cexY1 t 0 * cexY2 t 1 * cexY4 b d t 1 - d * cexY1 t 0 * cexY3 b d t 1
      * cexY3 b d t 1 - d * cexY1 t 1 * cexY1 t 1 * cexY5 b d t 0 - 2 * d * cexY1 t 1 * cexY2 t 0 *
      cexY4 b d t 1 - 2 * d * cexY1 t 1 * cexY2 t 1 * cexY4 b d t 0 - 2 * d * cexY1 t 1 * cexY3 b d
      t 0 * cexY3 b d t 1 - 2 * d * cexY2 t 0 * cexY2 t 1 * cexY3 b d t 1 - d * cexY2 t 1 * cexY2 t
      1 * cexY3 b d t 0 + 2 * cexY1 t 0 * cexY6 b d t 0 + 2 * cexY2 t 0 * cexY5 b d t 0 + 2 * cexY3
      b d t 0 * cexY4 b d t 0 - cexY6 b d t 1]
  | 8 => fun t => complexSymm 0 1 *ᵥ cexY8 b d t + ![0, 3 * b * cexY1 t 0 * cexY1 t 0 * cexY6 b d t
      0 + 6 * b * cexY1 t 0 * cexY2 t 0 * cexY5 b d t 0 + 6 * b * cexY1 t 0 * cexY3 b d t 0 * cexY4
      b d t 0 + 3 * b * cexY2 t 0 * cexY2 t 0 * cexY4 b d t 0 + 3 * b * cexY2 t 0 * cexY3 b d t 0 *
      cexY3 b d t 0 - 2 * d * cexY1 t 0 * cexY1 t 1 * cexY6 b d t 1 - 2 * d * cexY1 t 0 * cexY2 t 1
      * cexY5 b d t 1 - 2 * d * cexY1 t 0 * cexY3 b d t 1 * cexY4 b d t 1 - d * cexY1 t 1 * cexY1 t
      1 * cexY6 b d t 0 - 2 * d * cexY1 t 1 * cexY2 t 0 * cexY5 b d t 1 - 2 * d * cexY1 t 1 * cexY2
      t 1 * cexY5 b d t 0 - 2 * d * cexY1 t 1 * cexY3 b d t 0 * cexY4 b d t 1 - 2 * d * cexY1 t 1 *
      cexY3 b d t 1 * cexY4 b d t 0 - 2 * d * cexY2 t 0 * cexY2 t 1 * cexY4 b d t 1 - d * cexY2 t 0
      * cexY3 b d t 1 * cexY3 b d t 1 - d * cexY2 t 1 * cexY2 t 1 * cexY4 b d t 0 - 2 * d * cexY2 t
      1 * cexY3 b d t 0 * cexY3 b d t 1 + 2 * cexY1 t 0 * cexY7 b d t 0 + 2 * cexY2 t 0 * cexY6 b d
      t 0 + 2 * cexY3 b d t 0 * cexY5 b d t 0 + cexY4 b d t 0 * cexY4 b d t 0 - cexY7 b d t 1]
  | _ => fun _ => 0

/-- The residual of the truncated orbit, divided by `ε⁹`. -/
private def cexRes (b d ε t : ℝ) : ℝ :=
  -ε ^ (15 : ℕ) * b * (cexY8 b d t 0) ^ (3 : ℕ) + ε ^ (15 : ℕ) * d * cexY8 b d t 0 * (cexY8 b d t 1)
    ^ (2 : ℕ) - (3 : ℝ) * ε ^ (14 : ℕ) * b * cexY7 b d t 0 * (cexY8 b d t 0) ^ (2 : ℕ) + ε ^ (14 :
    ℕ) * d * cexY7 b d t 0 * (cexY8 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (14 : ℕ) * d * cexY7 b d t 1
    * cexY8 b d t 0 * cexY8 b d t 1 - (3 : ℝ) * ε ^ (13 : ℕ) * b * cexY6 b d t 0 * (cexY8 b d t 0) ^
    (2 : ℕ) - (3 : ℝ) * ε ^ (13 : ℕ) * b * (cexY7 b d t 0) ^ (2 : ℕ) * cexY8 b d t 0 + ε ^ (13 : ℕ)
    * d * cexY6 b d t 0 * (cexY8 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (13 : ℕ) * d * cexY6 b d t 1 *
    cexY8 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (13 : ℕ) * d * cexY7 b d t 0 * cexY7 b d t 1 *
    cexY8 b d t 1 + ε ^ (13 : ℕ) * d * (cexY7 b d t 1) ^ (2 : ℕ) * cexY8 b d t 0 - (3 : ℝ) * ε ^ (12
    : ℕ) * b * cexY5 b d t 0 * (cexY8 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (12 : ℕ) * b * cexY6 b d t
    0 * cexY7 b d t 0 * cexY8 b d t 0 - ε ^ (12 : ℕ) * b * (cexY7 b d t 0) ^ (3 : ℕ) + ε ^ (12 : ℕ)
    * d * cexY5 b d t 0 * (cexY8 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (12 : ℕ) * d * cexY5 b d t 1 *
    cexY8 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (12 : ℕ) * d * cexY6 b d t 0 * cexY7 b d t 1 *
    cexY8 b d t 1 + (2 : ℝ) * ε ^ (12 : ℕ) * d * cexY6 b d t 1 * cexY7 b d t 0 * cexY8 b d t 1 + (2
    : ℝ) * ε ^ (12 : ℕ) * d * cexY6 b d t 1 * cexY7 b d t 1 * cexY8 b d t 0 + ε ^ (12 : ℕ) * d *
    cexY7 b d t 0 * (cexY7 b d t 1) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (11 : ℕ) * b * cexY4 b d t 0 * (cexY8
    b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (11 : ℕ) * b * cexY5 b d t 0 * cexY7 b d t 0 * cexY8 b d t 0
    - (3 : ℝ) * ε ^ (11 : ℕ) * b * (cexY6 b d t 0) ^ (2 : ℕ) * cexY8 b d t 0 - (3 : ℝ) * ε ^ (11 :
    ℕ) * b * cexY6 b d t 0 * (cexY7 b d t 0) ^ (2 : ℕ) + ε ^ (11 : ℕ) * d * cexY4 b d t 0 * (cexY8 b
    d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (11 : ℕ) * d * cexY4 b d t 1 * cexY8 b d t 0 * cexY8 b d t 1 +
    (2 : ℝ) * ε ^ (11 : ℕ) * d * cexY5 b d t 0 * cexY7 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (11 :
    ℕ) * d * cexY5 b d t 1 * cexY7 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (11 : ℕ) * d * cexY5 b d
    t 1 * cexY7 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (11 : ℕ) * d * cexY6 b d t 0 * cexY6 b d t 1
    * cexY8 b d t 1 + ε ^ (11 : ℕ) * d * cexY6 b d t 0 * (cexY7 b d t 1) ^ (2 : ℕ) + ε ^ (11 : ℕ) *
    d * (cexY6 b d t 1) ^ (2 : ℕ) * cexY8 b d t 0 + (2 : ℝ) * ε ^ (11 : ℕ) * d * cexY6 b d t 1 *
    cexY7 b d t 0 * cexY7 b d t 1 - (3 : ℝ) * ε ^ (10 : ℕ) * b * cexY3 b d t 0 * (cexY8 b d t 0) ^
    (2 : ℕ) - (6 : ℝ) * ε ^ (10 : ℕ) * b * cexY4 b d t 0 * cexY7 b d t 0 * cexY8 b d t 0 - (6 : ℝ) *
    ε ^ (10 : ℕ) * b * cexY5 b d t 0 * cexY6 b d t 0 * cexY8 b d t 0 - (3 : ℝ) * ε ^ (10 : ℕ) * b *
    cexY5 b d t 0 * (cexY7 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (10 : ℕ) * b * (cexY6 b d t 0) ^ (2 :
    ℕ) * cexY7 b d t 0 + ε ^ (10 : ℕ) * d * cexY3 b d t 0 * (cexY8 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε
    ^ (10 : ℕ) * d * cexY3 b d t 1 * cexY8 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (10 : ℕ) * d *
    cexY4 b d t 0 * cexY7 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY4 b d t 1 *
    cexY7 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY4 b d t 1 * cexY7 b d t 1 *
    cexY8 b d t 0 + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY5 b d t 0 * cexY6 b d t 1 * cexY8 b d t 1 + ε ^
    (10 : ℕ) * d * cexY5 b d t 0 * (cexY7 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY5 b
    d t 1 * cexY6 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY5 b d t 1 * cexY6 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY5 b d t 1 * cexY7 b d t 0 * cexY7 b d t 1 +
    (2 : ℝ) * ε ^ (10 : ℕ) * d * cexY6 b d t 0 * cexY6 b d t 1 * cexY7 b d t 1 + ε ^ (10 : ℕ) * d *
    (cexY6 b d t 1) ^ (2 : ℕ) * cexY7 b d t 0 - (3 : ℝ) * ε ^ (9 : ℕ) * b * cexY2 t 0 * (cexY8 b d t
    0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (9 : ℕ) * b * cexY3 b d t 0 * cexY7 b d t 0 * cexY8 b d t 0 - (6 :
    ℝ) * ε ^ (9 : ℕ) * b * cexY4 b d t 0 * cexY6 b d t 0 * cexY8 b d t 0 - (3 : ℝ) * ε ^ (9 : ℕ) * b
    * cexY4 b d t 0 * (cexY7 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (9 : ℕ) * b * (cexY5 b d t 0) ^ (2 :
    ℕ) * cexY8 b d t 0 - (6 : ℝ) * ε ^ (9 : ℕ) * b * cexY5 b d t 0 * cexY6 b d t 0 * cexY7 b d t 0 -
    ε ^ (9 : ℕ) * b * (cexY6 b d t 0) ^ (3 : ℕ) + ε ^ (9 : ℕ) * d * cexY2 t 0 * (cexY8 b d t 1) ^ (2
    : ℕ) + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY2 t 1 * cexY8 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (9
    : ℕ) * d * cexY3 b d t 0 * cexY7 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY3 b d
    t 1 * cexY7 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY3 b d t 1 * cexY7 b d t 1
    * cexY8 b d t 0 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY4 b d t 0 * cexY6 b d t 1 * cexY8 b d t 1 + ε
    ^ (9 : ℕ) * d * cexY4 b d t 0 * (cexY7 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY4 b
    d t 1 * cexY6 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY4 b d t 1 * cexY6 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY4 b d t 1 * cexY7 b d t 0 * cexY7 b d t 1 +
    (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY5 b d t 0 * cexY5 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (9 :
    ℕ) * d * cexY5 b d t 0 * cexY6 b d t 1 * cexY7 b d t 1 + ε ^ (9 : ℕ) * d * (cexY5 b d t 1) ^ (2
    : ℕ) * cexY8 b d t 0 + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY5 b d t 1 * cexY6 b d t 0 * cexY7 b d t 1
    + (2 : ℝ) * ε ^ (9 : ℕ) * d * cexY5 b d t 1 * cexY6 b d t 1 * cexY7 b d t 0 + ε ^ (9 : ℕ) * d *
    cexY6 b d t 0 * (cexY6 b d t 1) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (8 : ℕ) * b * cexY1 t 0 * (cexY8 b d t
    0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (8 : ℕ) * b * cexY2 t 0 * cexY7 b d t 0 * cexY8 b d t 0 - (6 : ℝ) *
    ε ^ (8 : ℕ) * b * cexY3 b d t 0 * cexY6 b d t 0 * cexY8 b d t 0 - (3 : ℝ) * ε ^ (8 : ℕ) * b *
    cexY3 b d t 0 * (cexY7 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (8 : ℕ) * b * cexY4 b d t 0 * cexY5 b
    d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (8 : ℕ) * b * cexY4 b d t 0 * cexY6 b d t 0 * cexY7 b d t
    0 - (3 : ℝ) * ε ^ (8 : ℕ) * b * (cexY5 b d t 0) ^ (2 : ℕ) * cexY7 b d t 0 - (3 : ℝ) * ε ^ (8 :
    ℕ) * b * cexY5 b d t 0 * (cexY6 b d t 0) ^ (2 : ℕ) + ε ^ (8 : ℕ) * d * cexY1 t 0 * (cexY8 b d t
    1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY1 t 1 * cexY8 b d t 0 * cexY8 b d t 1 + (2 : ℝ) *
    ε ^ (8 : ℕ) * d * cexY2 t 0 * cexY7 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY2
    t 1 * cexY7 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY2 t 1 * cexY7 b d t 1 *
    cexY8 b d t 0 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY3 b d t 0 * cexY6 b d t 1 * cexY8 b d t 1 + ε ^
    (8 : ℕ) * d * cexY3 b d t 0 * (cexY7 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY3 b d
    t 1 * cexY6 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY3 b d t 1 * cexY6 b d t 1
    * cexY8 b d t 0 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY3 b d t 1 * cexY7 b d t 0 * cexY7 b d t 1 + (2
    : ℝ) * ε ^ (8 : ℕ) * d * cexY4 b d t 0 * cexY5 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) *
    d * cexY4 b d t 0 * cexY6 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY4 b d t 1 *
    cexY5 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY4 b d t 1 * cexY5 b d t 1 *
    cexY8 b d t 0 + (2 : ℝ) * ε ^ (8 : ℕ) * d * cexY4 b d t 1 * cexY6 b d t 0 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (8 : ℕ) * d * cexY4 b d t 1 * cexY6 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (8 : ℕ) * d
    * cexY5 b d t 0 * cexY5 b d t 1 * cexY7 b d t 1 + ε ^ (8 : ℕ) * d * cexY5 b d t 0 * (cexY6 b d t
    1) ^ (2 : ℕ) + ε ^ (8 : ℕ) * d * (cexY5 b d t 1) ^ (2 : ℕ) * cexY7 b d t 0 + (2 : ℝ) * ε ^ (8 :
    ℕ) * d * cexY5 b d t 1 * cexY6 b d t 0 * cexY6 b d t 1 - (6 : ℝ) * ε ^ (7 : ℕ) * b * cexY1 t 0 *
    cexY7 b d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (7 : ℕ) * b * cexY2 t 0 * cexY6 b d t 0 * cexY8 b
    d t 0 - (3 : ℝ) * ε ^ (7 : ℕ) * b * cexY2 t 0 * (cexY7 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (7 :
    ℕ) * b * cexY3 b d t 0 * cexY5 b d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (7 : ℕ) * b * cexY3 b d t
    0 * cexY6 b d t 0 * cexY7 b d t 0 - (3 : ℝ) * ε ^ (7 : ℕ) * b * (cexY4 b d t 0) ^ (2 : ℕ) *
    cexY8 b d t 0 - (6 : ℝ) * ε ^ (7 : ℕ) * b * cexY4 b d t 0 * cexY5 b d t 0 * cexY7 b d t 0 - (3 :
    ℝ) * ε ^ (7 : ℕ) * b * cexY4 b d t 0 * (cexY6 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (7 : ℕ) * b *
    (cexY5 b d t 0) ^ (2 : ℕ) * cexY6 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY1 t 0 * cexY7 b d t
    1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY1 t 1 * cexY7 b d t 0 * cexY8 b d t 1 + (2 :
    ℝ) * ε ^ (7 : ℕ) * d * cexY1 t 1 * cexY7 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d *
    cexY2 t 0 * cexY6 b d t 1 * cexY8 b d t 1 + ε ^ (7 : ℕ) * d * cexY2 t 0 * (cexY7 b d t 1) ^ (2 :
    ℕ) + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY2 t 1 * cexY6 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (7 :
    ℕ) * d * cexY2 t 1 * cexY6 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY2 t 1 *
    cexY7 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY3 b d t 0 * cexY5 b d t 1 *
    cexY8 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY3 b d t 0 * cexY6 b d t 1 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (7 : ℕ) * d * cexY3 b d t 1 * cexY5 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d
    * cexY3 b d t 1 * cexY5 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY3 b d t 1 *
    cexY6 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY3 b d t 1 * cexY6 b d t 1 *
    cexY7 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY4 b d t 0 * cexY4 b d t 1 * cexY8 b d t 1 + (2 :
    ℝ) * ε ^ (7 : ℕ) * d * cexY4 b d t 0 * cexY5 b d t 1 * cexY7 b d t 1 + ε ^ (7 : ℕ) * d * cexY4 b
    d t 0 * (cexY6 b d t 1) ^ (2 : ℕ) + ε ^ (7 : ℕ) * d * (cexY4 b d t 1) ^ (2 : ℕ) * cexY8 b d t 0
    + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY4 b d t 1 * cexY5 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (7 :
    ℕ) * d * cexY4 b d t 1 * cexY5 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY4 b d t
    1 * cexY6 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (7 : ℕ) * d * cexY5 b d t 0 * cexY5 b d t 1 *
    cexY6 b d t 1 + ε ^ (7 : ℕ) * d * (cexY5 b d t 1) ^ (2 : ℕ) * cexY6 b d t 0 - ε ^ (7 : ℕ) *
    (cexY8 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY1 t 0 * cexY6 b d t 0 * cexY8 b d t
    0 - (3 : ℝ) * ε ^ (6 : ℕ) * b * cexY1 t 0 * (cexY7 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (6 : ℕ) *
    b * cexY2 t 0 * cexY5 b d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY2 t 0 * cexY6 b
    d t 0 * cexY7 b d t 0 - (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY3 b d t 0 * cexY4 b d t 0 * cexY8 b d t
    0 - (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY3 b d t 0 * cexY5 b d t 0 * cexY7 b d t 0 - (3 : ℝ) * ε ^ (6
    : ℕ) * b * cexY3 b d t 0 * (cexY6 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (6 : ℕ) * b * (cexY4 b d t
    0) ^ (2 : ℕ) * cexY7 b d t 0 - (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY4 b d t 0 * cexY5 b d t 0 * cexY6
    b d t 0 - ε ^ (6 : ℕ) * b * (cexY5 b d t 0) ^ (3 : ℕ) + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY1 t 0 *
    cexY6 b d t 1 * cexY8 b d t 1 + ε ^ (6 : ℕ) * d * cexY1 t 0 * (cexY7 b d t 1) ^ (2 : ℕ) + (2 :
    ℝ) * ε ^ (6 : ℕ) * d * cexY1 t 1 * cexY6 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d *
    cexY1 t 1 * cexY6 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY1 t 1 * cexY7 b d t
    0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY2 t 0 * cexY5 b d t 1 * cexY8 b d t 1 + (2 :
    ℝ) * ε ^ (6 : ℕ) * d * cexY2 t 0 * cexY6 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d *
    cexY2 t 1 * cexY5 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY2 t 1 * cexY5 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY2 t 1 * cexY6 b d t 0 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (6 : ℕ) * d * cexY2 t 1 * cexY6 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d *
    cexY3 b d t 0 * cexY4 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY3 b d t 0 *
    cexY5 b d t 1 * cexY7 b d t 1 + ε ^ (6 : ℕ) * d * cexY3 b d t 0 * (cexY6 b d t 1) ^ (2 : ℕ) + (2
    : ℝ) * ε ^ (6 : ℕ) * d * cexY3 b d t 1 * cexY4 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) *
    d * cexY3 b d t 1 * cexY4 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY3 b d t 1 *
    cexY5 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY3 b d t 1 * cexY5 b d t 1 *
    cexY7 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY3 b d t 1 * cexY6 b d t 0 * cexY6 b d t 1 + (2 :
    ℝ) * ε ^ (6 : ℕ) * d * cexY4 b d t 0 * cexY4 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (6 : ℕ) * d
    * cexY4 b d t 0 * cexY5 b d t 1 * cexY6 b d t 1 + ε ^ (6 : ℕ) * d * (cexY4 b d t 1) ^ (2 : ℕ) *
    cexY7 b d t 0 + (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY4 b d t 1 * cexY5 b d t 0 * cexY6 b d t 1 + (2 :
    ℝ) * ε ^ (6 : ℕ) * d * cexY4 b d t 1 * cexY5 b d t 1 * cexY6 b d t 0 + ε ^ (6 : ℕ) * d * cexY5 b
    d t 0 * (cexY5 b d t 1) ^ (2 : ℕ) - (2 : ℝ) * ε ^ (6 : ℕ) * cexY7 b d t 0 * cexY8 b d t 0 - (6 :
    ℝ) * ε ^ (5 : ℕ) * b * cexY1 t 0 * cexY5 b d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (5 : ℕ) * b *
    cexY1 t 0 * cexY6 b d t 0 * cexY7 b d t 0 - (6 : ℝ) * ε ^ (5 : ℕ) * b * cexY2 t 0 * cexY4 b d t
    0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (5 : ℕ) * b * cexY2 t 0 * cexY5 b d t 0 * cexY7 b d t 0 - (3 :
    ℝ) * ε ^ (5 : ℕ) * b * cexY2 t 0 * (cexY6 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (5 : ℕ) * b *
    (cexY3 b d t 0) ^ (2 : ℕ) * cexY8 b d t 0 - (6 : ℝ) * ε ^ (5 : ℕ) * b * cexY3 b d t 0 * cexY4 b
    d t 0 * cexY7 b d t 0 - (6 : ℝ) * ε ^ (5 : ℕ) * b * cexY3 b d t 0 * cexY5 b d t 0 * cexY6 b d t
    0 - (3 : ℝ) * ε ^ (5 : ℕ) * b * (cexY4 b d t 0) ^ (2 : ℕ) * cexY6 b d t 0 - (3 : ℝ) * ε ^ (5 :
    ℕ) * b * cexY4 b d t 0 * (cexY5 b d t 0) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY1 t 0 *
    cexY5 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY1 t 0 * cexY6 b d t 1 * cexY7 b
    d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY1 t 1 * cexY5 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (5
    : ℕ) * d * cexY1 t 1 * cexY5 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY1 t 1 *
    cexY6 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY1 t 1 * cexY6 b d t 1 * cexY7 b
    d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY2 t 0 * cexY4 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (5
    : ℕ) * d * cexY2 t 0 * cexY5 b d t 1 * cexY7 b d t 1 + ε ^ (5 : ℕ) * d * cexY2 t 0 * (cexY6 b d
    t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY2 t 1 * cexY4 b d t 0 * cexY8 b d t 1 + (2 : ℝ)
    * ε ^ (5 : ℕ) * d * cexY2 t 1 * cexY4 b d t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d *
    cexY2 t 1 * cexY5 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY2 t 1 * cexY5 b d t
    1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY2 t 1 * cexY6 b d t 0 * cexY6 b d t 1 + (2 :
    ℝ) * ε ^ (5 : ℕ) * d * cexY3 b d t 0 * cexY3 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d
    * cexY3 b d t 0 * cexY4 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY3 b d t 0 *
    cexY5 b d t 1 * cexY6 b d t 1 + ε ^ (5 : ℕ) * d * (cexY3 b d t 1) ^ (2 : ℕ) * cexY8 b d t 0 + (2
    : ℝ) * ε ^ (5 : ℕ) * d * cexY3 b d t 1 * cexY4 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) *
    d * cexY3 b d t 1 * cexY4 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY3 b d t 1 *
    cexY5 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY3 b d t 1 * cexY5 b d t 1 *
    cexY6 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY4 b d t 0 * cexY4 b d t 1 * cexY6 b d t 1 + ε ^
    (5 : ℕ) * d * cexY4 b d t 0 * (cexY5 b d t 1) ^ (2 : ℕ) + ε ^ (5 : ℕ) * d * (cexY4 b d t 1) ^ (2
    : ℕ) * cexY6 b d t 0 + (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY4 b d t 1 * cexY5 b d t 0 * cexY5 b d t 1
    - (2 : ℝ) * ε ^ (5 : ℕ) * cexY6 b d t 0 * cexY8 b d t 0 - ε ^ (5 : ℕ) * (cexY7 b d t 0) ^ (2 :
    ℕ) - (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY1 t 0 * cexY4 b d t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (4 :
    ℕ) * b * cexY1 t 0 * cexY5 b d t 0 * cexY7 b d t 0 - (3 : ℝ) * ε ^ (4 : ℕ) * b * cexY1 t 0 *
    (cexY6 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY2 t 0 * cexY3 b d t 0 * cexY8 b d t
    0 - (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY2 t 0 * cexY4 b d t 0 * cexY7 b d t 0 - (6 : ℝ) * ε ^ (4 :
    ℕ) * b * cexY2 t 0 * cexY5 b d t 0 * cexY6 b d t 0 - (3 : ℝ) * ε ^ (4 : ℕ) * b * (cexY3 b d t 0)
    ^ (2 : ℕ) * cexY7 b d t 0 - (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY3 b d t 0 * cexY4 b d t 0 * cexY6 b
    d t 0 - (3 : ℝ) * ε ^ (4 : ℕ) * b * cexY3 b d t 0 * (cexY5 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (4
    : ℕ) * b * (cexY4 b d t 0) ^ (2 : ℕ) * cexY5 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY1 t 0 *
    cexY4 b d t 1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY1 t 0 * cexY5 b d t 1 * cexY7 b
    d t 1 + ε ^ (4 : ℕ) * d * cexY1 t 0 * (cexY6 b d t 1) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (4 : ℕ) * d *
    cexY1 t 1 * cexY4 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY1 t 1 * cexY4 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY1 t 1 * cexY5 b d t 0 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (4 : ℕ) * d * cexY1 t 1 * cexY5 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d *
    cexY1 t 1 * cexY6 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 0 * cexY3 b d t
    1 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 0 * cexY4 b d t 1 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 0 * cexY5 b d t 1 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d *
    cexY2 t 1 * cexY3 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 1 * cexY3 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 1 * cexY4 b d t 0 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 1 * cexY4 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d *
    cexY2 t 1 * cexY5 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY2 t 1 * cexY5 b d t
    1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY3 b d t 0 * cexY3 b d t 1 * cexY7 b d t 1 +
    (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY3 b d t 0 * cexY4 b d t 1 * cexY6 b d t 1 + ε ^ (4 : ℕ) * d *
    cexY3 b d t 0 * (cexY5 b d t 1) ^ (2 : ℕ) + ε ^ (4 : ℕ) * d * (cexY3 b d t 1) ^ (2 : ℕ) * cexY7
    b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY3 b d t 1 * cexY4 b d t 0 * cexY6 b d t 1 + (2 : ℝ) *
    ε ^ (4 : ℕ) * d * cexY3 b d t 1 * cexY4 b d t 1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (4 : ℕ) * d *
    cexY3 b d t 1 * cexY5 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY4 b d t 0 *
    cexY4 b d t 1 * cexY5 b d t 1 + ε ^ (4 : ℕ) * d * (cexY4 b d t 1) ^ (2 : ℕ) * cexY5 b d t 0 - (2
    : ℝ) * ε ^ (4 : ℕ) * cexY5 b d t 0 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (4 : ℕ) * cexY6 b d t 0 *
    cexY7 b d t 0 - (6 : ℝ) * ε ^ (3 : ℕ) * b * cexY1 t 0 * cexY3 b d t 0 * cexY8 b d t 0 - (6 : ℝ)
    * ε ^ (3 : ℕ) * b * cexY1 t 0 * cexY4 b d t 0 * cexY7 b d t 0 - (6 : ℝ) * ε ^ (3 : ℕ) * b *
    cexY1 t 0 * cexY5 b d t 0 * cexY6 b d t 0 - (3 : ℝ) * ε ^ (3 : ℕ) * b * (cexY2 t 0) ^ (2 : ℕ) *
    cexY8 b d t 0 - (6 : ℝ) * ε ^ (3 : ℕ) * b * cexY2 t 0 * cexY3 b d t 0 * cexY7 b d t 0 - (6 : ℝ)
    * ε ^ (3 : ℕ) * b * cexY2 t 0 * cexY4 b d t 0 * cexY6 b d t 0 - (3 : ℝ) * ε ^ (3 : ℕ) * b *
    cexY2 t 0 * (cexY5 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (3 : ℕ) * b * (cexY3 b d t 0) ^ (2 : ℕ) *
    cexY6 b d t 0 - (6 : ℝ) * ε ^ (3 : ℕ) * b * cexY3 b d t 0 * cexY4 b d t 0 * cexY5 b d t 0 - ε ^
    (3 : ℕ) * b * (cexY4 b d t 0) ^ (3 : ℕ) + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 0 * cexY3 b d t 1
    * cexY8 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 0 * cexY4 b d t 1 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 0 * cexY5 b d t 1 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY1 t 1 * cexY3 b d t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 1 * cexY3 b d t
    1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 1 * cexY4 b d t 0 * cexY7 b d t 1 + (2 :
    ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 1 * cexY4 b d t 1 * cexY7 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY1 t 1 * cexY5 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY1 t 1 * cexY5 b d t
    1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY2 t 0 * cexY2 t 1 * cexY8 b d t 1 + (2 : ℝ)
    * ε ^ (3 : ℕ) * d * cexY2 t 0 * cexY3 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY2 t 0 * cexY4 b d t 1 * cexY6 b d t 1 + ε ^ (3 : ℕ) * d * cexY2 t 0 * (cexY5 b d t 1) ^ (2 :
    ℕ) + ε ^ (3 : ℕ) * d * (cexY2 t 1) ^ (2 : ℕ) * cexY8 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY2
    t 1 * cexY3 b d t 0 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY2 t 1 * cexY3 b d t 1 *
    cexY7 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY2 t 1 * cexY4 b d t 0 * cexY6 b d t 1 + (2 : ℝ)
    * ε ^ (3 : ℕ) * d * cexY2 t 1 * cexY4 b d t 1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY2 t 1 * cexY5 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY3 b d t 0 * cexY3 b
    d t 1 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY3 b d t 0 * cexY4 b d t 1 * cexY5 b d t
    1 + ε ^ (3 : ℕ) * d * (cexY3 b d t 1) ^ (2 : ℕ) * cexY6 b d t 0 + (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY3 b d t 1 * cexY4 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY3 b d t 1 *
    cexY4 b d t 1 * cexY5 b d t 0 + ε ^ (3 : ℕ) * d * cexY4 b d t 0 * (cexY4 b d t 1) ^ (2 : ℕ) - (2
    : ℝ) * ε ^ (3 : ℕ) * cexY4 b d t 0 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (3 : ℕ) * cexY5 b d t 0 *
    cexY7 b d t 0 - ε ^ (3 : ℕ) * (cexY6 b d t 0) ^ (2 : ℕ) - (6 : ℝ) * ε ^ (2 : ℕ) * b * cexY1 t 0
    * cexY2 t 0 * cexY8 b d t 0 - (6 : ℝ) * ε ^ (2 : ℕ) * b * cexY1 t 0 * cexY3 b d t 0 * cexY7 b d
    t 0 - (6 : ℝ) * ε ^ (2 : ℕ) * b * cexY1 t 0 * cexY4 b d t 0 * cexY6 b d t 0 - (3 : ℝ) * ε ^ (2 :
    ℕ) * b * cexY1 t 0 * (cexY5 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * ε ^ (2 : ℕ) * b * (cexY2 t 0) ^ (2 :
    ℕ) * cexY7 b d t 0 - (6 : ℝ) * ε ^ (2 : ℕ) * b * cexY2 t 0 * cexY3 b d t 0 * cexY6 b d t 0 - (6
    : ℝ) * ε ^ (2 : ℕ) * b * cexY2 t 0 * cexY4 b d t 0 * cexY5 b d t 0 - (3 : ℝ) * ε ^ (2 : ℕ) * b *
    (cexY3 b d t 0) ^ (2 : ℕ) * cexY5 b d t 0 - (3 : ℝ) * ε ^ (2 : ℕ) * b * cexY3 b d t 0 * (cexY4 b
    d t 0) ^ (2 : ℕ) + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1 t 0 * cexY2 t 1 * cexY8 b d t 1 + (2 : ℝ) *
    ε ^ (2 : ℕ) * d * cexY1 t 0 * cexY3 b d t 1 * cexY7 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1
    t 0 * cexY4 b d t 1 * cexY6 b d t 1 + ε ^ (2 : ℕ) * d * cexY1 t 0 * (cexY5 b d t 1) ^ (2 : ℕ) +
    (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1 t 1 * cexY2 t 0 * cexY8 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d *
    cexY1 t 1 * cexY2 t 1 * cexY8 b d t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1 t 1 * cexY3 b d t 0 *
    cexY7 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1 t 1 * cexY3 b d t 1 * cexY7 b d t 0 + (2 : ℝ)
    * ε ^ (2 : ℕ) * d * cexY1 t 1 * cexY4 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d *
    cexY1 t 1 * cexY4 b d t 1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY1 t 1 * cexY5 b d t
    0 * cexY5 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY2 t 0 * cexY2 t 1 * cexY7 b d t 1 + (2 : ℝ)
    * ε ^ (2 : ℕ) * d * cexY2 t 0 * cexY3 b d t 1 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d *
    cexY2 t 0 * cexY4 b d t 1 * cexY5 b d t 1 + ε ^ (2 : ℕ) * d * (cexY2 t 1) ^ (2 : ℕ) * cexY7 b d
    t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY2 t 1 * cexY3 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε ^ (2 :
    ℕ) * d * cexY2 t 1 * cexY3 b d t 1 * cexY6 b d t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY2 t 1 *
    cexY4 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY2 t 1 * cexY4 b d t 1 * cexY5 b
    d t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY3 b d t 0 * cexY3 b d t 1 * cexY5 b d t 1 + ε ^ (2 : ℕ)
    * d * cexY3 b d t 0 * (cexY4 b d t 1) ^ (2 : ℕ) + ε ^ (2 : ℕ) * d * (cexY3 b d t 1) ^ (2 : ℕ) *
    cexY5 b d t 0 + (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY3 b d t 1 * cexY4 b d t 0 * cexY4 b d t 1 - (2 :
    ℝ) * ε ^ (2 : ℕ) * cexY3 b d t 0 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (2 : ℕ) * cexY4 b d t 0 * cexY7
    b d t 0 - (2 : ℝ) * ε ^ (2 : ℕ) * cexY5 b d t 0 * cexY6 b d t 0 - (3 : ℝ) * ε * b * (cexY1 t 0)
    ^ (2 : ℕ) * cexY8 b d t 0 - (6 : ℝ) * ε * b * cexY1 t 0 * cexY2 t 0 * cexY7 b d t 0 - (6 : ℝ) *
    ε * b * cexY1 t 0 * cexY3 b d t 0 * cexY6 b d t 0 - (6 : ℝ) * ε * b * cexY1 t 0 * cexY4 b d t 0
    * cexY5 b d t 0 - (3 : ℝ) * ε * b * (cexY2 t 0) ^ (2 : ℕ) * cexY6 b d t 0 - (6 : ℝ) * ε * b *
    cexY2 t 0 * cexY3 b d t 0 * cexY5 b d t 0 - (3 : ℝ) * ε * b * cexY2 t 0 * (cexY4 b d t 0) ^ (2 :
    ℕ) - (3 : ℝ) * ε * b * (cexY3 b d t 0) ^ (2 : ℕ) * cexY4 b d t 0 + (2 : ℝ) * ε * d * cexY1 t 0 *
    cexY1 t 1 * cexY8 b d t 1 + (2 : ℝ) * ε * d * cexY1 t 0 * cexY2 t 1 * cexY7 b d t 1 + (2 : ℝ) *
    ε * d * cexY1 t 0 * cexY3 b d t 1 * cexY6 b d t 1 + (2 : ℝ) * ε * d * cexY1 t 0 * cexY4 b d t 1
    * cexY5 b d t 1 + ε * d * (cexY1 t 1) ^ (2 : ℕ) * cexY8 b d t 0 + (2 : ℝ) * ε * d * cexY1 t 1 *
    cexY2 t 0 * cexY7 b d t 1 + (2 : ℝ) * ε * d * cexY1 t 1 * cexY2 t 1 * cexY7 b d t 0 + (2 : ℝ) *
    ε * d * cexY1 t 1 * cexY3 b d t 0 * cexY6 b d t 1 + (2 : ℝ) * ε * d * cexY1 t 1 * cexY3 b d t 1
    * cexY6 b d t 0 + (2 : ℝ) * ε * d * cexY1 t 1 * cexY4 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε * d
    * cexY1 t 1 * cexY4 b d t 1 * cexY5 b d t 0 + (2 : ℝ) * ε * d * cexY2 t 0 * cexY2 t 1 * cexY6 b
    d t 1 + (2 : ℝ) * ε * d * cexY2 t 0 * cexY3 b d t 1 * cexY5 b d t 1 + ε * d * cexY2 t 0 * (cexY4
    b d t 1) ^ (2 : ℕ) + ε * d * (cexY2 t 1) ^ (2 : ℕ) * cexY6 b d t 0 + (2 : ℝ) * ε * d * cexY2 t 1
    * cexY3 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * ε * d * cexY2 t 1 * cexY3 b d t 1 * cexY5 b d t 0 +
    (2 : ℝ) * ε * d * cexY2 t 1 * cexY4 b d t 0 * cexY4 b d t 1 + (2 : ℝ) * ε * d * cexY3 b d t 0 *
    cexY3 b d t 1 * cexY4 b d t 1 + ε * d * (cexY3 b d t 1) ^ (2 : ℕ) * cexY4 b d t 0 - (2 : ℝ) * ε
    * cexY2 t 0 * cexY8 b d t 0 - (2 : ℝ) * ε * cexY3 b d t 0 * cexY7 b d t 0 - (2 : ℝ) * ε * cexY4
    b d t 0 * cexY6 b d t 0 - ε * (cexY5 b d t 0) ^ (2 : ℕ) - (3 : ℝ) * b * (cexY1 t 0) ^ (2 : ℕ) *
    cexY7 b d t 0 - (6 : ℝ) * b * cexY1 t 0 * cexY2 t 0 * cexY6 b d t 0 - (6 : ℝ) * b * cexY1 t 0 *
    cexY3 b d t 0 * cexY5 b d t 0 - (3 : ℝ) * b * cexY1 t 0 * (cexY4 b d t 0) ^ (2 : ℕ) - (3 : ℝ) *
    b * (cexY2 t 0) ^ (2 : ℕ) * cexY5 b d t 0 - (6 : ℝ) * b * cexY2 t 0 * cexY3 b d t 0 * cexY4 b d
    t 0 - b * (cexY3 b d t 0) ^ (3 : ℕ) + (2 : ℝ) * d * cexY1 t 0 * cexY1 t 1 * cexY7 b d t 1 + (2 :
    ℝ) * d * cexY1 t 0 * cexY2 t 1 * cexY6 b d t 1 + (2 : ℝ) * d * cexY1 t 0 * cexY3 b d t 1 * cexY5
    b d t 1 + d * cexY1 t 0 * (cexY4 b d t 1) ^ (2 : ℕ) + d * (cexY1 t 1) ^ (2 : ℕ) * cexY7 b d t 0
    + (2 : ℝ) * d * cexY1 t 1 * cexY2 t 0 * cexY6 b d t 1 + (2 : ℝ) * d * cexY1 t 1 * cexY2 t 1 *
    cexY6 b d t 0 + (2 : ℝ) * d * cexY1 t 1 * cexY3 b d t 0 * cexY5 b d t 1 + (2 : ℝ) * d * cexY1 t
    1 * cexY3 b d t 1 * cexY5 b d t 0 + (2 : ℝ) * d * cexY1 t 1 * cexY4 b d t 0 * cexY4 b d t 1 + (2
    : ℝ) * d * cexY2 t 0 * cexY2 t 1 * cexY5 b d t 1 + (2 : ℝ) * d * cexY2 t 0 * cexY3 b d t 1 *
    cexY4 b d t 1 + d * (cexY2 t 1) ^ (2 : ℕ) * cexY5 b d t 0 + (2 : ℝ) * d * cexY2 t 1 * cexY3 b d
    t 0 * cexY4 b d t 1 + (2 : ℝ) * d * cexY2 t 1 * cexY3 b d t 1 * cexY4 b d t 0 + d * cexY3 b d t
    0 * (cexY3 b d t 1) ^ (2 : ℕ) - (2 : ℝ) * cexY1 t 0 * cexY8 b d t 0 - (2 : ℝ) * cexY2 t 0 *
    cexY7 b d t 0 - (2 : ℝ) * cexY3 b d t 0 * cexY6 b d t 0 - (2 : ℝ) * cexY4 b d t 0 * cexY5 b d t
    0 + cexY8 b d t 1

/-- The entry `(1, 0)` of `cexN`. -/
private def cexNg (b d ε t : ℝ) : ℝ :=
  (3 : ℝ) * ε ^ (7 : ℕ) * b * (cexY8 b d t 0) ^ (2 : ℕ) - ε ^ (7 : ℕ) * d * (cexY8 b d t 1) ^ (2 :
    ℕ) + (6 : ℝ) * ε ^ (6 : ℕ) * b * cexY7 b d t 0 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (6 : ℕ) * d *
    cexY7 b d t 1 * cexY8 b d t 1 + (6 : ℝ) * ε ^ (5 : ℕ) * b * cexY6 b d t 0 * cexY8 b d t 0 + (3 :
    ℝ) * ε ^ (5 : ℕ) * b * (cexY7 b d t 0) ^ (2 : ℕ) - (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY6 b d t 1 *
    cexY8 b d t 1 - ε ^ (5 : ℕ) * d * (cexY7 b d t 1) ^ (2 : ℕ) + (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY5
    b d t 0 * cexY8 b d t 0 + (6 : ℝ) * ε ^ (4 : ℕ) * b * cexY6 b d t 0 * cexY7 b d t 0 - (2 : ℝ) *
    ε ^ (4 : ℕ) * d * cexY5 b d t 1 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY6 b d t 1 *
    cexY7 b d t 1 + (6 : ℝ) * ε ^ (3 : ℕ) * b * cexY4 b d t 0 * cexY8 b d t 0 + (6 : ℝ) * ε ^ (3 :
    ℕ) * b * cexY5 b d t 0 * cexY7 b d t 0 + (3 : ℝ) * ε ^ (3 : ℕ) * b * (cexY6 b d t 0) ^ (2 : ℕ) -
    (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY4 b d t 1 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY5 b
    d t 1 * cexY7 b d t 1 - ε ^ (3 : ℕ) * d * (cexY6 b d t 1) ^ (2 : ℕ) + (6 : ℝ) * ε ^ (2 : ℕ) * b
    * cexY3 b d t 0 * cexY8 b d t 0 + (6 : ℝ) * ε ^ (2 : ℕ) * b * cexY4 b d t 0 * cexY7 b d t 0 + (6
    : ℝ) * ε ^ (2 : ℕ) * b * cexY5 b d t 0 * cexY6 b d t 0 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY3 b d t
    1 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY4 b d t 1 * cexY7 b d t 1 - (2 : ℝ) * ε ^ (2
    : ℕ) * d * cexY5 b d t 1 * cexY6 b d t 1 + (6 : ℝ) * ε * b * cexY2 t 0 * cexY8 b d t 0 + (6 : ℝ)
    * ε * b * cexY3 b d t 0 * cexY7 b d t 0 + (6 : ℝ) * ε * b * cexY4 b d t 0 * cexY6 b d t 0 + (3 :
    ℝ) * ε * b * (cexY5 b d t 0) ^ (2 : ℕ) - (2 : ℝ) * ε * d * cexY2 t 1 * cexY8 b d t 1 - (2 : ℝ) *
    ε * d * cexY3 b d t 1 * cexY7 b d t 1 - (2 : ℝ) * ε * d * cexY4 b d t 1 * cexY6 b d t 1 - ε * d
    * (cexY5 b d t 1) ^ (2 : ℕ) + (6 : ℝ) * b * cexY1 t 0 * cexY8 b d t 0 + (6 : ℝ) * b * cexY2 t 0
    * cexY7 b d t 0 + (6 : ℝ) * b * cexY3 b d t 0 * cexY6 b d t 0 + (6 : ℝ) * b * cexY4 b d t 0 *
    cexY5 b d t 0 - (2 : ℝ) * d * cexY1 t 1 * cexY8 b d t 1 - (2 : ℝ) * d * cexY2 t 1 * cexY7 b d t
    1 - (2 : ℝ) * d * cexY3 b d t 1 * cexY6 b d t 1 - (2 : ℝ) * d * cexY4 b d t 1 * cexY5 b d t 1

/-- The entry `(1, 1)` of `cexN`. -/
private def cexNh (b d ε t : ℝ) : ℝ :=
  -(2 : ℝ) * ε ^ (7 : ℕ) * d * cexY8 b d t 0 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY7 b d
    t 0 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (6 : ℕ) * d * cexY7 b d t 1 * cexY8 b d t 0 - (2 : ℝ) * ε ^
    (5 : ℕ) * d * cexY6 b d t 0 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY6 b d t 1 * cexY8
    b d t 0 - (2 : ℝ) * ε ^ (5 : ℕ) * d * cexY7 b d t 0 * cexY7 b d t 1 - (2 : ℝ) * ε ^ (4 : ℕ) * d
    * cexY5 b d t 0 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY5 b d t 1 * cexY8 b d t 0 - (2
    : ℝ) * ε ^ (4 : ℕ) * d * cexY6 b d t 0 * cexY7 b d t 1 - (2 : ℝ) * ε ^ (4 : ℕ) * d * cexY6 b d t
    1 * cexY7 b d t 0 - (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY4 b d t 0 * cexY8 b d t 1 - (2 : ℝ) * ε ^ (3
    : ℕ) * d * cexY4 b d t 1 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY5 b d t 0 * cexY7 b d
    t 1 - (2 : ℝ) * ε ^ (3 : ℕ) * d * cexY5 b d t 1 * cexY7 b d t 0 - (2 : ℝ) * ε ^ (3 : ℕ) * d *
    cexY6 b d t 0 * cexY6 b d t 1 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY3 b d t 0 * cexY8 b d t 1 - (2 :
    ℝ) * ε ^ (2 : ℕ) * d * cexY3 b d t 1 * cexY8 b d t 0 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY4 b d t 0
    * cexY7 b d t 1 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY4 b d t 1 * cexY7 b d t 0 - (2 : ℝ) * ε ^ (2 :
    ℕ) * d * cexY5 b d t 0 * cexY6 b d t 1 - (2 : ℝ) * ε ^ (2 : ℕ) * d * cexY5 b d t 1 * cexY6 b d t
    0 - (2 : ℝ) * ε * d * cexY2 t 0 * cexY8 b d t 1 - (2 : ℝ) * ε * d * cexY2 t 1 * cexY8 b d t 0 -
    (2 : ℝ) * ε * d * cexY3 b d t 0 * cexY7 b d t 1 - (2 : ℝ) * ε * d * cexY3 b d t 1 * cexY7 b d t
    0 - (2 : ℝ) * ε * d * cexY4 b d t 0 * cexY6 b d t 1 - (2 : ℝ) * ε * d * cexY4 b d t 1 * cexY6 b
    d t 0 - (2 : ℝ) * ε * d * cexY5 b d t 0 * cexY5 b d t 1 - (2 : ℝ) * d * cexY1 t 0 * cexY8 b d t
    1 - (2 : ℝ) * d * cexY1 t 1 * cexY8 b d t 0 - (2 : ℝ) * d * cexY2 t 0 * cexY7 b d t 1 - (2 : ℝ)
    * d * cexY2 t 1 * cexY7 b d t 0 - (2 : ℝ) * d * cexY3 b d t 0 * cexY6 b d t 1 - (2 : ℝ) * d *
    cexY3 b d t 1 * cexY6 b d t 0 - (2 : ℝ) * d * cexY4 b d t 0 * cexY5 b d t 1 - (2 : ℝ) * d *
    cexY4 b d t 1 * cexY5 b d t 0

/-- The variational matrix along the truncated orbit minus the truncated series, divided by
`ε⁹`. -/
private def cexN (b d ε t : ℝ) : Matrix X₂ X₂ ℝ :=
  fromBlocks !![0, 0; cexNg b d ε t, cexNh b d ε t] 0 0 0

@[tmio T, powerlib_foundation] private theorem cexYk_deriv (b d : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (cexYk b d k) (cexYd b d k t) t := by
  match k with
  | 0 => exact hasDerivAt_const t _
  | 1 => exact (cex_responses b d).1 t
  | 2 => exact (cex_responses b d).2.1 t
  | 3 => exact (cex_responses b d).2.2 t
  | 4 => exact (cex_responses_high b d).1 t
  | 5 => exact (cex_responses_high b d).2.1 t
  | 6 => exact (cex_responses_high b d).2.2 t
  | 7 => exact (cex_responses_eighth b d).1 t
  | 8 => exact (cex_responses_eighth b d).2 t
  | k + 9 => exact hasDerivAt_const t _

@[tmio T, powerlib_foundation] private theorem cexYk_periodic (b d : ℝ) (k : ℕ) (t : ℝ) :
    cexYk b d k (t + Real.pi) = cexYk b d k t := by
  match k with
  | 0 => rfl
  | 1 => funext i; fin_cases i <;> simp [cexYk, cexY1, Real.cos_add_pi, Real.sin_add_pi]
  | 2 => funext i; fin_cases i <;> simp [cexYk, cexY2, Real.cos_add_pi, Real.sin_add_pi] <;> ring
  | 3 => funext i; fin_cases i <;> simp [cexYk, cexY3, Real.cos_add_pi, Real.sin_add_pi] <;> ring
  | 4 => exact (cex_periodic_high b d t).1
  | 5 => exact (cex_periodic_high b d t).2.1
  | 6 => exact (cex_periodic_high b d t).2.2
  | 7 => exact (cex_periodic_eighth b d t).1
  | 8 => exact (cex_periodic_eighth b d t).2
  | k + 9 => rfl

@[tmio T, powerlib_foundation] private theorem cexYk_cont (b d : ℝ) (k : ℕ) :
    Continuous (cexYk b d k) :=
  continuous_iff_continuousAt.2 fun t => (cexYk_deriv b d k t).continuousAt

set_option maxRecDepth 20000 in
@[tmio T, powerlib_foundation] private theorem cexRes_periodic (b d ε t : ℝ) :
    cexRes b d ε (t + Real.pi) = cexRes b d ε t := by
  have p := cexYk_periodic b d
  have p1 : ∀ t, cexY1 (t + Real.pi) = cexY1 t := p 1
  have p2 : ∀ t, cexY2 (t + Real.pi) = cexY2 t := p 2
  have p3 : ∀ t, cexY3 b d (t + Real.pi) = cexY3 b d t := p 3
  have p4 : ∀ t, cexY4 b d (t + Real.pi) = cexY4 b d t := p 4
  have p5 : ∀ t, cexY5 b d (t + Real.pi) = cexY5 b d t := p 5
  have p6 : ∀ t, cexY6 b d (t + Real.pi) = cexY6 b d t := p 6
  have p7 : ∀ t, cexY7 b d (t + Real.pi) = cexY7 b d t := p 7
  have p8 : ∀ t, cexY8 b d (t + Real.pi) = cexY8 b d t := p 8
  unfold cexRes
  rw [p1, p2, p3, p4, p5, p6, p7, p8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The truncated orbit solves the forced system up to the residual `ε⁹ (0, P)`. -/
@[tmio T, powerlib_foundation] private theorem ya_deriv (b d ε t : ℝ) :
    HasDerivAt (cexYa b d ε) (cexField b d (cexYa b d ε t, ε * (3 * Real.cos (2 * t))) +
      ε • (cexA0' *ᵥ cexYa b d ε t) + ε ^ 9 • lift2 ![0, cexRes b d ε t]) t := by
  have hs : HasDerivAt (fun t => ∑ k ∈ Finset.range 9, ε ^ k • cexYk b d k t)
      (∑ k ∈ Finset.range 9, ε ^ k • cexYd b d k t) t :=
    HasDerivAt.fun_sum fun k _ => (cexYk_deriv b d k t).const_smul (ε ^ k)
  have hl : HasDerivAt (cexYa b d ε) (lift2 (∑ k ∈ Finset.range 9, ε ^ k • cexYd b d k t)) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    rcases i with i | i
    · exact hasDerivAt_pi.1 hs i
    · exact i.elim
  refine hl.congr_deriv ?_
  funext i
  rcases i with i | i
  · fin_cases i
    · simp [cexYa, lift2, cexYd, cexYk, Finset.sum_range_succ, cexField_apply, cexA0', fromBlocks,
        complexSymm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    · simp [cexYa, lift2, cexYd, cexYk, Finset.sum_range_succ, cexField_apply, cexA0', fromBlocks,
        complexSymm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      unfold cexRes
      ring
  · exact i.elim

set_option maxHeartbeats 4000000 in
/-- The variational matrix along the truncated orbit is the truncated series up to `ε⁹ N`. -/
@[tmio T, powerlib_foundation] private theorem jac_diff (b d ε t : ℝ) :
    matX (cexField b d) (cexYa b d ε t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' -
      physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c
        (fun ε t => ∑ n ∈ Finset.range 7, ε ^ n • cexS b d n t) 2 ε t = ε ^ 9 • cexN b d ε t := by
  have h1 := cexY1_zero t
  rw [matX_cexField]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [physJ, TwoToOne.modReal, NormalForm.pumpRe, cexA1c, cexA0', cexS, cexN, cexNg, cexNh,
        cexYa, lift2, cexYk, Finset.sum_range_succ, fromBlocks, complexSymm]
    · linear_combination (2 * ε) * h1
    · ring
  all_goals first | exact i.elim | exact j.elim

set_option maxHeartbeats 4000000 in
/-- **The variational matrix of the two-state family to order `ε⁸`.** For every `(b, d)` and every
geometrically bounded coefficient series `R` of the variational matrix along the small forced
`π`-periodic orbits (`matX F(y, 3ε cos 2t) + εA₀' = A + ε(A₀' + Re{A₁ e^{2jt}}) + ε² ∑ₙ εⁿ Rₙ(t)`,
as in `TwoStateConicAllOrders.two_state_family_all_orders`), `Rₙ = Sₙ = cexS b d n` for `n ≤ 6`
(`JacobianApprox.jacobian_coeff_approx` with the truncated orbit `cexYa` of order `8`, its residual
`O(ε⁹)` and the variational matrix along it, exact up to `ε⁹`). -/
@[tmio T, powerlib_foundation] theorem two_state_jacobian_coeffs_eighth (b d : ℝ)
    {R : ℕ → ℝ → Matrix X₂ X₂ ℝ} {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
        ε • (cexA0' *ᵥ y t)) t) →
      ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
        physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c
          (fun ε t => ∑' n, ε ^ n • R n t) 2 ε t) :
    ∀ n ≤ 6, R n = cexS b d n := by
  have hF : AnalyticAt ℝ (cexField b d) (0, 0) :=
    (PolynomialField.contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)).contDiffAt.analyticAt
  obtain ⟨hF0, hmat, hw, -, hA1, -⟩ := cex_smooth_data b d
  have hω : (0 : ℝ) < 2 := by norm_num
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  have hA0 : (1 : Matrix X₂ X₂ ℝ) * matX (cexField b d) (0, 0) * 1 =
      fromBlocks (complexSymm 0 (2 / 2)) 0 0 (0 : Matrix Empty Empty ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one, hmat]
    norm_num
  have hsr : spectralRadius ℂ ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) < 1 := by
    rw [Subsingleton.elim ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  obtain ⟨Minv, hL, hR⟩ := ForcedOrbit.exists_minv_of_modal hω (Matrix.one_mul 1)
    (Matrix.one_mul 1) (0 : Matrix Empty Empty ℝ) hA0 hsr
  have hz : (((2 : ℝ) : ℂ) * I) • cexZ - (matX (cexField b d) (0, 0)).map (algebraMap ℝ ℂ) *ᵥ
      cexZ = ((3 : ℝ) : ℂ) • fun i => ((fderiv ℝ (cexField b d) (0, 0) (0, 1) i : ℝ) : ℂ) := by
    rw [hmat, hw]
    funext i
    rcases i with i | i
    · fin_cases i <;> simp [cexZ, u1, Transform.complexSymm, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
      all_goals (ring_nf; simp [Complex.ext_iff]; try norm_num)
    · exact i.elim
  have hRJ' : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ,
      (∀ t, y (t + 2 * Real.pi / 2) = y t) → (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (cexField b d (((0, 0) : (X₂ → ℝ) × ℝ).1 + y t,
        ((0, 0) : (X₂ → ℝ) × ℝ).2 + ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
      ∀ t, smJ (cexField b d) (0, 0) 3 2 cexA0' ε t (y t) =
        physJ (matX (cexField b d) (0, 0)) cexA0' (smA1 (cexField b d) (0, 0) 3 cexZ)
          (fun ε t => ∑' n, ε ^ n • R n t) 2 ε t := by
    intro c
    filter_upwards [hRJ c] with ε hε y hp hb hd t
    have h := hε y (fun t => by rw [← hπ]; exact hp t) hb
      (fun t => by simpa only [zero_add] using hd t) t
    simp only [smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hmat, hA1]
    exact h
  -- the bounds
  have hYc := cexYk_cont b d
  have c1 : Continuous cexY1 := hYc 1
  have c2 : Continuous cexY2 := hYc 2
  have c3 : Continuous (cexY3 b d) := hYc 3
  have c4 : Continuous (cexY4 b d) := hYc 4
  have c5 : Continuous (cexY5 b d) := hYc 5
  have c6 : Continuous (cexY6 b d) := hYc 6
  have c7 : Continuous (cexY7 b d) := hYc 7
  have c8 : Continuous (cexY8 b d) := hYc 8
  have p1 : ∀ t, cexY1 (t + Real.pi) = cexY1 t := cexYk_periodic b d 1
  have p2 : ∀ t, cexY2 (t + Real.pi) = cexY2 t := cexYk_periodic b d 2
  have p3 : ∀ t, cexY3 b d (t + Real.pi) = cexY3 b d t := cexYk_periodic b d 3
  have p4 : ∀ t, cexY4 b d (t + Real.pi) = cexY4 b d t := cexYk_periodic b d 4
  have p5 : ∀ t, cexY5 b d (t + Real.pi) = cexY5 b d t := cexYk_periodic b d 5
  have p6 : ∀ t, cexY6 b d (t + Real.pi) = cexY6 b d t := cexYk_periodic b d 6
  have p7 : ∀ t, cexY7 b d (t + Real.pi) = cexY7 b d t := cexYk_periodic b d 7
  have p8 : ∀ t, cexY8 b d (t + Real.pi) = cexY8 b d t := cexYk_periodic b d 8
  obtain ⟨KW, hKW⟩ := Periodic.exists_bound_of_periodic_param 0 1 (f := fun ε t =>
      lift2 (∑ k ∈ Finset.range 8, ε ^ k • cexYk b d (k + 1) t))
    (continuous_pi fun i => by
      rcases i with i | i
      · simp only [lift2, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact continuous_finsetSum _ fun k _ => (continuous_fst.pow k).mul
          ((continuous_apply i).comp ((hYc (k + 1)).comp continuous_snd))
      · exact i.elim)
    (fun ε t => by simp only [cexYk_periodic]) Real.pi_pos
  obtain ⟨KP, hKP⟩ := Periodic.exists_bound_of_periodic_param 0 1
    (f := fun ε t => lift2 ![0, cexRes b d ε t])
    (continuous_pi fun i => by
      rcases i with i | i
      · fin_cases i
        · exact continuous_const
        · change Continuous fun p : ℝ × ℝ => cexRes b d p.1 p.2
          unfold cexRes; fun_prop
      · exact i.elim)
    (fun ε t => by rw [cexRes_periodic]) Real.pi_pos
  obtain ⟨KN, hKN⟩ := Periodic.exists_bound_of_periodic_param 0 1 (f := fun ε t => cexN b d ε t)
    (continuous_pi fun i => continuous_pi fun j => by
      rcases i with i | i <;> rcases j with j | j
      · fin_cases i <;> fin_cases j
        · exact continuous_const
        · exact continuous_const
        · change Continuous fun p : ℝ × ℝ => cexNg b d p.1 p.2
          unfold cexNg; fun_prop
        · change Continuous fun p : ℝ × ℝ => cexNh b d p.1 p.2
          unfold cexNh; fun_prop
      all_goals first | exact i.elim | exact j.elim)
    (fun ε t => by simp only [cexN, cexNg, cexNh, p1, p2, p3, p4, p5, p6, p7, p8]) Real.pi_pos
  have hya_eq : ∀ ε t, cexYa b d ε t =
      ε • lift2 (∑ k ∈ Finset.range 8, ε ^ k • cexYk b d (k + 1) t) := fun ε t => by
    funext i
    rcases i with i | i
    · simp [cexYa, lift2, Finset.sum_range_succ, cexYk]; ring
    · exact i.elim
  refine JacobianApprox.jacobian_coeff_approx hF hF0 hω cexA0' hL hR hz hr hRb hRJ' 6
    (ya := cexYa b d) (ρ := fun ε t => ε ^ 9 • lift2 ![0, cexRes b d ε t]) (c₀ := KW)
    (K₀ := KP) (K₁ := KN) (one_pos)
    (fun ε t => by rw [hπ]; simp only [cexYa, cexYk_periodic])
    (fun ε => ?_) (fun ε t => by rw [hπ, cexRes_periodic])
    (fun ε h0 h1 t => ⟨?_, ?_, ?_⟩) (fun ε h0 h1 t => ?_)
  · refine Continuous.const_smul (g := fun t => lift2 ![0, cexRes b d ε t])
      (continuous_pi fun i => ?_) (ε ^ 9 : ℝ)
    rcases i with i | i
    · fin_cases i
      · exact continuous_const
      · change Continuous fun t : ℝ => cexRes b d ε t
        unfold cexRes; fun_prop
    · exact i.elim
  · rw [hya_eq, norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hKW ε ⟨h0.le, h1⟩ t) h0.le
  · rw [norm_smul, norm_pow, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hKP ε ⟨h0.le, h1⟩ t) (by positivity)
  · have h := ya_deriv b d ε t
    simp only [zero_add]
    exact h
  · simp only [smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hmat, hA1]
    rw [show ε * (3 * Real.cos (2 * t)) = ε * (3 * Real.cos (2 * t)) from rfl, jac_diff,
      norm_smul, norm_pow, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hKN ε ⟨h0.le, h1⟩ t) (by positivity)

end powerlib.ParametricResonance.TwoStateJacobianEighth
