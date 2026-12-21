import theorem.Attributes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! # The Bautin form of the VSM with a power filter at every angle, part `Base`

Part `Base` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; see its header for the
model boundary and the literature.

Results
* `AngleKey.cubRe` — definition
* `AngleKey.cubIm` — `2σ ĉ(jO)`, imaginary part.
* `AngleKey.cub2Re` — `2σ ĉ(2jO)`, real part.
* `AngleKey.cub2Im` — `2σ ĉ(2jO)`, imaginary part.
* `AngleKey.constRed` — `a₀` reduced: `(2σc)(2σcw) a₀ = 2 w σ O² c² A`.
* `AngleKey.trilinRe` — The reduced `⟨p̃, C(q, q, q̄)⟩` without its factors `2wσc² Λ L`, real part.
* `AngleKey.trilinIm` — Its imaginary part.
* `AngleKey.bilinRed` — The reduced `⟨p̃, B(q, r̄)⟩` without its factors `2σc³ Λ L²` (real).
* `AngleKey.shiftRe` — The reduced `⟨p̃, B(q̄, s̄)⟩` without its factors `2σc³ Λ L`, real part.
* `AngleKey.shiftIm` — Its imaginary part.
* `AngleKey.cubRe_cast` — The cast of `cubRe` from `ℝ` to `ℂ`.
* `AngleKey.cubIm_cast` — The cast of `cubIm` from `ℝ` to `ℂ`.
* `AngleKey.cub2Re_cast` — The cast of `cub2Re` from `ℝ` to `ℂ`.
* `AngleKey.cub2Im_cast` — The cast of `cub2Im` from `ℝ` to `ℂ`.
* `AngleKey.constRed_cast` — The cast of `constRed` from `ℝ` to `ℂ`.
* `AngleKey.trilinRe_cast` — The cast of `trilinRe` from `ℝ` to `ℂ`.
* `AngleKey.trilinIm_cast` — The cast of `trilinIm` from `ℝ` to `ℂ`.
* `AngleKey.bilinRed_cast` — The cast of `bilinRed` from `ℝ` to `ℂ`.
* `AngleKey.shiftRe_cast` — The cast of `shiftRe` from `ℝ` to `ℂ`.
* `AngleKey.shiftIm_cast` — The cast of `shiftIm` from `ℝ` to `ℂ`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

/-- `2σ ĉ(jO)`, real part: the cubic cofactor `ĉ` at `jO` in the reduced atoms (the reactive
power and the gain eliminated by the two Hopf relations). -/
def AngleKey.cubRe {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  2 * σ * ((d + c) * (σ ^ 2 + w ^ 2) + 2 * σ * d * c) -
    ((d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2) -
    4 * σ * (c + d + 2 * σ) * O ^ 2

/-- `2σ ĉ(jO)`, imaginary part. -/
def AngleKey.cubIm {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  2 * σ * O * (σ ^ 2 + w ^ 2 + 2 * σ * (d + c) + d * c - 2 * O ^ 2)

/-- `2σ ĉ(2jO)`, real part. -/
def AngleKey.cub2Re {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  2 * σ * ((d + c) * (σ ^ 2 + w ^ 2) + 2 * σ * d * c) -
    ((d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2) -
    10 * σ * (c + d + 2 * σ) * O ^ 2

/-- `2σ ĉ(2jO)`, imaginary part. -/
def AngleKey.cub2Im {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  4 * σ * O * (σ ^ 2 + w ^ 2 + 2 * σ * (d + c) + d * c - 5 * O ^ 2)

/-- `a₀` reduced: `(2σc)(2σcw) a₀ = 2 w σ O² c² A`. -/
def AngleKey.constRed {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  3 * c * d * σ ^ (2:ℕ) + 2 * c * σ ^ (3:ℕ) + 2 * d * σ ^ (3:ℕ) - c * d * w ^ (2:ℕ) +
    2 * c * σ * w ^ (2:ℕ) + 2 * d * σ * w ^ (2:ℕ) + c * d * O ^ (2:ℕ) - 3 * σ ^ (2:ℕ) * O ^ (2:ℕ) +
    w ^ (2:ℕ) * O ^ (2:ℕ) - O ^ (4:ℕ)

/-- The reduced `⟨p̃, C(q, q, q̄)⟩` without its factors `2wσc² Λ L`, real part. -/
def AngleKey.trilinRe {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  -3 * c * d * σ ^ (4:ℕ) - 6 * c * d * σ ^ (2:ℕ) * w ^ (2:ℕ) - 3 * c * d * w ^ (4:ℕ) -
    2 * c * d * σ ^ (2:ℕ) * O ^ (2:ℕ) - 2 * c * σ ^ (3:ℕ) * O ^ (2:ℕ) -
    2 * d * σ ^ (3:ℕ) * O ^ (2:ℕ) + 3 * σ ^ (4:ℕ) * O ^ (2:ℕ) + 6 * c * d * w ^ (2:ℕ) * O ^ (2:ℕ) -
    2 * c * σ * w ^ (2:ℕ) * O ^ (2:ℕ) - 2 * d * σ * w ^ (2:ℕ) * O ^ (2:ℕ) +
    6 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) + 3 * w ^ (4:ℕ) * O ^ (2:ℕ) - 3 * c * d * O ^ (4:ℕ) +
    2 * c * σ * O ^ (4:ℕ) + 2 * d * σ * O ^ (4:ℕ) + 2 * σ ^ (2:ℕ) * O ^ (4:ℕ) -
    6 * w ^ (2:ℕ) * O ^ (4:ℕ) + 3 * O ^ (6:ℕ)

/-- Its imaginary part. -/
def AngleKey.trilinIm {R : Type*} [CommRing R] (c d σ w O : R) : R :=
  -2 * c * d * σ ^ (3:ℕ) * O - 2 * c * d * σ * w ^ (2:ℕ) * O + 2 * c * d * σ * O ^ (3:ℕ) -
    4 * c * σ ^ (2:ℕ) * O ^ (3:ℕ) - 4 * d * σ ^ (2:ℕ) * O ^ (3:ℕ) + 2 * σ ^ (3:ℕ) * O ^ (3:ℕ) +
    2 * σ * w ^ (2:ℕ) * O ^ (3:ℕ) - 2 * σ * O ^ (5:ℕ)

/-- The reduced `⟨p̃, B(q, r̄)⟩` without its factors `2σc³ Λ L²` (real). -/
def AngleKey.bilinRed {R : Type*} [CommRing R] (c d N σ w O : R) : R :=
  ((((c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (8:ℕ) + 3 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) +
    3 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) +
    c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ)) +
    (2 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (6:ℕ) * O ^ (2:ℕ) - 2 * c * d * σ ^ (8:ℕ) * O ^ (2:ℕ) +
    c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    2 * c ^ (2:ℕ) * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    2 * c * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ))) +
    ((-6 * c * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    4 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    4 * c * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    6 * c * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ)) + (c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ)
    - 2 * c ^ (2:ℕ) * d * σ * w ^ (6:ℕ) * O ^ (2:ℕ) - 2 * c * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * O ^ (2:ℕ)
    - 2 * c * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) - 4 * c * d * σ ^ (6:ℕ) * O ^ (4:ℕ)))) +
    (((σ ^ (8:ℕ) * O ^ (4:ℕ) + c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    4 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    4 * c * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ)) +
    (-2 * c * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) + 2 * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) +
    2 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) + 3 * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    3 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ))) +
    ((4 * c ^ (2:ℕ) * d * σ * w ^ (4:ℕ) * O ^ (4:ℕ) + 4 * c * d ^ (2:ℕ) * σ * w ^ (4:ℕ) * O ^ (4:ℕ)
    + 4 * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) + 4 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ)) +
    (3 * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) - 2 * c * d * w ^ (6:ℕ) * O ^ (4:ℕ) +
    2 * c * σ * w ^ (6:ℕ) * O ^ (4:ℕ) + 2 * d * σ * w ^ (6:ℕ) * O ^ (4:ℕ) +
    σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ))))) + ((((-2 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * O ^ (6:ℕ) +
    2 * σ ^ (6:ℕ) * O ^ (6:ℕ) + 3 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) -
    2 * c ^ (2:ℕ) * d * σ * w ^ (2:ℕ) * O ^ (6:ℕ)) + (-2 * c * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * O ^ (6:ℕ)
    - 2 * c * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) + 4 * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    4 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) + σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ))) +
    ((6 * c * d * w ^ (4:ℕ) * O ^ (6:ℕ) - 4 * c * σ * w ^ (4:ℕ) * O ^ (6:ℕ) -
    4 * d * σ * w ^ (4:ℕ) * O ^ (6:ℕ) + w ^ (6:ℕ) * O ^ (6:ℕ)) + (-c ^ (2:ℕ) * d ^ (2:ℕ) * O ^ (8:ℕ)
    + 4 * c * d * σ ^ (2:ℕ) * O ^ (8:ℕ) - 6 * c * d * w ^ (2:ℕ) * O ^ (8:ℕ) +
    2 * c * σ * w ^ (2:ℕ) * O ^ (8:ℕ) + 2 * d * σ * w ^ (2:ℕ) * O ^ (8:ℕ)))) +
    (((σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) - 3 * w ^ (4:ℕ) * O ^ (8:ℕ) + 2 * c * d * O ^ (10:ℕ) -
    2 * σ ^ (2:ℕ) * O ^ (10:ℕ)) + (3 * w ^ (2:ℕ) * O ^ (10:ℕ) - O ^ (12:ℕ) -
    4 * c ^ (2:ℕ) * d * N * σ ^ (6:ℕ) * w - 8 * c ^ (2:ℕ) * d * N * σ ^ (4:ℕ) * w ^ (3:ℕ) -
    4 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w ^ (5:ℕ))) +
    ((-4 * c ^ (2:ℕ) * d * N * σ ^ (4:ℕ) * w * O ^ (2:ℕ) + 4 * c * N * σ ^ (6:ℕ) * w * O ^ (2:ℕ) -
    4 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    8 * c * N * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ)) + (4 * c * N * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ)
    + 4 * c * N * σ ^ (4:ℕ) * w * O ^ (4:ℕ) + 4 * c * N * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    4 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) +
    4 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ)))))

/-- The reduced `⟨p̃, B(q̄, s̄)⟩` without its factors `2σc³ Λ L`, real part. -/
def AngleKey.shiftRe {R : Type*} [CommRing R] (c d N σ w O : R) : R :=
  ((((-c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (10:ℕ) - 4 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (8:ℕ) * w ^ (2:ℕ) -
    6 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (4:ℕ) -
    4 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (6:ℕ) -
    c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (8:ℕ) +
    11 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (8:ℕ) * O ^ (2:ℕ) + 2 * c * d * σ ^ (10:ℕ) * O ^ (2:ℕ)) +
    (16 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    6 * c ^ (2:ℕ) * d * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    6 * c * d ^ (2:ℕ) * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
    8 * c * d * σ ^ (8:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
    2 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    18 * c ^ (2:ℕ) * d * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    18 * c * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) +
    12 * c * d * σ ^ (6:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ))) +
    ((-18 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) -
    18 * c * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) +
    8 * c * d * σ ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) +
    3 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (2:ℕ) -
    6 * c ^ (2:ℕ) * d * σ * w ^ (8:ℕ) * O ^ (2:ℕ) - 6 * c * d ^ (2:ℕ) * σ * w ^ (8:ℕ) * O ^ (2:ℕ) +
    2 * c * d * σ ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (2:ℕ)) +
    (30 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (6:ℕ) * O ^ (4:ℕ) - 22 * c * d * σ ^ (8:ℕ) * O ^ (4:ℕ) -
    σ ^ (10:ℕ) * O ^ (4:ℕ) - 28 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    6 * c ^ (2:ℕ) * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    6 * c * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    8 * c * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) + 6 * c * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ)))) +
    (((6 * d * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) - 4 * σ ^ (8:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) +
    38 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    12 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    12 * c * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    44 * c * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) + 18 * c * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ)) +
    (18 * d * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) - 6 * σ ^ (6:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
    18 * c ^ (2:ℕ) * d * σ * w ^ (6:ℕ) * O ^ (4:ℕ) + 18 * c * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * O ^ (4:ℕ)
    + 24 * c * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) + 18 * c * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) +
    18 * d * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) - 4 * σ ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ))) +
    ((-6 * c * d * w ^ (8:ℕ) * O ^ (4:ℕ) + 6 * c * σ * w ^ (8:ℕ) * O ^ (4:ℕ) +
    6 * d * σ * w ^ (8:ℕ) * O ^ (4:ℕ) - σ ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) +
    14 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (4:ℕ) * O ^ (6:ℕ) - 60 * c * d * σ ^ (6:ℕ) * O ^ (6:ℕ) +
    11 * σ ^ (8:ℕ) * O ^ (6:ℕ) - 24 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ)) +
    (6 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    6 * c * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    104 * c * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) + 6 * c * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) +
    6 * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) - 8 * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) -
    18 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    18 * c ^ (2:ℕ) * d * σ * w ^ (4:ℕ) * O ^ (6:ℕ))))) +
    ((((-18 * c * d ^ (2:ℕ) * σ * w ^ (4:ℕ) * O ^ (6:ℕ) -
    124 * c * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) - 12 * c * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    12 * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) - 46 * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    18 * c * σ * w ^ (6:ℕ) * O ^ (6:ℕ) - 18 * d * σ * w ^ (6:ℕ) * O ^ (6:ℕ)) +
    (-24 * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) + 3 * w ^ (8:ℕ) * O ^ (6:ℕ) -
    13 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (2:ℕ) * O ^ (8:ℕ) - 28 * c * d * σ ^ (4:ℕ) * O ^ (8:ℕ) +
    30 * σ ^ (6:ℕ) * O ^ (8:ℕ) + 24 * c ^ (2:ℕ) * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) +
    6 * c ^ (2:ℕ) * d * σ * w ^ (2:ℕ) * O ^ (8:ℕ) + 6 * c * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * O ^ (8:ℕ)))
    + ((72 * c * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) - 6 * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) -
    6 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) - 76 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) +
    36 * c * d * w ^ (4:ℕ) * O ^ (8:ℕ) + 18 * c * σ * w ^ (4:ℕ) * O ^ (8:ℕ) +
    18 * d * σ * w ^ (4:ℕ) * O ^ (8:ℕ)) + (86 * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) -
    9 * c ^ (2:ℕ) * d ^ (2:ℕ) * O ^ (10:ℕ) + 26 * c * d * σ ^ (2:ℕ) * O ^ (10:ℕ) +
    14 * σ ^ (4:ℕ) * O ^ (10:ℕ) - 48 * c * d * w ^ (2:ℕ) * O ^ (10:ℕ) -
    6 * c * σ * w ^ (2:ℕ) * O ^ (10:ℕ) - 6 * d * σ * w ^ (2:ℕ) * O ^ (10:ℕ) -
    48 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ)))) + (((-18 * w ^ (4:ℕ) * O ^ (10:ℕ) +
    18 * c * d * O ^ (12:ℕ) - 13 * σ ^ (2:ℕ) * O ^ (12:ℕ) + 24 * w ^ (2:ℕ) * O ^ (12:ℕ) -
    9 * O ^ (14:ℕ) + 4 * c ^ (2:ℕ) * d * N * σ ^ (8:ℕ) * w +
    12 * c ^ (2:ℕ) * d * N * σ ^ (6:ℕ) * w ^ (3:ℕ)) +
    (12 * c ^ (2:ℕ) * d * N * σ ^ (4:ℕ) * w ^ (5:ℕ) + 4 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w ^ (7:ℕ)
    - 48 * c ^ (2:ℕ) * d * N * σ ^ (6:ℕ) * w * O ^ (2:ℕ) - 4 * c * N * σ ^ (8:ℕ) * w * O ^ (2:ℕ) -
    64 * c ^ (2:ℕ) * d * N * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) -
    12 * c * N * σ ^ (6:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) -
    16 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ) -
    12 * c * N * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ))) +
    ((-4 * c * N * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (2:ℕ) -
    36 * c ^ (2:ℕ) * d * N * σ ^ (4:ℕ) * w * O ^ (4:ℕ) + 48 * c * N * σ ^ (6:ℕ) * w * O ^ (4:ℕ) -
    4 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    64 * c * N * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) + 16 * c * N * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ)
    + 16 * c ^ (2:ℕ) * d * N * σ ^ (2:ℕ) * w * O ^ (6:ℕ) + 36 * c * N * σ ^ (4:ℕ) * w * O ^ (6:ℕ)) +
    (4 * c * N * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) - 16 * c * N * σ ^ (2:ℕ) * w * O ^ (8:ℕ) -
    4 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) -
    8 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) -
    4 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) +
    52 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
    20 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    16 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ)))))

/-- Its imaginary part. -/
def AngleKey.shiftIm {R : Type*} [CommRing R] (c d N σ w O : R) : R :=
  ((((-6 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (9:ℕ) * O -
    18 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (7:ℕ) * w ^ (2:ℕ) * O -
    18 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (4:ℕ) * O -
    6 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (6:ℕ) * O) + (12 * c * d * σ ^ (9:ℕ) * O ^ (3:ℕ) +
    6 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) -
    12 * c ^ (2:ℕ) * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) -
    12 * c * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) +
    24 * c * d * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ))) +
    ((-12 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) -
    24 * c ^ (2:ℕ) * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) -
    24 * c * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) -
    18 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * O ^ (3:ℕ) -
    12 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (3:ℕ)) +
    (-12 * c * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (3:ℕ) -
    24 * c * d * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (3:ℕ) - 12 * c * d * σ * w ^ (8:ℕ) * O ^ (3:ℕ) +
    36 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (5:ℕ) * O ^ (5:ℕ) - 6 * σ ^ (9:ℕ) * O ^ (5:ℕ)))) +
    (((-30 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) -
    24 * c ^ (2:ℕ) * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) -
    24 * c * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) -
    24 * c * d * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) + 12 * c * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ)) +
    (12 * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) - 6 * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) +
    54 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ * w ^ (4:ℕ) * O ^ (5:ℕ) +
    24 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) +
    24 * c * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ))) +
    ((48 * c * d * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) + 24 * c * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) +
    24 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) + 18 * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) +
    72 * c * d * σ * w ^ (6:ℕ) * O ^ (5:ℕ)) + (12 * c * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (5:ℕ) +
    12 * d * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (5:ℕ) + 30 * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (5:ℕ) +
    12 * σ * w ^ (8:ℕ) * O ^ (5:ℕ) + 48 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ ^ (3:ℕ) * O ^ (7:ℕ))))) +
    ((((-72 * c * d * σ ^ (5:ℕ) * O ^ (7:ℕ) - 54 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * O ^ (7:ℕ)
    - 12 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) -
    12 * c * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) +
    72 * c * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ)) + (24 * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) +
    24 * d * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) + 18 * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) -
    144 * c * d * σ * w ^ (4:ℕ) * O ^ (7:ℕ) - 24 * c * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ))) +
    ((-24 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ) - 36 * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ) -
    54 * σ * w ^ (6:ℕ) * O ^ (7:ℕ) + 18 * c ^ (2:ℕ) * d ^ (2:ℕ) * σ * O ^ (9:ℕ) -
    96 * c * d * σ ^ (3:ℕ) * O ^ (9:ℕ)) + (36 * σ ^ (5:ℕ) * O ^ (9:ℕ) +
    120 * c * d * σ * w ^ (2:ℕ) * O ^ (9:ℕ) + 12 * c * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ) +
    12 * d * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ) - 42 * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ)))) +
    (((90 * σ * w ^ (4:ℕ) * O ^ (9:ℕ) - 36 * c * d * σ * O ^ (11:ℕ) + 48 * σ ^ (3:ℕ) * O ^ (11:ℕ) -
    66 * σ * w ^ (2:ℕ) * O ^ (11:ℕ) + 18 * σ * O ^ (13:ℕ)) +
    (24 * c ^ (2:ℕ) * d * N * σ ^ (7:ℕ) * w * O + 48 * c ^ (2:ℕ) * d * N * σ ^ (5:ℕ) * w ^ (3:ℕ) * O
    + 24 * c ^ (2:ℕ) * d * N * σ ^ (3:ℕ) * w ^ (5:ℕ) * O -
    24 * c ^ (2:ℕ) * d * N * σ ^ (5:ℕ) * w * O ^ (3:ℕ) - 24 * c * N * σ ^ (7:ℕ) * w * O ^ (3:ℕ))) +
    ((-24 * c ^ (2:ℕ) * d * N * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) -
    48 * c * N * σ ^ (5:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) - 24 * c * N * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (3:ℕ)
    - 48 * c ^ (2:ℕ) * d * N * σ ^ (3:ℕ) * w * O ^ (5:ℕ) + 24 * c * N * σ ^ (5:ℕ) * w * O ^ (5:ℕ)) +
    (24 * c * N * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) + 48 * c * N * σ ^ (3:ℕ) * w * O ^ (7:ℕ) -
    24 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O -
    24 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O +
    48 * c ^ (2:ℕ) * N ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ)))))


/-- The cast of `cubRe` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.cubRe_cast (c d σ w ω : ℝ) :
    AngleKey.cubRe (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.cubRe c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.cubRe]
  push_cast
  ring

/-- The cast of `cubIm` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.cubIm_cast (c d σ w ω : ℝ) :
    AngleKey.cubIm (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.cubIm c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.cubIm]
  push_cast
  ring

/-- The cast of `cub2Re` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.cub2Re_cast (c d σ w ω : ℝ) :
    AngleKey.cub2Re (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.cub2Re c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.cub2Re]
  push_cast
  ring

/-- The cast of `cub2Im` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.cub2Im_cast (c d σ w ω : ℝ) :
    AngleKey.cub2Im (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.cub2Im c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.cub2Im]
  push_cast
  ring

/-- The cast of `constRed` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.constRed_cast (c d σ w ω : ℝ) :
    AngleKey.constRed (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.constRed c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.constRed]
  push_cast
  ring

/-- The cast of `trilinRe` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.trilinRe_cast (c d σ w ω : ℝ) :
    AngleKey.trilinRe (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.trilinRe c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.trilinRe]
  push_cast
  ring

/-- The cast of `trilinIm` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.trilinIm_cast (c d σ w ω : ℝ) :
    AngleKey.trilinIm (c : ℂ) (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.trilinIm c d σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.trilinIm]
  push_cast
  ring

/-- The cast of `bilinRed` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.bilinRed_cast (c d N σ w ω : ℝ) :
    AngleKey.bilinRed (c : ℂ) (d : ℂ) (N : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.bilinRed c d N σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.bilinRed]
  push_cast
  ring

/-- The cast of `shiftRe` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.shiftRe_cast (c d N σ w ω : ℝ) :
    AngleKey.shiftRe (c : ℂ) (d : ℂ) (N : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.shiftRe c d N σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.shiftRe]
  push_cast
  ring

/-- The cast of `shiftIm` from `ℝ` to `ℂ`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.shiftIm_cast (c d N σ w ω : ℝ) :
    AngleKey.shiftIm (c : ℂ) (d : ℂ) (N : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ)
        = ((AngleKey.shiftIm c d N σ w ω : ℝ) : ℂ) := by
  simp only [AngleKey.shiftIm]
  push_cast
  ring

end VSMLPF
end powerlib.GFM.Line
