import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedThird

/-! # The loaded one-axis machine: the second- and third-order responses in closed form

`OneAxisFieldLoadedThird` defines the third-order response `y₃ = v₀ + Re{v₁ e^{2jνt}} + …` of the
pumped loaded one-axis machine through the adjugate resolvent `res` of the Heffron–Phillips matrix,
and `OneAxisFieldLoadedHarmonicTwo.Loaded.harmG_two_loaded` writes the decisive third-order
quantity `harmG harmData 2` as a composition of these amplitudes. This file certifies the response
amplitudes as explicit rational functions of the reduced machine data
`w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`, the slopes `α = K₁δ/(2H)`, `β = K₁E/(2H)`,
`γ = K₄δ/T'_{d0}`, the curvatures `α₂ = K₁δδ/(2H)`, `β₂ = K₁δE/(2H)`, `γ₂ = K₄δδ/T'_{d0}`, the
damping `k = D̂/(2H)` and the pump `V = V̂/T'_{d0}`:
* the second-order response `w₀`, `w₁`, `w₂` and the constant third-order response `v₀`
  (`response_closed`; denominators `s ν⁶ (s² + 4ν²)`, `ν³ (s² + 4ν²)²`,
  `ν⁶ (s² + 4ν²)² (s² + 16ν²)`,
  `s ν⁶ (s² + 4ν²)²`, up to constants).
The Hopf relations `ω₀(−K₁/(2H)) = (−σ + 1/τ)(−1/τ) − ν²` and
`ω₀ (K₂/(2H)) (K₄/T'_{d0}) = −(σ − 1/τ)(1/τ² + ν²)` eliminate `K₁` and `K₄`.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` at its Hopf point (`hβ`, `hγ`, `σ > 0`,
  `ν > 0`, `D₀ ≠ 0`, `H, T'_{d0}, ω₀ > 0`, `X'_d + X_e, X_d + X_e > 0`).
* The fundamental `v₁` of the third-order response, its forcing `h3f` and the harmonics `R3c`,
  `R3f` of `A₃` in closed form: `Loaded.v1_closed`, `Loaded.h3f_closed`, `Loaded.R3c_closed`,
  `Loaded.R3f_closed` (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThirdClosed.lean`).
* The modal composition of `harmG_two_loaded` in closed form, `harmG harmData 2 = qHR / qHD`
  (a numerator of 2596 monomials over `σ² ν¹⁴ (σ² + ν²)⁵ (σ² + 4ν²)³ (σ² + 9ν²)² (σ² + 16ν²)`):
  the chain `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoChain01.lean` …
  `Chain18.lean`, its inputs `OneAxisFieldLoadedHarmonicTwoLeaves.lean` and the composition
  `Loaded.harmG_two_closed` (`OneAxisFieldLoadedHarmonicTwoClosed.lean`); positivity
  certificates towards its sign: `OneAxisFieldLoadedHarmonicTwoSign.lean`.

Source: the item "Not covered: the expansion of the composition into one rational function" of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwo.lean`; `Loaded.z`, `Loaded.w0`,
`Loaded.w1`, `Loaded.w2` (`OneAxisFieldLoaded`), `Loaded.v0`, `Loaded.v1`, `Loaded.h3c`,
`Loaded.h3f` (`OneAxisFieldLoadedThird`), `HopfThree.hopfChar_eq`, `HopfThree.hopfRes`,
`HopfThree.hopfForced`; P. Kundur, *Power System Stability and Control* (1994) §12.3.

Results.
* `Loaded.w0Closed`, `Loaded.w1Closed`, `Loaded.w2Closed`, `Loaded.v0Closed` — the closed forms.
* `Loaded.zClosed`, `Loaded.z_closed` — the first-order forced response `z` in closed form.
* `Loaded.response_closed` — `w₀`, `w₁`, `w₂`, `v₀` in closed form.

Corrections.
None: an extension (closed forms of the responses of `OneAxisFieldLoadedThird`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance

namespace Loaded

variable (m : Loaded)

/-- The constant part `w₀` of the second-order response in the reduced variables. -/
def w0Closed (w c e s ν α β γ V : ℝ) : Fin 3 → ℝ :=
  ![(-w^(3:ℕ)*c^(3:ℕ)*γ*V^(2:ℕ) + w^(3:ℕ)*c^(2:ℕ)*e*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*e^(3:ℕ)*β*V^(2:ℕ)
      + 2*w^(2:ℕ)*c*e^(2:ℕ)*s*β*V^(2:ℕ) - 6*w^(2:ℕ)*c*e*ν^(2:ℕ)*β*V^(2:ℕ)) /
      (36*s*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(6:ℕ)),
    0,
    (-w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*γ*V^(2:ℕ) - w^(2:ℕ)*c^(2:ℕ)*e*s*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ) + w^(2:ℕ)*c*e^(3:ℕ)*α*V^(2:ℕ)
      + w^(2:ℕ)*c*e^(2:ℕ)*s*α*V^(2:ℕ) + w^(2:ℕ)*c*e*ν^(2:ℕ)*α*V^(2:ℕ)
      + w^(2:ℕ)*c*s*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w*e^(5:ℕ)*β*V^(2:ℕ) + 4*w*e^(4:ℕ)*s*β*V^(2:ℕ)
      + 2*w*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) - 4*w*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) + 2*w*e*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 6*w*e*ν^(4:ℕ)*β*V^(2:ℕ) - 6*w*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (36*s*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(6:ℕ))]

/-- The fundamental `w₁` of the second-order response in the reduced variables. -/
def w1Closed (w c e s ν k V : ℝ) : Fin 3 → ℂ :=
  ![(((8*w*c*e*s*k*V + 4*w*c*s^(2:ℕ)*k*V - 16*w*c*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((2*w*c*e*s^(2:ℕ)*k*V - 8*w*c*e*ν^(2:ℕ)*k*V - 16*w*c*s*ν^(2:ℕ)*k*V) /
      (9*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(3:ℕ)) : ℝ) : ℂ) * I,
    (((-4*c*e*s^(2:ℕ)*k*V + 16*c*e*ν^(2:ℕ)*k*V + 32*c*s*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((16*c*e*s*k*V + 8*c*s^(2:ℕ)*k*V - 32*c*ν^(2:ℕ)*k*V) /
      (9*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) * I,
    (((8*e^(3:ℕ)*s*k*V + 8*e^(2:ℕ)*s^(2:ℕ)*k*V + 8*e*s*ν^(2:ℕ)*k*V + 8*s^(2:ℕ)*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((2*e^(3:ℕ)*s^(2:ℕ)*k*V - 8*e^(3:ℕ)*ν^(2:ℕ)*k*V + 2*e^(2:ℕ)*s^(3:ℕ)*k*V
      - 8*e^(2:ℕ)*s*ν^(2:ℕ)*k*V + 2*e*s^(2:ℕ)*ν^(2:ℕ)*k*V - 8*e*ν^(4:ℕ)*k*V
      + 2*s^(3:ℕ)*ν^(2:ℕ)*k*V - 8*s*ν^(4:ℕ)*k*V) /
      (9*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(3:ℕ)) : ℝ) : ℂ) * I]

/-- The second harmonic `w₂` of the second-order response in the reduced variables. -/
def w2Closed (w c e s ν α β γ V : ℝ) : Fin 3 → ℂ :=
  ![(((w^(3:ℕ)*c^(3:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ) - 20*w^(3:ℕ)*c^(3:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(3:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*α*V^(2:ℕ) + 20*w^(3:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 32*w^(3:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - 64*w^(3:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(3:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 40*w^(2:ℕ)*c*e^(3:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(4:ℕ)*β*V^(2:ℕ) + 72*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 64*w^(2:ℕ)*c*e^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 22*w^(2:ℕ)*c*e*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 136*w^(2:ℕ)*c*e*s*ν^(4:ℕ)*β*V^(2:ℕ) - 16*w^(2:ℕ)*c*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 128*w^(2:ℕ)*c*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 384*w^(2:ℕ)*c*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (540*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) : ℝ) : ℂ) +
    (((-2*w^(3:ℕ)*c^(3:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) + 4*w^(3:ℕ)*c^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      + 2*w^(3:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*α*V^(2:ℕ) - 4*w^(3:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*α*V^(2:ℕ)
      + w^(3:ℕ)*c^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ) - 20*w^(3:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 4*w^(2:ℕ)*c*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) - 8*w^(2:ℕ)*c*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 5*w^(2:ℕ)*c*e^(2:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) - 28*w^(2:ℕ)*c*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      + w^(2:ℕ)*c*e*s^(4:ℕ)*β*V^(2:ℕ) - 40*w^(2:ℕ)*c*e*ν^(4:ℕ)*β*V^(2:ℕ)
      + 26*w^(2:ℕ)*c*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 56*w^(2:ℕ)*c*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I,
    (((8*w^(2:ℕ)*c^(3:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) - 16*w^(2:ℕ)*c^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 8*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*α*V^(2:ℕ) + 16*w^(2:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ) + 80*w^(2:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ)
      - 16*w*c*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) + 32*w*c*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 20*w*c*e^(2:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 112*w*c*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 4*w*c*e*s^(4:ℕ)*β*V^(2:ℕ) + 160*w*c*e*ν^(4:ℕ)*β*V^(2:ℕ)
      - 104*w*c*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) - 224*w*c*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) : ℝ) : ℂ) +
    (((w^(2:ℕ)*c^(3:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ) - 20*w^(2:ℕ)*c^(3:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*α*V^(2:ℕ) + 20*w^(2:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 32*w^(2:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - 64*w^(2:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ)
      - 2*w*c*e^(3:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 40*w*c*e^(3:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w*c*e^(2:ℕ)*s^(4:ℕ)*β*V^(2:ℕ) + 72*w*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 64*w*c*e^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 22*w*c*e*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 136*w*c*e*s*ν^(4:ℕ)*β*V^(2:ℕ) - 16*w*c*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 128*w*c*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 384*w*c*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I,
    (((w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ) - 20*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      + w^(2:ℕ)*c^(2:ℕ)*e*s^(4:ℕ)*γ*V^(2:ℕ) + 12*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 64*w^(2:ℕ)*c^(2:ℕ)*e*ν^(4:ℕ)*γ*V^(2:ℕ) + 17*w^(2:ℕ)*c^(2:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      + 236*w^(2:ℕ)*c^(2:ℕ)*s*ν^(4:ℕ)*γ*V^(2:ℕ) - w^(2:ℕ)*c*e^(3:ℕ)*s^(3:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e^(3:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*e^(2:ℕ)*s^(4:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*e*s^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e*s*ν^(4:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*s^(4:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*s^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ) - 2*w*e^(5:ℕ)*s^(3:ℕ)*β*V^(2:ℕ)
      + 40*w*e^(5:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) - 4*w*e^(4:ℕ)*s^(4:ℕ)*β*V^(2:ℕ)
      + 48*w*e^(4:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 64*w*e^(4:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - 2*w*e^(3:ℕ)*s^(5:ℕ)*β*V^(2:ℕ) - 20*w*e^(3:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 48*w*e^(3:ℕ)*s*ν^(4:ℕ)*β*V^(2:ℕ) - 30*w*e^(2:ℕ)*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 8*w*e^(2:ℕ)*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 64*w*e^(2:ℕ)*ν^(6:ℕ)*β*V^(2:ℕ)
      - 2*w*e*s^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) - 18*w*e*s^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      + 8*w*e*s*ν^(6:ℕ)*β*V^(2:ℕ) - 26*w*s^(4:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - 56*w*s^(2:ℕ)*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (540*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) : ℝ) : ℂ) +
    (((-2*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) + 4*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*γ*V^(2:ℕ) - 16*w^(2:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      + w^(2:ℕ)*c^(2:ℕ)*s^(4:ℕ)*γ*V^(2:ℕ) + 10*w^(2:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 60*w^(2:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*γ*V^(2:ℕ) + 2*w^(2:ℕ)*c*e^(3:ℕ)*s^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*e*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e*ν^(4:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*s^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*s*ν^(4:ℕ)*α*V^(2:ℕ) + 4*w*e^(5:ℕ)*s^(2:ℕ)*β*V^(2:ℕ)
      - 8*w*e^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 7*w*e^(4:ℕ)*s^(3:ℕ)*β*V^(2:ℕ)
      + 4*w*e^(4:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) + 2*w*e^(3:ℕ)*s^(4:ℕ)*β*V^(2:ℕ)
      + 24*w*e^(3:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 16*w*e^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - w*e^(2:ℕ)*s^(5:ℕ)*β*V^(2:ℕ) + 15*w*e^(2:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 28*w*e^(2:ℕ)*s*ν^(4:ℕ)*β*V^(2:ℕ) + 2*w*e*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 20*w*e*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 24*w*e*ν^(6:ℕ)*β*V^(2:ℕ) - w*s^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 8*w*s^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 24*w*s*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I]

/-- The constant part `v₀` of the third-order response in the reduced variables. -/
def v0Closed (w c e s ν α β γ k V : ℝ) : Fin 3 → ℝ :=
  ![(2*w^(3:ℕ)*c^(3:ℕ)*e*γ*k*V^(2:ℕ) + 2*w^(3:ℕ)*c^(3:ℕ)*s*γ*k*V^(2:ℕ)
      - 2*w^(3:ℕ)*c^(2:ℕ)*e^(2:ℕ)*α*k*V^(2:ℕ) - 2*w^(3:ℕ)*c^(2:ℕ)*e*s*α*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(4:ℕ)*β*k*V^(2:ℕ) - 8*w^(2:ℕ)*c*e^(3:ℕ)*s*β*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*β*k*V^(2:ℕ) + 12*w^(2:ℕ)*c*e^(2:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ)
      + 12*w^(2:ℕ)*c*e*s*ν^(2:ℕ)*β*k*V^(2:ℕ)) /
      (27*s*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)),
    0,
    (2*w^(2:ℕ)*c^(2:ℕ)*e^(3:ℕ)*γ*k*V^(2:ℕ) + 4*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s*γ*k*V^(2:ℕ)
      + 2*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*γ*k*V^(2:ℕ) + 2*w^(2:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*γ*k*V^(2:ℕ)
      + 2*w^(2:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*γ*k*V^(2:ℕ) - 2*w^(2:ℕ)*c*e^(4:ℕ)*α*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(3:ℕ)*s*α*k*V^(2:ℕ) - 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*α*k*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(2:ℕ)*ν^(2:ℕ)*α*k*V^(2:ℕ) - 4*w^(2:ℕ)*c*e*s*ν^(2:ℕ)*α*k*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*s^(2:ℕ)*ν^(2:ℕ)*α*k*V^(2:ℕ) - 4*w*e^(6:ℕ)*β*k*V^(2:ℕ)
      - 12*w*e^(5:ℕ)*s*β*k*V^(2:ℕ) - 12*w*e^(4:ℕ)*s^(2:ℕ)*β*k*V^(2:ℕ)
      + 8*w*e^(4:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ) - 4*w*e^(3:ℕ)*s^(3:ℕ)*β*k*V^(2:ℕ)
      + 12*w*e^(3:ℕ)*s*ν^(2:ℕ)*β*k*V^(2:ℕ) + 12*w*e^(2:ℕ)*ν^(4:ℕ)*β*k*V^(2:ℕ)
      - 4*w*e*s^(3:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ) + 24*w*e*s*ν^(4:ℕ)*β*k*V^(2:ℕ)
      + 12*w*s^(2:ℕ)*ν^(4:ℕ)*β*k*V^(2:ℕ)) /
      (27*s*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ))]

/-- The first-order forced response `z` in the reduced variables
`w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`, `V = V̂/T'_{d0}`. -/
def zClosed (w c e s ν V : ℝ) : Fin 3 → ℂ :=
  ![(((-w*c*s*V) / (3*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(2:ℕ)) : ℝ) : ℂ) +
    (((2*w*c*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I,
    (((-4*c*V) / (3*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) +
    (((-2*c*s*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I,
    (((-e^(2:ℕ)*s*V - e*s^(2:ℕ)*V - 4*e*ν^(2:ℕ)*V - s*ν^(2:ℕ)*V) /
      (3*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(2:ℕ)) : ℝ) : ℂ) +
    (((2*e^(2:ℕ)*V - 2*s^(2:ℕ)*V - 6*ν^(2:ℕ)*V) / (3*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))) : ℝ) : ℂ) * I]

/-- **The first-order forced response in closed form.** At the Hopf point, in the reduced
variables of `response_closed`: `z = zClosed` (`Loaded.z`). -/
@[tmio M, powerlib_domain] theorem z_closed (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau)) (hσ : 0 < m.sigma) :
    m.z = zClosed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.Vh / m.Td0) := by
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) - m.ω₀ * (-m.K1 / (2 * m.H)) := by
    simp only [tau] at hβ; rw [hβ]; field_simp; ring
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  rw [hb] at h1
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  rw [show (-1 / m.tau) = -1 / (m.K3 * m.Td0) from rfl]
  set e := -1 / (m.K3 * m.Td0) with he
  set c := -m.K2 / (2 * m.H) with hcd
  set a := -m.K1 / (2 * m.H) with had
  set V := m.Vh / m.Td0 with hV
  set w := m.ω₀ with hw
  set s := m.sigma with hs
  set ν := m.ν with hνd
  have hw0 : w ≠ 0 := hω.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  have hs0 : s ≠ 0 := hσ.ne'
  have h4' : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have ha' : a = ((-s - e) * e - ν ^ 2) / w := by rw [eq_div_iff hw0]; linarith
  simp only [zClosed, z]; rw [hb]
  simp only [← he, ← hcd, ← had, ← hw, ← hV, ← hνd]
  funext j; fin_cases j <;> apply Complex.ext <;>
    simp [HopfThree.hopfForced, Complex.div_re, Complex.div_im, Complex.normSq, pow_two, ha'] <;>
        field_simp <;> ring

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 20000 in
/-- **The second-order response and the constant third-order response in closed form.** At the
Hopf point, in the reduced variables `w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`,
`α = K₁δ/(2H)`, `β = K₁E/(2H)`, `γ = K₄δ/T'_{d0}`, `k = D̂/(2H)`, `V = V̂/T'_{d0}`:
`w₀ = w0Closed`, `w₁ = w1Closed`, `w₂ = w2Closed` (`Loaded.w0`, `Loaded.w1`, `Loaded.w2`) and
`v₀ = v0Closed` (`Loaded.v0`). -/
@[tmio M, powerlib_domain] theorem response_closed (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν)
    (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    m.w0 = w0Closed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
      (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.Vh / m.Td0) ∧
    m.w1 = w1Closed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.Dh / (2 * m.H))
      (m.Vh / m.Td0) ∧
    m.w2 = w2Closed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
      (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.Vh / m.Td0) ∧
    m.v0 = v0Closed m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν (m.K1δ / (2 * m.H))
      (m.K1E / (2 * m.H)) (m.K4δ / m.Td0) (m.Dh / (2 * m.H)) (m.Vh / m.Td0) := by
  have hz := m.z_closed hH hT ha hd hω hν hβ hσ
  simp only [tau] at hz
  have hK : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) - m.ω₀ * (-m.K1 / (2 * m.H)) := by
    simp only [tau] at hβ; rw [hβ]; field_simp; ring
  have h2 : m.ω₀ * (-m.K1 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
        -m.K2 / (2 * m.H) * (-m.K4 / m.Td0)) =
        -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) * m.ν ^ 2 := by
    simp only [tau, sigma] at hγ
    rw [show -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) = 1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)
      by ring, ← hγ]
    field_simp
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  have hes : -1 / (m.K3 * m.Td0) + m.sigma ≠ 0 := by
    rw [show -1 / (m.K3 * m.Td0) + m.sigma = m.D0 / (2 * m.H) by simp only [sigma, tau]; ring]
    exact div_ne_zero hD0 (by positivity)
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hD : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  try rw [show (-1 / m.tau) = -1 / (m.K3 * m.Td0) from rfl]
  set e := -1 / (m.K3 * m.Td0) with he
  set c := -m.K2 / (2 * m.H) with hcd
  set a := -m.K1 / (2 * m.H) with had
  set d := -m.K4 / m.Td0 with hdd
  set k := m.Dh / (2 * m.H) with hk
  set V := m.Vh / m.Td0 with hV
  set α := m.K1δ / (2 * m.H) with hα
  set β := m.K1E / (2 * m.H) with hβ'
  set γ := m.K4δ / m.Td0 with hγ'
  set α₂ := m.K1δδ / (2 * m.H) with hα₂
  set β₂ := m.K1δE / (2 * m.H) with hβ₂
  set γ₂ := m.K4δδ / m.Td0 with hγ₂
  set α₃ := m.K1δδδ / (2 * m.H) with hα₃
  set w := m.ω₀ with hw
  set s := m.sigma with hs
  set ν := m.ν with hνd
  have hH2 : (2 * m.H) ≠ 0 := by positivity
  have hw0 : w ≠ 0 := hω.ne'
  have hν0 : ν ≠ 0 := hν.ne'
  have hs0 : s ≠ 0 := hσ.ne'
  have hn : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h4 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h4' : s ^ 2 + 4 * ν ^ 2 ≠ 0 := by positivity
  have h16 : s ^ 2 + 16 * ν ^ 2 ≠ 0 := by positivity
  have h1' : s ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have he2 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hc : c ≠ 0 := by
    rintro hc0
    rw [hc0, mul_zero, zero_mul] at hD
    exact mul_ne_zero (neg_ne_zero.2 hes) he2 (by linarith)
  have ha' : a = ((-s - e) * e - ν ^ 2) / w := by rw [eq_div_iff hw0]; linarith
  have hd' : d = -(e + s) * (e ^ 2 + ν ^ 2) / (w * c) := by
    rw [eq_div_iff (mul_ne_zero hw0 hc)]; linarith
  have hK1δ : m.K1δ = 2 * m.H * α := by rw [hα]; field_simp
  have hK1E : m.K1E = 2 * m.H * β := by rw [hβ']; field_simp
  have hK4δ : m.K4δ = m.Td0 * γ := by rw [hγ']; field_simp
  have hK1δδ : m.K1δδ = 2 * m.H * α₂ := by rw [hα₂]; field_simp
  have hK1δE : m.K1δE = 2 * m.H * β₂ := by rw [hβ₂]; field_simp
  have hK4δδ : m.K4δδ = m.Td0 * γ₂ := by rw [hγ₂]; field_simp
  have hK1δδδ : m.K1δδδ = 2 * m.H * α₃ := by rw [hα₃]; field_simp
  have hDh : m.Dh = 2 * m.H * k := by rw [hk]; field_simp
  have hVh : m.Vh = m.Td0 * V := by rw [hV]; field_simp
  -- the resolvent with the Hopf relations
  have hp : ∀ S : ℂ, HopfThree.hopfChar w a (-s - e) c d e S = (S ^ 2 + (ν : ℂ) ^ 2) * (S + s) := by
    intro S
    have q1 : ν ^ 2 = (-s - e) * e - w * a := by linarith
    have q2 : w * (a * e - c * d) = -((-s - e) + e) * ν ^ 2 := by linear_combination e * hA - hD
    rw [HopfThree.hopfChar_eq q1 q2]; push_cast; ring
  have hres : ∀ (S : ℂ) (v : Fin 3 → ℂ), m.res S v = ((S ^ 2 + (ν : ℂ) ^ 2) * (S + s))⁻¹ •
      ![(S - ((-s - e : ℝ) : ℂ)) * (S - e) * v 0 + (w : ℂ) * (S - e) * v 1 + (w : ℂ) * c * v 2,
        ((a : ℂ) * (S - e) + (c : ℂ) * d) * v 0 + S * (S - e) * v 1 + S * c * v 2,
        (d : ℂ) * (S - ((-s - e : ℝ) : ℂ)) * v 0 + (w : ℂ) * d * v 1 +
          (S * (S - ((-s - e : ℝ) : ℂ)) - (w : ℂ) * a) * v 2] := by
    intro S v
    simp only [res]; rw [hb]
    simp only [HopfThree.hopfRes, ← he, ← hcd, ← had, ← hdd, ← hw, ← hνd]
    rw [hp]
  have hz' : m.z = zClosed w c e s ν V := hz
  simp only [zClosed] at hz'
  have hS : ((((2 * ν : ℝ) : ℂ) * I) ^ 2 + (ν : ℂ) ^ 2) * (((2 * ν : ℝ) : ℂ) * I + (s : ℂ)) =
      ((-3 * ν ^ 2 : ℝ) : ℂ) * ((s : ℂ) + ((2 * ν : ℝ) : ℂ) * I) := by
    push_cast; linear_combination (8 * (ν : ℂ) ^ 3 * I + 4 * (ν : ℂ) ^ 2 * s) * Complex.I_sq
  have hS4 : ((((2 * (2 * ν) : ℝ) : ℂ) * I) ^ 2 + (ν : ℂ) ^ 2) *
      (((2 * (2 * ν) : ℝ) : ℂ) * I + (s : ℂ)) =
      ((-15 * ν ^ 2 : ℝ) : ℂ) * ((s : ℂ) + ((2 * (2 * ν) : ℝ) : ℂ) * I) := by
    push_cast; linear_combination (64 * (ν : ℂ) ^ 3 * I + 16 * (ν : ℂ) ^ 2 * s) * Complex.I_sq
  have hS0 : (((0 : ℂ)) ^ 2 + (ν : ℂ) ^ 2) * ((0 : ℂ) + (s : ℂ)) = ((ν ^ 2 * s : ℝ) : ℂ) := by
    push_cast; ring
  have hz0 := congrFun hz' 0
  have hz1 := congrFun hz' 1
  have hz2 := congrFun hz' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hz0 hz1 hz2
  have hw00 : m.w0 0 = (-w^(3:ℕ)*c^(3:ℕ)*γ*V^(2:ℕ) + w^(3:ℕ)*c^(2:ℕ)*e*α*V^(2:ℕ)
      + 2*w^(2:ℕ)*c*e^(3:ℕ)*β*V^(2:ℕ)
      + 2*w^(2:ℕ)*c*e^(2:ℕ)*s*β*V^(2:ℕ) - 6*w^(2:ℕ)*c*e*ν^(2:ℕ)*β*V^(2:ℕ)) /
      (36*s*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(6:ℕ)) := by
    simp only [w0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hZero, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
        Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hw01 : m.w0 1 = 0 := by
    simp only [w0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hZero, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
        Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
  have hw02 : m.w0 2 = (-w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*γ*V^(2:ℕ) - w^(2:ℕ)*c^(2:ℕ)*e*s*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ) + w^(2:ℕ)*c*e^(3:ℕ)*α*V^(2:ℕ)
      + w^(2:ℕ)*c*e^(2:ℕ)*s*α*V^(2:ℕ) + w^(2:ℕ)*c*e*ν^(2:ℕ)*α*V^(2:ℕ)
      + w^(2:ℕ)*c*s*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w*e^(5:ℕ)*β*V^(2:ℕ) + 4*w*e^(4:ℕ)*s*β*V^(2:ℕ)
      + 2*w*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) - 4*w*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) + 2*w*e*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 6*w*e*ν^(4:ℕ)*β*V^(2:ℕ) - 6*w*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (36*s*(s^(2:ℕ) + 4*ν^(2:ℕ))*ν^(6:ℕ)) := by
    simp only [w0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hZero, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
        Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hw10 : m.w1 0 = (((8*w*c*e*s*k*V + 4*w*c*s^(2:ℕ)*k*V - 16*w*c*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((2*w*c*e*s^(2:ℕ)*k*V - 8*w*c*e*ν^(2:ℕ)*k*V - 16*w*c*s*ν^(2:ℕ)*k*V) /
      (9*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(3:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w1]; rw [hres, hS]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz1, hDh, Complex.inv_re,
          Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hw11 : m.w1 1 = (((-4*c*e*s^(2:ℕ)*k*V + 16*c*e*ν^(2:ℕ)*k*V + 32*c*s*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((16*c*e*s*k*V + 8*c*s^(2:ℕ)*k*V - 32*c*ν^(2:ℕ)*k*V) /
      (9*ν*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w1]; rw [hres, hS]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz1, hDh, Complex.inv_re,
          Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hw12 : m.w1 2 = (((8*e^(3:ℕ)*s*k*V + 8*e^(2:ℕ)*s^(2:ℕ)*k*V + 8*e*s*ν^(2:ℕ)*k*V
      + 8*s^(2:ℕ)*ν^(2:ℕ)*k*V) /
      (9*ν^(2:ℕ)*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)) : ℝ) : ℂ) +
    (((2*e^(3:ℕ)*s^(2:ℕ)*k*V - 8*e^(3:ℕ)*ν^(2:ℕ)*k*V + 2*e^(2:ℕ)*s^(3:ℕ)*k*V
      - 8*e^(2:ℕ)*s*ν^(2:ℕ)*k*V + 2*e*s^(2:ℕ)*ν^(2:ℕ)*k*V - 8*e*ν^(4:ℕ)*k*V
      + 2*s^(3:ℕ)*ν^(2:ℕ)*k*V - 8*s*ν^(4:ℕ)*k*V) /
      (9*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(3:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w1]; rw [hres, hS]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hz1, hDh, Complex.inv_re,
          Complex.inv_im, Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hw20 : m.w2 0 = (((w^(3:ℕ)*c^(3:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ) - 20*w^(3:ℕ)*c^(3:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(3:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*α*V^(2:ℕ) + 20*w^(3:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 32*w^(3:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - 64*w^(3:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(3:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 40*w^(2:ℕ)*c*e^(3:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(4:ℕ)*β*V^(2:ℕ) + 72*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 64*w^(2:ℕ)*c*e^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 22*w^(2:ℕ)*c*e*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 136*w^(2:ℕ)*c*e*s*ν^(4:ℕ)*β*V^(2:ℕ) - 16*w^(2:ℕ)*c*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 128*w^(2:ℕ)*c*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 384*w^(2:ℕ)*c*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (540*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) : ℝ) : ℂ) +
    (((-2*w^(3:ℕ)*c^(3:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) + 4*w^(3:ℕ)*c^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      + 2*w^(3:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*α*V^(2:ℕ) - 4*w^(3:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*α*V^(2:ℕ)
      + w^(3:ℕ)*c^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ) - 20*w^(3:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 4*w^(2:ℕ)*c*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) - 8*w^(2:ℕ)*c*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 5*w^(2:ℕ)*c*e^(2:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) - 28*w^(2:ℕ)*c*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      + w^(2:ℕ)*c*e*s^(4:ℕ)*β*V^(2:ℕ) - 40*w^(2:ℕ)*c*e*ν^(4:ℕ)*β*V^(2:ℕ)
      + 26*w^(2:ℕ)*c*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 56*w^(2:ℕ)*c*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w2]; rw [hres, hS4]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [hTwo, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hw21 : m.w2 1 = (((8*w^(2:ℕ)*c^(3:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) - 16*w^(2:ℕ)*c^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 8*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*α*V^(2:ℕ) + 16*w^(2:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ) + 80*w^(2:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ)
      - 16*w*c*e^(3:ℕ)*s^(2:ℕ)*β*V^(2:ℕ) + 32*w*c*e^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 20*w*c*e^(2:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 112*w*c*e^(2:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 4*w*c*e*s^(4:ℕ)*β*V^(2:ℕ) + 160*w*c*e*ν^(4:ℕ)*β*V^(2:ℕ)
      - 104*w*c*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) - 224*w*c*s*ν^(4:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) : ℝ) : ℂ) +
    (((w^(2:ℕ)*c^(3:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ) - 20*w^(2:ℕ)*c^(3:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*α*V^(2:ℕ) + 20*w^(2:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*α*V^(2:ℕ)
      + 32*w^(2:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - 64*w^(2:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ)
      - 2*w*c*e^(3:ℕ)*s^(3:ℕ)*β*V^(2:ℕ) + 40*w*c*e^(3:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ)
      - 2*w*c*e^(2:ℕ)*s^(4:ℕ)*β*V^(2:ℕ) + 72*w*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 64*w*c*e^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 22*w*c*e*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 136*w*c*e*s*ν^(4:ℕ)*β*V^(2:ℕ) - 16*w*c*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 128*w*c*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 384*w*c*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w2]; rw [hres, hS4]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [hTwo, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hw22 : m.w2 2 = (((w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s^(3:ℕ)*γ*V^(2:ℕ)
      - 20*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      + w^(2:ℕ)*c^(2:ℕ)*e*s^(4:ℕ)*γ*V^(2:ℕ) + 12*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 64*w^(2:ℕ)*c^(2:ℕ)*e*ν^(4:ℕ)*γ*V^(2:ℕ) + 17*w^(2:ℕ)*c^(2:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      + 236*w^(2:ℕ)*c^(2:ℕ)*s*ν^(4:ℕ)*γ*V^(2:ℕ) - w^(2:ℕ)*c*e^(3:ℕ)*s^(3:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e^(3:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*e^(2:ℕ)*s^(4:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*e*s^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*e*s*ν^(4:ℕ)*α*V^(2:ℕ) - w^(2:ℕ)*c*s^(4:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      + 20*w^(2:ℕ)*c*s^(2:ℕ)*ν^(4:ℕ)*α*V^(2:ℕ) - 2*w*e^(5:ℕ)*s^(3:ℕ)*β*V^(2:ℕ)
      + 40*w*e^(5:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) - 4*w*e^(4:ℕ)*s^(4:ℕ)*β*V^(2:ℕ)
      + 48*w*e^(4:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 64*w*e^(4:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - 2*w*e^(3:ℕ)*s^(5:ℕ)*β*V^(2:ℕ) - 20*w*e^(3:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 48*w*e^(3:ℕ)*s*ν^(4:ℕ)*β*V^(2:ℕ) - 30*w*e^(2:ℕ)*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      - 8*w*e^(2:ℕ)*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 64*w*e^(2:ℕ)*ν^(6:ℕ)*β*V^(2:ℕ)
      - 2*w*e*s^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) - 18*w*e*s^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      + 8*w*e*s*ν^(6:ℕ)*β*V^(2:ℕ) - 26*w*s^(4:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - 56*w*s^(2:ℕ)*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (540*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) : ℝ) : ℂ) +
    (((-2*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s^(2:ℕ)*γ*V^(2:ℕ) + 4*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - w^(2:ℕ)*c^(2:ℕ)*e*s^(3:ℕ)*γ*V^(2:ℕ) - 16*w^(2:ℕ)*c^(2:ℕ)*e*s*ν^(2:ℕ)*γ*V^(2:ℕ)
      + w^(2:ℕ)*c^(2:ℕ)*s^(4:ℕ)*γ*V^(2:ℕ) + 10*w^(2:ℕ)*c^(2:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*γ*V^(2:ℕ)
      - 60*w^(2:ℕ)*c^(2:ℕ)*ν^(4:ℕ)*γ*V^(2:ℕ) + 2*w^(2:ℕ)*c*e^(3:ℕ)*s^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(3:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(2:ℕ)*s*ν^(2:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*e*s^(2:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e*ν^(4:ℕ)*α*V^(2:ℕ) + 2*w^(2:ℕ)*c*s^(3:ℕ)*ν^(2:ℕ)*α*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*s*ν^(4:ℕ)*α*V^(2:ℕ) + 4*w*e^(5:ℕ)*s^(2:ℕ)*β*V^(2:ℕ)
      - 8*w*e^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 7*w*e^(4:ℕ)*s^(3:ℕ)*β*V^(2:ℕ)
      + 4*w*e^(4:ℕ)*s*ν^(2:ℕ)*β*V^(2:ℕ) + 2*w*e^(3:ℕ)*s^(4:ℕ)*β*V^(2:ℕ)
      + 24*w*e^(3:ℕ)*s^(2:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ) + 16*w*e^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ)
      - w*e^(2:ℕ)*s^(5:ℕ)*β*V^(2:ℕ) + 15*w*e^(2:ℕ)*s^(3:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 28*w*e^(2:ℕ)*s*ν^(4:ℕ)*β*V^(2:ℕ) + 2*w*e*s^(4:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 20*w*e*s^(2:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 24*w*e*ν^(6:ℕ)*β*V^(2:ℕ) - w*s^(5:ℕ)*ν^(2:ℕ)*β*V^(2:ℕ)
      + 8*w*s^(3:ℕ)*ν^(4:ℕ)*β*V^(2:ℕ) + 24*w*s*ν^(6:ℕ)*β*V^(2:ℕ)) /
      (135*(s^(2:ℕ) + 16*ν^(2:ℕ))*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(5:ℕ)) : ℝ) : ℂ) * I := by
    simp only [w2]; rw [hres, hS4]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    apply Complex.ext <;>
      simp [hTwo, hz0, hz2, hK1δ, hK1E, hK4δ, Complex.inv_re, Complex.inv_im,
          Complex.normSq_apply, Complex.div_re, Complex.div_im, pow_two, ha', hd',
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow] <;>
      field_simp <;> ring
  have hh3c0 : m.h3c 0 = 0 := rfl
  have hkyC00 : m.kyC (m.z 0) 0 = (-2*w^(2:ℕ)*c^(2:ℕ)*e*k*V^(2:ℕ) - 2*w^(2:ℕ)*c^(2:ℕ)*s*k*V^(2:ℕ)) /
      (27*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) := by
    simp only [kyC]; rw [hz0, hw10]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hz0, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re,
        Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hkyC02 : m.kyC (m.z 0) 2 = (-2*w*c*e^(3:ℕ)*k*V^(2:ℕ) - 2*w*c*e^(2:ℕ)*s*k*V^(2:ℕ)
      - 2*w*c*e*ν^(2:ℕ)*k*V^(2:ℕ)
      - 2*w*c*s*ν^(2:ℕ)*k*V^(2:ℕ)) /
      (27*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) := by
    simp only [kyC]; rw [hz0, hw12]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hz0, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re,
        Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hkyC20 : m.kyC (m.z 2) 0 = (-2*w*c*e^(3:ℕ)*k*V^(2:ℕ) - 6*w*c*e^(2:ℕ)*s*k*V^(2:ℕ)
      - 4*w*c*e*s^(2:ℕ)*k*V^(2:ℕ)
      + 14*w*c*e*ν^(2:ℕ)*k*V^(2:ℕ) + 14*w*c*s*ν^(2:ℕ)*k*V^(2:ℕ)) /
      (27*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) := by
    simp only [kyC]; rw [hz2, hw10]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hz2, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re,
        Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hh3c1 : m.h3c 1 = (2*w^(2:ℕ)*c^(2:ℕ)*e*α*k*V^(2:ℕ) + 2*w^(2:ℕ)*c^(2:ℕ)*s*α*k*V^(2:ℕ)
      + 4*w*c*e^(3:ℕ)*β*k*V^(2:ℕ) + 8*w*c*e^(2:ℕ)*s*β*k*V^(2:ℕ) + 4*w*c*e*s^(2:ℕ)*β*k*V^(2:ℕ)
      - 12*w*c*e*ν^(2:ℕ)*β*k*V^(2:ℕ) - 12*w*c*s*ν^(2:ℕ)*β*k*V^(2:ℕ)) /
      (27*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) := by
    simp only [h3c, Matrix.cons_val_one, Matrix.head_cons]
    rw [hkyC00, hkyC02, hkyC20, hw01]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hz0, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re,
        Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hh3c2 : m.h3c 2 = (2*w^(2:ℕ)*c^(2:ℕ)*e*γ*k*V^(2:ℕ) + 2*w^(2:ℕ)*c^(2:ℕ)*s*γ*k*V^(2:ℕ)) /
      (27*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(4:ℕ)) := by
    simp only [h3c, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hkyC00]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hz0, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.div_re,
        Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hv00 : m.v0 0 = (2*w^(3:ℕ)*c^(3:ℕ)*e*γ*k*V^(2:ℕ) + 2*w^(3:ℕ)*c^(3:ℕ)*s*γ*k*V^(2:ℕ)
      - 2*w^(3:ℕ)*c^(2:ℕ)*e^(2:ℕ)*α*k*V^(2:ℕ) - 2*w^(3:ℕ)*c^(2:ℕ)*e*s*α*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(4:ℕ)*β*k*V^(2:ℕ) - 8*w^(2:ℕ)*c*e^(3:ℕ)*s*β*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*β*k*V^(2:ℕ) + 12*w^(2:ℕ)*c*e^(2:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ)
      + 12*w^(2:ℕ)*c*e*s*ν^(2:ℕ)*β*k*V^(2:ℕ)) /
      (27*s*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) := by
    simp only [v0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hh3c0, hh3c1, hh3c2, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
        Complex.div_re, Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  have hv01 : m.v0 1 = 0 := by
    simp only [v0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hh3c0, hh3c1, hh3c2, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
        Complex.div_re, Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
  have hv02 : m.v0 2 = (2*w^(2:ℕ)*c^(2:ℕ)*e^(3:ℕ)*γ*k*V^(2:ℕ)
      + 4*w^(2:ℕ)*c^(2:ℕ)*e^(2:ℕ)*s*γ*k*V^(2:ℕ)
      + 2*w^(2:ℕ)*c^(2:ℕ)*e*s^(2:ℕ)*γ*k*V^(2:ℕ) + 2*w^(2:ℕ)*c^(2:ℕ)*e*ν^(2:ℕ)*γ*k*V^(2:ℕ)
      + 2*w^(2:ℕ)*c^(2:ℕ)*s*ν^(2:ℕ)*γ*k*V^(2:ℕ) - 2*w^(2:ℕ)*c*e^(4:ℕ)*α*k*V^(2:ℕ)
      - 4*w^(2:ℕ)*c*e^(3:ℕ)*s*α*k*V^(2:ℕ) - 2*w^(2:ℕ)*c*e^(2:ℕ)*s^(2:ℕ)*α*k*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*e^(2:ℕ)*ν^(2:ℕ)*α*k*V^(2:ℕ) - 4*w^(2:ℕ)*c*e*s*ν^(2:ℕ)*α*k*V^(2:ℕ)
      - 2*w^(2:ℕ)*c*s^(2:ℕ)*ν^(2:ℕ)*α*k*V^(2:ℕ) - 4*w*e^(6:ℕ)*β*k*V^(2:ℕ)
      - 12*w*e^(5:ℕ)*s*β*k*V^(2:ℕ) - 12*w*e^(4:ℕ)*s^(2:ℕ)*β*k*V^(2:ℕ)
      + 8*w*e^(4:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ) - 4*w*e^(3:ℕ)*s^(3:ℕ)*β*k*V^(2:ℕ)
      + 12*w*e^(3:ℕ)*s*ν^(2:ℕ)*β*k*V^(2:ℕ) + 12*w*e^(2:ℕ)*ν^(4:ℕ)*β*k*V^(2:ℕ)
      - 4*w*e*s^(3:ℕ)*ν^(2:ℕ)*β*k*V^(2:ℕ) + 24*w*e*s*ν^(4:ℕ)*β*k*V^(2:ℕ)
      + 12*w*s^(2:ℕ)*ν^(4:ℕ)*β*k*V^(2:ℕ)) /
      (27*s*(s^(2:ℕ) + 4*ν^(2:ℕ))^(2:ℕ)*ν^(6:ℕ)) := by
    simp only [v0]; rw [hres, hS0]
    try simp only [← he, ← hcd, ← had, ← hdd, ← hw, ← hV, ← hνd, ← hs, ← hk, ← hα, ← hβ', ← hγ',
      ← hα₂, ← hβ₂, ← hγ₂, ← hα₃]
    simp [hh3c0, hh3c1, hh3c2, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
        Complex.div_re, Complex.div_im, pow_two,
        ha', hd', Complex.real_smul, hK1δ, hK1E, hK4δ, hK1δδ, hK1δE, hK4δδ, hK1δδδ, hDh,
        -Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_add,
        -Complex.ofReal_sub, -Complex.ofReal_inv, -Complex.ofReal_pow]
    all_goals try field_simp
    all_goals ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp only [w0Closed, w1Closed, w2Closed, v0Closed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    assumption

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
