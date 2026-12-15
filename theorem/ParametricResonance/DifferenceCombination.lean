import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import theorem.Attributes
import theorem.ParametricResonance.CombinationTongue

/-! # Difference-type combinations do not resonate when the energy is definite

## Title
The Krein dichotomy of combination resonance at first order in the pump depth: a slow flow that
preserves a positive-definite energy form keeps its exponents on the imaginary axis (multipliers
on the unit circle); the difference-type slow flow preserves the definite form
`ω₁|a₁|² + ω₂|a₂|²`, the sum-type one only the indefinite form `ω₁|a₁|² − ω₂|a₂|²` and resonates.

## Scope
* Generic part: complex matrices `S`, `U`, `H` on `ℂ^X` (finite `X`), `H` Hermitian positive
  definite (Mathlib `Matrix.PosDef`). `Sᴴ H + H S = 0` says that `a ↦ aᴴ H a` is conserved by
  `ȧ = S a`; `Uᴴ H U = H` that it is preserved by the map `U` (for example a monodromy matrix).
* Two-mode part: two oscillators `q̈ᵢ + ωᵢ² qᵢ + ε κ cos(Ωt) qⱼ = 0` (`i ≠ j`, `ωᵢ > 0`) have the
  definite energy `Σ (q̇ᵢ² + ωᵢ² qᵢ²)/2` at `ε = 0`. Writing `qᵢ = aᵢ e^{iωᵢt} + c.c.` and keeping
  the resonant terms at first order in `ε` gives, with `β = εκ/4` and the detuning `σ`, the
  rotating-frame slow flows `diffSlow σ β ω₁ ω₂` (`Ω = ω₁ − ω₂ + σ`, unknowns `(a₁, a₂)`) and
  `sumSlow σ β ω₁ ω₂` (`Ω = ω₁ + ω₂ + σ`, unknowns `(a₁, ā₂)`). The averaging step from the
  oscillators to the slow flows is not formalized here: the statements are about the slow
  flows, linear in `ε` through `β`. At `σ = 0` it is formalized in `CombinationOscillators`.
* Generic linear-systems mathematics; no model family, no measured record (Rules §2a).

## Source
V. A. Yakubovich and V. M. Starzhinskii, *Linear Differential Equations with Periodic
Coefficients* (1975), Ch. III (strong stability, Krein's theorem on combination resonance:
`ω₁ + ω₂` resonates, `ω₁ − ω₂` does not, for definite Hamiltonian energy); A. H. Nayfeh and
D. T. Mook, *Nonlinear Oscillations* (1979), §5.4 (combination resonances of the sum and
difference types); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5;
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (frequency coupling
`f ± f_pump` in converter-dominated systems); `ParametricResonance.CombinationSignature`.

## Results
* `re_eq_zero_of_eig` — `H > 0`, `Sᴴ H + H S = 0`: every eigenvalue of `S` is imaginary.
* `norm_eq_one_of_eig` — `H > 0`, `Uᴴ H U = H`: every eigenvalue of `U` has modulus one.
* `diffSlow`, `sumSlow`, `energyForm` — the two slow flows and the diagonal form
  `diag(c₁, c₂)`; `diffSlow_eq_slowMatrix`, `sumSlow_eq_slowMatrix` — both are undamped instances
  of the general slow flow `Combination.slowMatrix` with `c₁c₂ = ∓4β²/(ω₁ω₂)`, the undamped
  setting of `Combination.undamped_re_eq_zero` and `Combination.undamped_unstable_iff_real`.
* `diffSlow_conserves` — `diffSlowᴴ diag(ω₁, ω₂) + diag(ω₁, ω₂) diffSlow = 0`;
  `sumSlow_conserves` — the same with the indefinite `diag(ω₁, −ω₂)` (Manley–Rowe).
* `difference_no_resonance` — `ωᵢ > 0`: every exponent of the difference-type slow flow is
  imaginary for every detuning `σ` and every depth `β`, so every slow multiplier `e^{λT}` lies on
  the unit circle.
* `difference_energy` — along every solution of the difference-type slow flow
  `ω₁|a₁|² + ω₂|a₂|²` is constant; hence `|aᵢ(t)|² ≤ (ω₁|a₁(0)|² + ω₂|a₂(0)|²)/ωᵢ`: no growth.
* `sum_resonance` — `σ²/4 < β²/(ω₁ω₂)`: the sum-type slow flow has the real exponent
  `ν = √(β²/(ω₁ω₂) − σ²/4) > 0` with an explicit eigenvector, hence the growing solution
  `e^{νt} v` and the slow multiplier `e^{νT} > 1`.

## Corrections
* Closes the "Open" bullet of `CombinationSignature` at the level of the first-order slow flow:
  the definite energy form forbids difference-type resonance (`difference_no_resonance`,
  `difference_energy`), while the sum type resonates inside `|σ| < 2|β|/√(ω₁ω₂)`
  (`sum_resonance`). The statement for the full time-periodic system (the multipliers of the
  oscillators stay on the unit circle up to `O(ε²)` near `Ω = ω₁ − ω₂`) needs the averaging
  theorem from the oscillators to the slow flow. The generic step is in
  `SemisimpleVerdict` (the Floquet verdict at a semisimple multiplier from the compressed
  first-order monodromy, `definite_no_first_order_growth`); its instance at these oscillators
  (`σ = 0`) is `CombinationOscillators`: the compressed first-order monodromy is `eT` times
  `diffSlow 0 (κ/4) ω₁ ω₂` (resp. `sumSlow`), so the full system has no first-order growth at
  `Ω = ω₁ − ω₂` and grows at first order at `Ω = ω₁ + ω₂`.
-/

noncomputable section
namespace powerlib.ParametricResonance.DifferenceCombination

open Complex Matrix ComplexConjugate
open scoped ComplexOrder

variable {X : Type*} [Fintype X]

/-- **Definite conserved form: imaginary exponents.** If `H` is Hermitian positive definite and
`Sᴴ H + H S = 0`, every eigenvalue `λ` of `S` has `Re λ = 0`. -/
@[tmio T, powerlib_foundation] theorem re_eq_zero_of_eig {H S : Matrix X X ℂ} (hH : H.PosDef)
    (hS : Sᴴ * H + H * S = 0) {l : ℂ} {v : X → ℂ} (hv : v ≠ 0) (hSv : S *ᵥ v = l • v) :
    l.re = 0 := by
  set q := star v ⬝ᵥ (H *ᵥ v) with hq
  have hpos : 0 < q := hH.dotProduct_mulVec_pos hv
  have h0 : star v ⬝ᵥ ((Sᴴ * H + H * S) *ᵥ v) = 0 := by rw [hS, zero_mulVec, dotProduct_zero]
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Sᴴ,
    ← star_mulVec, hSv, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, ← hq] at h0
  simp only [smul_eq_mul] at h0
  have h1 : (star l + l) * q = 0 := by rw [add_mul]; exact h0
  have hq0 : q ≠ 0 := hpos.ne'
  have h2 : star l + l = 0 := (mul_eq_zero.1 h1).resolve_right hq0
  have h3 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h3
  linarith

/-- **Definite preserved form: multipliers on the unit circle.** If `H` is Hermitian positive
definite and `Uᴴ H U = H`, every eigenvalue `μ` of `U` has `|μ| = 1`. -/
@[tmio T, powerlib_foundation] theorem norm_eq_one_of_eig {H U : Matrix X X ℂ} (hH : H.PosDef)
    (hU : Uᴴ * H * U = H) {μ : ℂ} {v : X → ℂ} (hv : v ≠ 0) (hUv : U *ᵥ v = μ • v) :
    ‖μ‖ = 1 := by
  set q := star v ⬝ᵥ (H *ᵥ v) with hq
  have hpos : 0 < q := hH.dotProduct_mulVec_pos hv
  have h0 : star v ⬝ᵥ ((Uᴴ * H * U) *ᵥ v) = q := by rw [hU]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Uᴴ, ← star_mulVec, hUv,
    mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, ← hq] at h0
  simp only [smul_eq_mul, Complex.star_def] at h0
  have h1 : (conj μ * μ - 1) * q = 0 := by linear_combination h0
  have h2 : conj μ * μ = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hpos.ne')
  rw [Complex.conj_mul'] at h2
  have h3 : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h2
  have := norm_nonneg μ
  nlinarith

/-- The diagonal form `diag(c₁, c₂)` on `ℂ²`. -/
def energyForm (c₁ c₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(c₁ : ℂ), (c₂ : ℂ)]

/-- The rotating-frame slow flow of the difference-type combination `Ω = ω₁ − ω₂ + σ`
(`β = εκ/4`): `ȧ₁ = −(iσ/2) a₁ + (iβ/ω₁) a₂`, `ȧ₂ = (iβ/ω₂) a₁ + (iσ/2) a₂`. -/
def diffSlow (σ β ω₁ ω₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((σ / 2 : ℝ) : ℂ) * I, ((β / ω₁ : ℝ) : ℂ) * I; ((β / ω₂ : ℝ) : ℂ) * I, ((σ / 2 : ℝ) : ℂ) * I]

/-- The rotating-frame slow flow of the sum-type combination `Ω = ω₁ + ω₂ + σ` (`β = εκ/4`), in
the unknowns `(a₁, ā₂)`: `ȧ₁ = −(iσ/2) a₁ + (iβ/ω₁) ā₂`, `(ā₂)˙ = −(iβ/ω₂) a₁ + (iσ/2) ā₂`. -/
def sumSlow (σ β ω₁ ω₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((σ / 2 : ℝ) : ℂ) * I, ((β / ω₁ : ℝ) : ℂ) * I; -(((β / ω₂ : ℝ) : ℂ) * I),
    ((σ / 2 : ℝ) : ℂ) * I]

/-- `diffSlow` is the undamped slow-flow matrix `Combination.slowMatrix` (`σ_l = σ_m = 0`,
detuning `σ`, `ε = 1`) with `c₁ = 2jβ/ω₁`, `c₂ = 2jβ/ω₂`, so `c₁c₂ = −4β²/(ω₁ω₂) ≤ 0`
for `ω₁ω₂ > 0`. -/
@[tmio T, powerlib_foundation] theorem diffSlow_eq_slowMatrix (σ β ω₁ ω₂ : ℝ) :
    diffSlow σ β ω₁ ω₂ = Combination.slowMatrix 0 0 σ 1 (2 * ((β / ω₁ : ℝ) : ℂ) * I)
      (2 * ((β / ω₂ : ℝ) : ℂ) * I) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diffSlow, Combination.slowMatrix] <;> ring

/-- `sumSlow` is the undamped slow-flow matrix `Combination.slowMatrix` (`σ_l = σ_m = 0`,
detuning `σ`, `ε = 1`) with `c₁ = 2jβ/ω₁`, `c₂ = −2jβ/ω₂`, so `c₁c₂ = 4β²/(ω₁ω₂)`. -/
@[tmio T, powerlib_foundation] theorem sumSlow_eq_slowMatrix (σ β ω₁ ω₂ : ℝ) :
    sumSlow σ β ω₁ ω₂ = Combination.slowMatrix 0 0 σ 1 (2 * ((β / ω₁ : ℝ) : ℂ) * I)
      (-(2 * ((β / ω₂ : ℝ) : ℂ) * I)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sumSlow, Combination.slowMatrix] <;> ring

/-- The difference-type slow flow conserves the definite form `ω₁|a₁|² + ω₂|a₂|²`. -/
@[tmio T, powerlib_foundation] theorem diffSlow_conserves (σ β : ℝ) {ω₁ ω₂ : ℝ} (h₁ : ω₁ ≠ 0)
    (h₂ : ω₂ ≠ 0) :
    (diffSlow σ β ω₁ ω₂)ᴴ * energyForm ω₁ ω₂ + energyForm ω₁ ω₂ * diffSlow σ β ω₁ ω₂ = 0 := by
  have h₁' : (ω₁ : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (ω₂ : ℂ) ≠ 0 := by exact_mod_cast h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diffSlow, energyForm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      map_ofNat] <;>
    field_simp <;> ring

/-- The sum-type slow flow conserves only the indefinite form `ω₁|a₁|² − ω₂|a₂|²`. -/
@[tmio T, powerlib_foundation] theorem sumSlow_conserves (σ β : ℝ) {ω₁ ω₂ : ℝ} (h₁ : ω₁ ≠ 0)
    (h₂ : ω₂ ≠ 0) :
    (sumSlow σ β ω₁ ω₂)ᴴ * energyForm ω₁ (-ω₂) + energyForm ω₁ (-ω₂) * sumSlow σ β ω₁ ω₂ =
      0 := by
  have h₁' : (ω₁ : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (ω₂ : ℂ) ≠ 0 := by exact_mod_cast h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sumSlow, energyForm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      map_ofNat] <;>
    field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem energyForm_posDef {c₁ c₂ : ℝ} (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) : (energyForm c₁ c₂).PosDef := by
  unfold energyForm
  rw [posDef_diagonal_iff]
  intro i
  fin_cases i <;> simpa using Complex.zero_lt_real.mpr ‹_›

/-- **Difference-type combinations do not resonate (definite energy).** For `ω₁, ω₂ > 0`, every
detuning `σ` and every depth `β`, every eigenvalue `λ` of the difference-type slow flow is
imaginary, and the slow multiplier `e^{λT}` over any time `T` lies on the unit circle. -/
@[tmio T, powerlib_foundation] theorem difference_no_resonance (σ β : ℝ) {ω₁ ω₂ : ℝ}
    (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) {l : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hSv : diffSlow σ β ω₁ ω₂ *ᵥ v = l • v) (T : ℝ) :
    l.re = 0 ∧ ‖cexp (l * T)‖ = 1 := by
  have hre := re_eq_zero_of_eig (energyForm_posDef h₁ h₂)
    (diffSlow_conserves σ β h₁.ne' h₂.ne') hv hSv
  refine ⟨hre, ?_⟩
  rw [Complex.norm_exp]
  simp [hre]

/-- **No growth along the difference-type slow flow.** Along every solution of
`ȧ₁ = −(iσ/2) a₁ + (iβ/ω₁) a₂`, `ȧ₂ = (iβ/ω₂) a₁ + (iσ/2) a₂` (`ω₁, ω₂ > 0`), the energy
`ω₁|a₁|² + ω₂|a₂|²` is constant, so `|aᵢ(t)|² ≤ (ω₁|a₁(0)|² + ω₂|a₂(0)|²)/ωᵢ` for all `t`. -/
@[tmio T, powerlib_foundation] theorem difference_energy (σ β : ℝ) {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁)
    (h₂ : 0 < ω₂) {a₁ a₂ : ℝ → ℂ}
    (ha₁ : ∀ t, HasDerivAt a₁ (-((σ / 2 : ℝ) : ℂ) * I * a₁ t + ((β / ω₁ : ℝ) : ℂ) * I * a₂ t) t)
    (ha₂ : ∀ t, HasDerivAt a₂ (((β / ω₂ : ℝ) : ℂ) * I * a₁ t + ((σ / 2 : ℝ) : ℂ) * I * a₂ t) t)
    (t : ℝ) :
    ω₁ * ‖a₁ t‖ ^ 2 + ω₂ * ‖a₂ t‖ ^ 2 = ω₁ * ‖a₁ 0‖ ^ 2 + ω₂ * ‖a₂ 0‖ ^ 2 ∧
      ‖a₁ t‖ ^ 2 ≤ (ω₁ * ‖a₁ 0‖ ^ 2 + ω₂ * ‖a₂ 0‖ ^ 2) / ω₁ ∧
      ‖a₂ t‖ ^ 2 ≤ (ω₁ * ‖a₁ 0‖ ^ 2 + ω₂ * ‖a₂ 0‖ ^ 2) / ω₂ := by
  have h₁' : (ω₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (ω₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  set E : ℝ → ℂ := fun t => (ω₁ : ℂ) * (conj (a₁ t) * a₁ t) + (ω₂ : ℂ) * (conj (a₂ t) * a₂ t)
    with hE
  have hd : ∀ t, HasDerivAt E 0 t := fun t => by
    have c₁ := (ha₁ t).star
    have c₂ := (ha₂ t).star
    refine ((((c₁.mul (ha₁ t)).const_mul (ω₁ : ℂ)).add
      ((c₂.mul (ha₂ t)).const_mul (ω₂ : ℂ)))).congr_deriv ?_
    simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  simp only [hE, Complex.conj_mul'] at hconst
  have hreal : ω₁ * ‖a₁ t‖ ^ 2 + ω₂ * ‖a₂ t‖ ^ 2 = ω₁ * ‖a₁ 0‖ ^ 2 + ω₂ * ‖a₂ 0‖ ^ 2 := by
    exact_mod_cast hconst
  refine ⟨hreal, ?_, ?_⟩
  · rw [le_div_iff₀ h₁, ← hreal]
    nlinarith [sq_nonneg ‖a₂ t‖]
  · rw [le_div_iff₀ h₂, ← hreal]
    nlinarith [sq_nonneg ‖a₁ t‖]

/-- **Sum-type combinations resonate.** For `ω₁, ω₂ > 0` and `σ²/4 < β²/(ω₁ω₂)`, the sum-type
slow flow has the real eigenvalue `ν = √(β²/(ω₁ω₂) − σ²/4) > 0` with the eigenvector
`v = (iβ/ω₁, iσ/2 + ν)`; `a(t) = e^{νt} v` solves the slow flow and grows. -/
@[tmio T, powerlib_foundation] theorem sum_resonance {σ β ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁)
    (h₂ : 0 < ω₂) (hres : σ ^ 2 / 4 < β ^ 2 / (ω₁ * ω₂)) :
    0 < √(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) ∧
      ![((β / ω₁ : ℝ) : ℂ) * I, ((σ / 2 : ℝ) : ℂ) * I + (√(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) : ℂ)] ≠
        0 ∧
      sumSlow σ β ω₁ ω₂ *ᵥ ![((β / ω₁ : ℝ) : ℂ) * I,
          ((σ / 2 : ℝ) : ℂ) * I + (√(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) : ℂ)] =
        (√(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) : ℂ) • ![((β / ω₁ : ℝ) : ℂ) * I,
          ((σ / 2 : ℝ) : ℂ) * I + (√(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) : ℂ)] := by
  set ν := √(β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4) with hν
  have hpos : 0 < β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4 := by linarith
  have hν0 : 0 < ν := Real.sqrt_pos.mpr hpos
  have hν2 : ν ^ 2 = β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4 := Real.sq_sqrt hpos.le
  have hν2' : (ν : ℂ) ^ 2 = ((β ^ 2 / (ω₁ * ω₂) - σ ^ 2 / 4 : ℝ) : ℂ) := by exact_mod_cast hν2
  have h₁' : (ω₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (ω₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  refine ⟨hν0, fun h => ?_, ?_⟩
  · have := congrArg (fun f => (f 1).re) h
    simp at this
    linarith
  · ext i
    fin_cases i
    · simp [sumSlow, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [sumSlow, mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at hν2'
      have hI : I * I = -1 := Complex.I_mul_I
      have e : (ν : ℂ) ^ 2 * ((ω₁ : ℂ) * ω₂ * 4) = 4 * (β : ℂ) ^ 2 - (σ : ℂ) ^ 2 * ω₁ * ω₂ := by
        rw [hν2']; field_simp
      field_simp
      linear_combination (-4 * (β : ℂ) ^ 2 + ω₁ * ω₂ * σ ^ 2) * hI - e

end powerlib.ParametricResonance.DifferenceCombination
