import theorem.ParametricResonance.Precursor
import theorem.Periodic.FrequencyConversion

/-! # Harmonic channels of the half-frequency precursor

## Title
Harmonic channels of the half-frequency precursor (`H_k(Ω/2)` by Floquet harmonics).

## Scope
For a continuous `T`-periodic linear system `ẋ = A(t) x + e^{iωt} b(t)` and any global solution
with `T`-periodic profile `p(t) = e^{−iωt} x(t)`, the harmonic channel `k` of the profile is
split exactly into a modal part `(z − μ)⁻¹ 𝓜_k V W g` (the resonant `1/(z − μ)` channel of the
precursor, `z = e^{iωT}`), a free remainder `𝓜_k (x(0) − V W x(0))` and the Fourier coefficient
of the forced part. The Floquet harmonics `𝓜_k(ω)` are the Fourier coefficients of
`t ↦ e^{−iωt} Φ(t, 0)`; they are independent of the forcing.

## Source
IEEE PES TR-110 (2023), forced oscillations and resonance with periodic operating points;
ENTSO-E/WindEurope TG FO Report (2026), forced oscillations and half-frequency precursors.

## Results
* `floquetHarmonic`: the Floquet harmonics `𝓜_k(ω)`.
* `fourierCoeffOn_free`: `c_k(e^{−iωt} Φ(t, 0) x₀) = 𝓜_k x₀`.
* `emp_channel_decomposition`: the exact channel decomposition
  `c_k(p) = (z − μ)⁻¹ 𝓜_k V W g + 𝓜_k (x(0) − V W x(0)) + c_k(q)` for every EMP response.

## Corrections
* The relation `H_k u = (z − μ)⁻¹ 𝓜_k P g + O(1)` is stated here as an exact identity with the
  remainder written out; the explicit `O(1)` constant is
  `PrecursorChannelBounds.emp_channel_bounds`.
* The uniform-in-`ε` form of `FrequencyConversion.conversion_first_order` is
  `Periodic.FrequencyConversionUniform.conversion_first_order_uniform`; the noise version (the
  half-frequency spectrum of the stroboscopic mode coordinate growing like `1/|1 + μ_c|²`) is
  `ModeMeterSpectrum.half_frequency_spectrum`; the continuous-time period-averaged spectrum of
  the Floquet mode coordinate (exact, `(2/(π(1 + μ)²)) ∫₀ᵀ g sin(πt/T)`) is
  `AveragedSpectrum.half_frequency_avg_spectrum`.
-/

noncomputable section
namespace powerlib.ParametricResonance.PrecursorChannels

open Set Matrix Function Complex
open powerlib.Periodic (monodromy transition)
open powerlib.Periodic.HarmonicTransfer
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ}
variable {m : Type*} [Fintype m]

/-- The **Floquet harmonics** `𝓜_k(ω)`: the `k`-th Fourier coefficient over `[0, T]` of the
modulated transition matrix `t ↦ e^{−iωt} Φ(t, 0)`. The free part `Φ(t, 0) x₀` of a response
contributes `𝓜_k x₀` to the harmonic channel `k` of its profile. -/
def floquetHarmonic (hT : 0 < T) (A : ℝ → Matrix X X ℝ) (ω : ℝ) (k : ℤ) : Matrix X X ℂ :=
  fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • Linear.complexify (transition A t 0)) k

@[tmio T, powerlib_foundation] private theorem continuous_ctransition (hA : Continuous A) :
    Continuous fun t => Linear.complexify (transition A t 0) := by
  have h : Continuous fun t => transition A t 0 :=
    continuous_iff_continuousAt.2 fun t => (Dynamics.stm_hasDerivAt hA t 0).continuousAt
  exact h.matrix_map Complex.continuous_ofReal

/-- The channel `k` of the free part: `c_k(t ↦ e^{−iωt} Φ(t, 0) x₀) = 𝓜_k x₀`. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_free (hT : 0 < T) (hA : Continuous A)
    (ω : ℝ) (x₀ : X → ℂ) (k : ℤ) :
    fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) •
      (Linear.complexify (transition A t 0) *ᵥ x₀)) k = floquetHarmonic hT A ω k *ᵥ x₀ := by
  have hf : Continuous fun x : ℝ => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have hF : Continuous fun t => cexp (-(↑(ω * t) * I)) • Linear.complexify (transition A t 0) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).neg).smul
      (continuous_ctransition hA)
  set L : Matrix X X ℂ →L[ℂ] (X → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N => N *ᵥ x₀
        map_add' := fun N N' => Matrix.add_mulVec N N' x₀
        map_smul' := fun c N => Matrix.smul_mulVec c N x₀ } with hL
  have hLv : ∀ N, L N = N *ᵥ x₀ := fun N => rfl
  have hc := L.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := T)
    (f := fun x => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) •
      (cexp (-(↑(ω * x) * I)) • Linear.complexify (transition A x 0)))
    ((hf.smul hF).intervalIntegrable 0 T)
  rw [floquetHarmonic, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, ← hLv,
    L.map_smul_of_tower]
  congr 1
  refine Eq.trans ?_ hc
  congr 1
  funext x
  refine Eq.trans ?_ (hLv _).symm
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- **Channel decomposition of every EMP response.** Let `x` be a global solution of
`ẋ = A(t) x + e^{iωt} b(t)` with `T`-periodic profile `p(t) = e^{−iωt} x(t)`, `z = e^{iωT}`, `μ`
a multiplier with left eigenvectors `W` (`W M = μW`), `V` any matrix (the projector
`P = V W` when `W V = 1`), `z ≠ μ`, and
`g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`. Then for every harmonic `k`:
`c_k(p) = (z − μ)⁻¹ 𝓜_k V W g + 𝓜_k (x(0) − V W x(0)) + c_k(q)`,
`q(t) = e^{−iωt}(x(t) − Φ(t, 0) x(0))` the forced part of the profile. -/
@[tmio T, powerlib_foundation] theorem emp_channel_decomposition (hT : 0 < T)
    (hA : Continuous A) (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b)
    (hbP : Periodic b T) {ω : ℝ} {μ : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W)
    (hz : cexp (↑(ω * T) * I) ≠ μ) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) (k : ℤ) :
    fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k =
      (cexp (↑(ω * T) * I) - μ)⁻¹ • (floquetHarmonic hT A ω k *ᵥ (V *ᵥ (W *ᵥ
        cperiodForcing A (empInput ω b) T))) +
      floquetHarmonic hT A ω k *ᵥ (x 0 - (V * W) *ᵥ x 0) +
      fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) •
        (x t - Linear.complexify (transition A t 0) *ᵥ x 0)) k := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have he : Continuous fun t : ℝ => cexp (-(↑(ω * t) * I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const).neg
  have h1c : Continuous fun t => cexp (-(↑(ω * t) * I)) •
      (Linear.complexify (transition A t 0) *ᵥ x 0) :=
    he.smul ((continuous_ctransition hA).matrix_mulVec continuous_const)
  have h2c : Continuous fun t => cexp (-(↑(ω * t) * I)) •
      (x t - Linear.complexify (transition A t 0) *ᵥ x 0) :=
    he.smul (hxc.sub ((continuous_ctransition hA).matrix_mulVec continuous_const))
  have hsplit : (fun t => cexp (-(↑(ω * t) * I)) • x t) = fun t =>
      cexp (-(↑(ω * t) * I)) • (Linear.complexify (transition A t 0) *ᵥ x 0) +
      cexp (-(↑(ω * t) * I)) • (x t - Linear.complexify (transition A t 0) *ᵥ x 0) := by
    funext t; rw [← smul_add, add_sub_cancel]
  have hmodal := Precursor.emp_modal hA hP hb hbP hWM hx hper
  have hWx : W *ᵥ x 0 = (cexp (↑(ω * T) * I) - μ)⁻¹ •
      (W *ᵥ cperiodForcing A (empInput ω b) T) := by
    simp only [cperiodForcing, empInput]
    rw [← hmodal, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hz),
      one_smul]
  rw [hsplit, Periodic.FrequencyConversion.fourierCoeffOn_add hT h1c h2c, fourierCoeffOn_free hT hA]
  congr 1
  have hx0 : x 0 = V *ᵥ (W *ᵥ x 0) + (x 0 - (V * W) *ᵥ x 0) := by
    rw [Matrix.mulVec_mulVec]; abel
  conv_lhs => rw [hx0]
  rw [Matrix.mulVec_add, hWx, Matrix.mulVec_smul, Matrix.mulVec_smul]

end PrecursorChannels
end powerlib.ParametricResonance
