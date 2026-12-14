import theorem.ParametricResonance.ModeMeter

/-! # The half-frequency spectrum of a noise-driven periodic system near a flip multiplier

## Title
Ambient precursor: the sampled spectral density at `Ω/2` grows like `1/(1 + μ_c)²`.

## Scope
A noise-driven periodic linear system `dx = A(t) x dt + B dW`, sampled once per pump period, is
the linear chain `x_{k+1} = M x_k + ξ_k` with the monodromy matrix `M` and uncorrelated
innovations of second moment `Q` (`Strobo.stroboscopic_step`, `Strobo.stroboCov`); the chain
statements here are the generic ones of `theorem/Stochastic/StroboscopicChain.lean`: any square
integrable chain with innovations uncorrelated with each other and with `x₀`, identical second
moment `Q`, `ρ(M) < 1`, started in the stationary second moment `Σ = Σ_j Mʲ Q (Mʲ)ᵀ`
(`LinearAlgebra.statCov`). A real multiplier `μ` of `M` with a real left eigenvector `w`
(`wᵀ M = μ wᵀ`, e.g. the critical multiplier `μ_c → −1` of a flip tongue) is observed through
the scalar record `y_k = w · x_k`. Its spectral density at the angular frequency `θ` per sample
is the two-sided sum `Σ_{j∈ℤ} r(|j|) cos(θ j)` of its lag covariances
`r(j) = E[y_{k+j} y_k]` (convention of `Periodogram.spectralDensity`, discrete time, no
`1/(2π)`). Sampling at the pump period maps the continuous frequency `Ω/2 + Ωℤ` to `θ = π`.
Second moments only; generic mathematics, no model family, no measured record.

## Source
Exact discretization of linear SDEs (Åström, *Introduction to Stochastic Control Theory*, ch. 3;
Brockwell and Davis, *Time Series: Theory and Methods*, §4.4 (spectral density of an AR(1)
process) and §11.3); the ambient (noise-driven) records of IEEE PES TR-110 "Forced Oscillations in
Power Systems" (2023) §2.1 and §3.6 and of the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026); the mode coordinate moments of `ParametricResonance.ModeMeter`
(`mode_statCov_lag`, `integral_dot_mul_dot`) and the deterministic precursor
`ParametricResonance.Precursor`.

## Results
* `hasSum_ar1_spectrum` — `Σ_{j∈ℤ} μ^{|j|} cos(θ j) = (1 − μ²)/(1 − 2μ cos θ + μ²)`, `|μ| < 1`.
* `mode_spectrum` — the spectral density of the mode coordinate `y = w · x` at `θ` is
  `(wᵀ Q w)/(1 − 2μ cos θ + μ²) = (wᵀ Q w)/|e^{iθ} − μ|²`.
* `half_frequency_spectrum` — at `θ = π` (the pump half frequency) it is `(wᵀ Q w)/(1 + μ)²`:
  the ambient half-frequency content grows like `1/|1 + μ_c|²` as `μ_c → −1`.

## Corrections
* The noise version of the precursor holds for the sampled (stroboscopic) record, where it is
  exact; the continuous-time, period-averaged spectral density of the cyclostationary response is
  not formalized here. For the Floquet mode coordinate it is
  `AveragedSpectrum.half_frequency_avg_spectrum`
  (`theorem/ParametricResonance/AveragedHalfSpectrum.lean`): the same `1/(1 + μ)²` law, exactly.
* The mode variance `(wᵀ Q w)/(1 − μ²)` of `ModeMeter.mode_statCov` grows like `1/(1 + μ_c)`
  only; concentrated at the half frequency the growth is one order stronger, `1/(1 + μ_c)²`.
* The growth factor is `1/(1 + μ_c)²` times `wᵀ Q w`: it requires the noise to excite the
  critical mode (`wᵀ Q w > 0`); with `wᵀ Q w = 0` the projected record has zero second moment.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeMeterSpectrum

open MeasureTheory Matrix Complex
open powerlib.Stochastic.Strobo (crossMoment memLp_chain crossMoment_chain_lag
  crossMoment_chain_stationary)
open powerlib.ParametricResonance.ModeMeter (integral_dot_mul_dot mode_statCov_lag
  abs_lt_one_of_left_eig)

/-! ## The spectral density of a first-order autoregression -/

/-- **Spectral density of a geometric covariance.** For `|μ| < 1` and every `θ`,
`Σ_{j∈ℤ} μ^{|j|} cos(θ j) = (1 − μ²)/(1 − 2μ cos θ + μ²)`, the denominator being
`|e^{iθ} − μ|² ≥ (1 − |μ|)² > 0`. -/
@[tmio T, powerlib_foundation] theorem hasSum_ar1_spectrum {μ : ℝ} (hμ : |μ| < 1) (θ : ℝ) :
    HasSum (fun j : ℤ => μ ^ j.natAbs * Real.cos (θ * j))
      ((1 - μ ^ 2) / (1 - 2 * μ * Real.cos θ + μ ^ 2)) := by
  set u : ℂ := cexp (↑θ * I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hμn : ‖(μ : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  set a : ℂ := μ * u⁻¹ with ha
  set b : ℂ := μ * u with hb
  have han : ‖a‖ < 1 := by rw [ha, norm_mul, norm_inv, hu1, inv_one, mul_one]; exact hμn
  have hbn : ‖b‖ < 1 := by rw [hb, norm_mul, hu1, mul_one]; exact hμn
  have ha1 : 1 - a ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at han; exact lt_irrefl _ han
  have hb1 : 1 - b ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hbn; exact lt_irrefl _ hbn
  set F : ℤ → ℂ := fun j => (μ : ℂ) ^ j.natAbs * u ^ (-j) with hF
  have h1 : HasSum (fun n : ℕ => F n) (1 - a)⁻¹ := by
    convert hasSum_geometric_of_norm_lt_one han using 1
    funext n
    simp only [hF, Int.natAbs_natCast, _root_.zpow_neg, zpow_natCast, ha, mul_pow, inv_pow]
  have h2 : HasSum (fun n : ℕ => F (-(n + 1))) (b * (1 - b)⁻¹) := by
    convert (hasSum_geometric_of_norm_lt_one hbn).mul_left b using 1
    funext n
    have e : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [hF, e, neg_neg]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hb]
    ring
  have hsum := h1.of_nat_of_neg_add_one h2
  have hcos : (u + u⁻¹) = 2 * (Real.cos θ : ℂ) := by
    rw [hu, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hden : (1 - a) * (1 - b) = ((1 - 2 * μ * Real.cos θ + μ ^ 2 : ℝ) : ℂ) := by
    have e : (1 - a) * (1 - b) = 1 - μ * (u + u⁻¹) + μ ^ 2 * (u⁻¹ * u) := by
      rw [ha, hb]; ring
    rw [e, inv_mul_cancel₀ hu0, hcos]
    push_cast; ring
  have hval : (1 - a)⁻¹ + b * (1 - b)⁻¹ =
      (((1 - μ ^ 2) / (1 - 2 * μ * Real.cos θ + μ ^ 2) : ℝ) : ℂ) := by
    have hd : ((1 - 2 * μ * Real.cos θ + μ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [← hden]; exact mul_ne_zero ha1 hb1
    have hab : a * b = μ ^ 2 := by rw [ha, hb]; field_simp
    have e : (1 - a)⁻¹ + b * (1 - b)⁻¹ = (1 - a * b) / ((1 - a) * (1 - b)) := by
      field_simp; ring
    rw [e, hab, hden]
    push_cast
    ring
  rw [hval] at hsum
  have hre := Complex.hasSum_re hsum
  rw [Complex.ofReal_re] at hre
  convert hre using 1
  funext j
  simp only [hF, hu]
  rw [← Complex.exp_int_mul, show ((-j : ℤ) : ℂ) * (↑θ * I) = ↑(-(θ * j)) * I by push_cast; ring,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! ## The projected stationary chain -/

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable {M Q : Matrix X X ℝ} {x ξ : ℕ → Ω → X → ℝ}

/-- **The spectral density of the mode coordinate of the stationary chain.** For a chain
`x_{k+1} = M x_k + ξ_k` with `ρ(M) < 1`, uncorrelated innovations of second moment `Q`
uncorrelated with `x₀`, started in the stationary second moment `Σ`, and a real left eigenvector
`wᵀ M = μ wᵀ`, `w ≠ 0`, the mode coordinate `y_k = w · x_k` has lag covariances
`r(j) = E[y_{k+j} y_k] = μʲ (wᵀ Q w)/(1 − μ²)` (any `k`, `ModeMeter.mode_statCov_lag`) and
spectral density `Σ_{j∈ℤ} r(|j|) cos(θ j) = (wᵀ Q w)/(1 − 2μ cos θ + μ²)
= (wᵀ Q w)/|e^{iθ} − μ|²`. -/
@[tmio T, powerlib_foundation] theorem mode_spectrum
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1)
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q)
    (hstat : crossMoment P (x 0) (x 0) = LinearAlgebra.statCov M Q) {w : X → ℝ} {μ : ℝ}
    (hw0 : w ≠ 0) (hw : w ᵥ* M = μ • w) (k : ℕ) (θ : ℝ) :
    HasSum (fun j : ℤ =>
        (∫ ω, (w ⬝ᵥ x (k + j.natAbs) ω) * (w ⬝ᵥ x k ω) ∂P) * Real.cos (θ * j))
      (w ⬝ᵥ (Q *ᵥ w) / (1 - 2 * μ * Real.cos θ + μ ^ 2)) := by
  have hμ := abs_lt_one_of_left_eig hM hw0 hw
  have hx := memLp_chain hstep hx0 hξ
  have hμ2 : 1 - μ ^ 2 ≠ 0 := by
    have : μ ^ 2 < 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
    linarith
  have hd : 1 - 2 * μ * Real.cos θ + μ ^ 2 ≠ 0 := by
    have hc : μ * Real.cos θ ≤ |μ| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
    have h1 : 0 < (1 - |μ|) ^ 2 := by
      have : 0 < 1 - |μ| := by linarith
      positivity
    have : 0 < 1 - 2 * μ * Real.cos θ + μ ^ 2 := by nlinarith [sq_abs μ]
    exact this.ne'
  have h := (hasSum_ar1_spectrum hμ θ).mul_left (w ⬝ᵥ (Q *ᵥ w) / (1 - μ ^ 2))
  convert h using 1
  · funext j
    rw [integral_dot_mul_dot (hx _) (hx _), crossMoment_chain_lag hstep hx0 hξ h0 hξξ k,
      crossMoment_chain_stationary hM hstep hx0 hξ h0 hξξ hQ hstat k, mode_statCov_lag hM hw]
    ring
  · field_simp

/-- **The ambient half-frequency precursor.** At the pump half frequency (`θ = π` per pump
period) the spectral density of the stationary mode coordinate is exactly `(wᵀ Q w)/(1 + μ)²`:
when the critical Floquet multiplier `μ` approaches `−1` from inside the unit circle and the
noise excites it (`wᵀ Q w > 0`), the half-frequency spectral content of the ambient record grows
like `1/|1 + μ|²`. -/
@[tmio T, powerlib_foundation] theorem half_frequency_spectrum
    (hM : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) < 1)
    (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    (hx0 : ∀ i, MemLp (fun ω => x 0 ω i) 2 P) (hξ : ∀ k i, MemLp (fun ω => ξ k ω i) 2 P)
    (h0 : ∀ m, crossMoment P (x 0) (ξ m) = 0)
    (hξξ : ∀ k m, k ≠ m → crossMoment P (ξ k) (ξ m) = 0)
    (hQ : ∀ k, crossMoment P (ξ k) (ξ k) = Q)
    (hstat : crossMoment P (x 0) (x 0) = LinearAlgebra.statCov M Q) {w : X → ℝ} {μ : ℝ}
    (hw0 : w ≠ 0) (hw : w ᵥ* M = μ • w) (k : ℕ) :
    HasSum (fun j : ℤ =>
        (∫ ω, (w ⬝ᵥ x (k + j.natAbs) ω) * (w ⬝ᵥ x k ω) ∂P) * Real.cos (Real.pi * j))
      (w ⬝ᵥ (Q *ᵥ w) / (1 + μ) ^ 2) := by
  have h := mode_spectrum hM hstep hx0 hξ h0 hξξ hQ hstat hw0 hw k Real.pi
  rwa [Real.cos_pi, show 1 - 2 * μ * (-1) + μ ^ 2 = (1 + μ) ^ 2 by ring] at h

end powerlib.ParametricResonance.ModeMeterSpectrum
