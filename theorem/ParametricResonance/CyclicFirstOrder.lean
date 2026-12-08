import theorem.ParametricResonance.CyclicSignature
import theorem.ParametricResonance.Signature
import theorem.Periodic.RobustThreshold
import theorem.Periodic.HarmonicTransfer

/-! # The first harmonic of the angle variance of a weakly pumped oscillator

Two closed forms left open by `theorem/ParametricResonance/CyclicSignature.lean`, which proves
for every pump depth that some harmonic `m ≠ 0` of the periodic angle variance is nonzero.

First harmonic. For `ẍ + d ẋ + k(t) x = noise`, `k(t) = k₀(1 + ε cos Ωt)` (`pump`), `Ω = 2π/T`,
`k₀, d > 0`, noise `diag(0, σ²)`, the entries `u = P₁₁`, `v = P₁₂ + P₂₁`, `w = P₂₂` of a periodic
covariance obey `u̇ = v`, `v̇ = 2w − 2ku − dv`, `ẇ = −kv − 2dw + σ²`. Their Fourier coefficients
(`coeff_deriv`, and `coeff_cos_mul`: the pump couples neighbouring harmonics) satisfy at each
harmonic `n ≠ 0`, `ω = nΩ`, the exact relation
`D(ω) U_n = −εk₀ ((iω + 2d)(U_{n−1} + U_{n+1}) + V_{n−1} + V_{n+1})` with
`D(ω) = 4dk₀ − 3dω² + iω(4k₀ + 2d² − ω²)` (`lyapDen`, never `0` for a Hurwitz oscillator), and at
`n = 0` `U₀ = s/k₀ + O(ε)`, `s = σ²/(2d)`. Hence `U₁ = εa/2 + O(ε²)` with
`a = −2s(iΩ + 2d)/D(Ω)` (`angleGain`) and an explicit constant (`remConst`) times a bound on the
covariance (`angleVar_first_harmonic`). Below the robust threshold (`Periodic.Robust`) the
periodic covariance is the pullback covariance with an `ε`-independent decay rate, so the bound
holds uniformly for `|ε| ≤ ε₀` (`angleVar_first_harmonic_uniform`). By
`CyclicSignature.cyclic_signature_angle` and `Stochastic.PeriodicSDE.cyclostationary_ltvSol`,
`U₁` is the limit of the cyclic means at `Ω` of the actual angle variance: the cyclic
correlation `R₁₁^Ω(0) = εa/2 + O(ε²)`, nonzero for small `ε ≠ 0` because `a ≠ 0` (`σ ≠ 0`).

Rotating frame. For `A(t) = −aI + b(t)J`, `Φ(t, s) = e^{−a(t−s)} R(θ(t) − θ(s))` with `θ̇ = b`
(`transition_rotA`), and with isotropic noise the periodic lag-`τ` autocovariance is
`R₁₁(t + τ, t) = e^{−aτ} (σ²/(2a)) cos ∫_t^{t+τ} b` (`rotation_lag_autoCov`): the time variation
invisible at zero lag (`CyclicSignature.rotation_zeroLag_stationary`) appears at `τ ≠ 0`.

Scope.
* Linear models; `T > 0`; first-harmonic cosine pump of the stiffness; Hurwitz mean oscillator
  (`k₀, d > 0`). The first-order statements concern exact periodic covariances (deterministic
  Lyapunov flow); their estimation from one record is `theorem/Stochastic/CyclicEstimator.lean`.
* Rotating frame: `b` continuous and `T`-periodic, Schur-stable monodromy, `τ ≥ 0`.
* Generic mathematics of the second-order oscillator and the two-state rotating system; no
  engineering model is imported.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.6 (ambient-data
methods); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (separating
forced, natural and parametric oscillations in records); W. A. Gardner, *Cyclostationarity in
Communications and Signal Processing*, IEEE Press (1994); S. Bittanti, P. Colaneri, *Periodic
Systems: Filtering and Control*, Springer (2009) (periodic Lyapunov equation, harmonic balance).

Results.
* `coeff_cos_mul` — `c_m(cos(2πt/T) f) = (c_{m−1}(f) + c_{m+1}(f))/2`.
* `lyapDen_ne_zero` — `D(ω) ≠ 0` for `k₀, d > 0` and every real `ω`.
* `angleVar_first_harmonic` — `‖c₁(P₁₁) − εa/2‖ ≤ 2 C M ε²` for every periodic covariance with
  entries bounded by `M`; `angleVar_first_harmonic_uniform` — `≤ C' ε²` for all `|ε| ≤ ε₀`.
* `transition_rotA`, `rotation_lag_autoCov` — the rotating frame at nonzero lag.

Corrections.
* `CyclicSignature`'s header records the first-order expansion as "checked numerically, not
  formalized" and the lag-`τ` rotation formula as "not formalized"; both are proved here. The
  numerical remainder for a pure first-harmonic pump is in fact `O(ε³)` (the `ε²` term of `U₁`
  vanishes by symmetry); the proved bound is `O(ε²)`.
-/

noncomputable section
namespace powerlib.ParametricResonance.CyclicFirstOrder

open Complex Set Function Filter Matrix
open powerlib.SpecialFunctions.PeriodicWaves powerlib.LTI.HarmonicTransfer
open powerlib.ParametricResonance.CyclicSignature

variable {T : ℝ}

/-! ## Fourier coefficients: constants and the pump product -/

/-- The coefficients of a constant signal: `c₀ = c`, `c_m = 0` for `m ≠ 0`. -/
@[tmio T, powerlib_foundation] private theorem coeff_const (hT : 0 < T) (c : ℝ) (m : ℤ) :
    coeff hT (fun _ => c) m = if m = 0 then (c : ℂ) else 0 := by
  have h := powerlib.Periodic.HarmonicTransfer.fourierCoeffOn_apply hT (X := Unit)
    (p := fun _ => fun _ => (c : ℂ)) continuous_const m ()
  rw [powerlib.Periodic.HarmonicTransfer.fourierCoeffOn_const] at h
  show fourierCoeffOn hT (fun _ => (c : ℂ)) m = _
  rw [← h]
  split_ifs <;> rfl

/-- **Product with the pump.** Multiplying by `cos(2πt/T)` averages the two neighbouring
coefficients: `c_m(cos(2πt/T) f) = (c_{m−1}(f) + c_{m+1}(f))/2`. -/
@[tmio T, powerlib_foundation] theorem coeff_cos_mul (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) (m : ℤ) :
    coeff hT (fun t => Real.cos (2 * Real.pi * t / T) * f t) m =
      (coeff hT f (m - 1) + coeff hT f (m + 1)) / 2 := by
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hpt : ∀ x : ℝ, cexp (kernelExp T m * x) * ((Real.cos (2 * Real.pi * x / T) * f x : ℝ) : ℂ)
      = (cexp (kernelExp T (m - 1) * x) * f x + cexp (kernelExp T (m + 1) * x) * f x) / 2 := by
    intro x
    have e1 : kernelExp T ((m - 1 : ℤ)) * x =
        kernelExp T m * x + (2 * Real.pi * x / T : ℂ) * I := by
      simp only [kernelExp]; push_cast; field_simp; ring
    have e2 : kernelExp T ((m + 1 : ℤ)) * x =
        kernelExp T m * x + -(2 * Real.pi * x / T : ℂ) * I := by
      simp only [kernelExp]; push_cast; field_simp; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add]
    push_cast
    rw [Complex.cos]
    ring
  rw [coeff_eq_integral, coeff_eq_integral, coeff_eq_integral,
    intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-! ## The first-order closed form -/

/-- The denominator `D(ω) = 4dk₀ − 3dω² + iω(4k₀ + 2d² − ω²)` of the harmonic balance of the
covariance equations at the frequency `ω`; it vanishes exactly when `iω` is a sum of two
eigenvalues of `[[0, 1], [−k₀, −d]]`. -/
def lyapDen (k₀ d ω : ℝ) : ℂ := 4 * d * k₀ - 3 * d * ω ^ 2 + ω * (4 * k₀ + 2 * d ^ 2 - ω ^ 2) * I

/-- The first-order gain `a = −2s(iΩ + 2d)/D(Ω)`, `s = σ²/(2d)`: the `Ω`-component of the angle
variance is `εa/2 + O(ε²)` (`angleVar_first_harmonic`). -/
def angleGain (k₀ d σ Ω : ℝ) : ℂ := -2 * (σ ^ 2 / (2 * d)) * (Ω * I + 2 * d) / lyapDen k₀ d Ω

/-- The constant of the `O(ε²)` remainder, per unit bound on the covariance entries. -/
def remConst (k₀ d Ω : ℝ) : ℝ :=
  k₀ / ‖lyapDen k₀ d Ω‖ * (‖(Ω * I + 2 * d : ℂ)‖ * (1 / (2 * d) + 1) +
    (‖(Ω * I + 2 * d : ℂ)‖ + 2 * Ω) * (2 * k₀ * (‖(2 * Ω * I + 2 * d : ℂ)‖ + 1)) /
      ‖lyapDen k₀ d (2 * Ω)‖)

/-- For a Hurwitz oscillator (`k₀ > 0`, `d > 0`) the denominator never vanishes. -/
@[tmio T, powerlib_foundation] theorem lyapDen_ne_zero {k₀ d : ℝ} (hk : 0 < k₀) (hd : 0 < d)
    (ω : ℝ) : lyapDen k₀ d ω ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [lyapDen, pow_two] at hre him
  have hω : ω ^ 2 = 4 * k₀ / 3 := by
    have : d * (4 * k₀ - 3 * ω ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hd.ne'
    · linarith
  have hω0 : ω ≠ 0 := by
    rintro rfl
    nlinarith
  rcases him with h | h
  · exact hω0 h
  · nlinarith

/-- Harmonic balance of the covariance equations at one harmonic (pure algebra). -/
@[tmio T, powerlib_foundation] private theorem balance_alg {k d ε ω : ℝ}
    {U V W SU SV : ℂ} (e1 : V = I * ω * U)
    (e2 : I * ω * V = 2 * W - 2 * k * U - ε * k * SU - d * V)
    (e3 : I * ω * W = -(k * V) - ε * k / 2 * SV - 2 * d * W) :
    lyapDen k d ω * U = -(ε * k * ((ω * I + 2 * d) * SU + SV)) := by
  unfold lyapDen
  linear_combination (ω * I + 2 * d) * e2 + 2 * e3 -
    ((ω * I + 2 * d) * (ω * I + d) + 2 * k) * e1 - U * ω ^ 2 * (3 * d + ω * I) * I_sq

/-- The pump `k(t) = k₀(1 + ε cos(2πt/T))`. -/
def pump (k₀ ε T : ℝ) (t : ℝ) : ℝ := k₀ * (1 + ε * Real.cos (2 * Real.pi * t / T))

@[tmio T, powerlib_foundation] private theorem norm_E0_le {ε d M : ℝ} (hd : 0 < d)
    {E Um Up Vm Vp : ℂ} (hE : E = -(ε * (Vm + Vp) / (4 * d)) - ε * (Um + Up) / 2)
    (h1 : ‖Um‖ ≤ M) (h2 : ‖Up‖ ≤ M) (h3 : ‖Vm‖ ≤ M) (h4 : ‖Vp‖ ≤ M) :
    ‖E‖ ≤ |ε| * M * (1 / (2 * d) + 1) := by
  have hV : ‖Vm + Vp‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  have hU : ‖Um + Up‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  rw [hE]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat, abs_of_pos hd]
  have hε := abs_nonneg ε
  calc |ε| * ‖Vm + Vp‖ / (4 * d) + |ε| * ‖Um + Up‖ / 2
      ≤ |ε| * (2 * M) / (4 * d) + |ε| * (2 * M) / 2 := by gcongr
    _ = |ε| * M * (1 / (2 * d) + 1) := by field_simp; ring

/-- **First harmonic of the angle variance, scalar core.** For `T`-periodic solutions of the
entry equations `u̇ = v`, `v̇ = 2w − 2k u − d v`, `ẇ = −k v − 2d w + σ²` of the covariance flow of
`ẍ + d ẋ + k(t) x = noise` (`u = P₁₁`, `v = P₁₂ + P₂₁`, `w = P₂₂`), `k = k₀(1 + ε cos Ωt)`,
`Ω = 2π/T`, with `|u|, |v| ≤ M`: `‖c₁(u) − εa/2‖ ≤ C M ε²`. -/
@[tmio T, powerlib_foundation] private theorem coeff_one_core (hT : 0 < T) {k₀ d ε σ M : ℝ}
    (hk : 0 < k₀) (hd : 0 < d) {u v w : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v (2 * w t - 2 * pump k₀ ε T t * u t - d * v t) t)
    (hw : ∀ t, HasDerivAt w (-(pump k₀ ε T t * v t) - 2 * d * w t + σ ^ 2) t)
    (hup : Periodic u T) (hvp : Periodic v T) (hwp : Periodic w T)
    (huM : ∀ t, |u t| ≤ M) (hvM : ∀ t, |v t| ≤ M) :
    ‖coeff hT u 1 - ε * angleGain k₀ d σ (2 * Real.pi / T) / 2‖ ≤
      remConst k₀ d (2 * Real.pi / T) * M * ε ^ 2 := by
  set Ω : ℝ := 2 * Real.pi / T with hΩ
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hΩpos : 0 < Ω := by positivity
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hcc : Continuous fun t => Real.cos (2 * Real.pi * t / T) := by fun_prop
  have hker : ∀ m : ℤ, -kernelExp T m = I * ((m * Ω : ℝ) : ℂ) := fun m => by
    simp only [kernelExp, hΩ]; push_cast; field_simp
  -- harmonic balance of the three entry equations
  have hU : ∀ m : ℤ, coeff hT v m = I * ((m * Ω : ℝ) : ℂ) * coeff hT u m := fun m => by
    rw [← hker]; exact coeff_deriv hT hu hvc (by simpa using hup 0) m
  have hV : ∀ m : ℤ, I * ((m * Ω : ℝ) : ℂ) * coeff hT v m = 2 * coeff hT w m -
      2 * k₀ * coeff hT u m - ε * k₀ * (coeff hT u (m - 1) + coeff hT u (m + 1)) -
        d * coeff hT v m := fun m => by
    have hfun : (fun t => 2 * w t - 2 * pump k₀ ε T t * u t - d * v t) = fun t =>
        2 * w t + (-(2 * k₀)) * u t + (-(2 * ε * k₀)) * (Real.cos (2 * Real.pi * t / T) * u t)
          + (-d) * v t := funext fun t => by simp only [pump]; ring
    have hd' := coeff_deriv hT hv (by rw [hfun]; fun_prop) (by simpa using hvp 0) m
    rw [← hker, ← hd', hfun, coeff_add hT (by fun_prop) (by fun_prop),
      coeff_add hT (by fun_prop) (by fun_prop), coeff_add hT (by fun_prop) (by fun_prop),
      coeff_const_mul, coeff_const_mul, coeff_const_mul, coeff_const_mul,
      coeff_cos_mul hT huc]
    push_cast
    ring
  have hW : ∀ m : ℤ, I * ((m * Ω : ℝ) : ℂ) * coeff hT w m = -(k₀ * coeff hT v m) -
      ε * k₀ / 2 * (coeff hT v (m - 1) + coeff hT v (m + 1)) - 2 * d * coeff hT w m +
        (if m = 0 then ((σ ^ 2 : ℝ) : ℂ) else 0) := fun m => by
    have hfun : (fun t => -(pump k₀ ε T t * v t) - 2 * d * w t + σ ^ 2) = fun t =>
        (-k₀) * v t + (-(ε * k₀)) * (Real.cos (2 * Real.pi * t / T) * v t)
          + (-(2 * d)) * w t + σ ^ 2 := funext fun t => by simp only [pump]; ring
    have hd' := coeff_deriv hT hw (by rw [hfun]; fun_prop) (by simpa using hwp 0) m
    rw [← hker, ← hd', hfun, coeff_add hT (by fun_prop) (by fun_prop),
      coeff_add hT (by fun_prop) (by fun_prop), coeff_add hT (by fun_prop) (by fun_prop),
      coeff_const_mul, coeff_const_mul, coeff_const_mul, coeff_cos_mul hT hvc, coeff_const]
    push_cast
    ring
  -- bounds on the coefficients
  have hUb : ∀ m, ‖coeff hT u m‖ ≤ M := fun m =>
    Signature.norm_coeff_le hT (fun t _ => huM t) m
  have hVb : ∀ m, ‖coeff hT v m‖ ≤ M := fun m =>
    Signature.norm_coeff_le hT (fun t _ => hvM t) m
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (huM 0)
  -- harmonic 0
  have hV0 : coeff hT v 0 = 0 := by simpa using hU 0
  have hV0' := hV 0
  have hW0' := hW 0
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    zero_add, ite_true, hV0] at hV0' hW0'
  have hE0 : coeff hT u 0 - σ ^ 2 / (2 * d) / k₀ = -(ε * (coeff hT v (-1) + coeff hT v 1) /
      (4 * d)) - ε * (coeff hT u (-1) + coeff hT u 1) / 2 := by
    have hk' : (k₀ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    push_cast at hV0' hW0'
    linear_combination (4 * d) * hV0' + 4 * hW0'
  -- harmonics 1 and 2
  have h1 := balance_alg (hU 1) (hV 1) (by
    have e := hW 1; simpa only [one_ne_zero, ↓reduceIte, add_zero] using e)
  have h2 := balance_alg (hU 2) (hV 2) (by
    have e := hW 2; simpa only [two_ne_zero, ↓reduceIte, add_zero] using e)
  have hV2 := hU 2
  rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, Int.cast_one,
    one_mul, hV0, zero_add] at h1
  rw [show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at h2
  push_cast at h2 hV2
  have hD1 := lyapDen_ne_zero hk hd Ω
  have hD2 := lyapDen_ne_zero hk hd (2 * Ω)
  set E0 := coeff hT u 0 - σ ^ 2 / (2 * d) / k₀ with hE0def
  have hU1 : coeff hT u 1 = -(ε * k₀ * ((Ω * I + 2 * d) * (coeff hT u 0 + coeff hT u 2) +
      coeff hT v 2)) / lyapDen k₀ d Ω := by
    rw [eq_div_iff hD1]; linear_combination h1
  have hU2 : coeff hT u 2 = -(ε * k₀ * ((2 * Ω * I + 2 * d) * (coeff hT u 1 + coeff hT u 3) +
      (coeff hT v 1 + coeff hT v 3))) / lyapDen k₀ d (2 * Ω) := by
    rw [eq_div_iff hD2]; linear_combination h2
  have key : coeff hT u 1 - ε * angleGain k₀ d σ Ω / 2 = -(ε * k₀ * ((Ω * I + 2 * d) *
      (E0 + coeff hT u 2) + coeff hT v 2)) / lyapDen k₀ d Ω := by
    have hk' : (k₀ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hd'' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hU1, hE0def]
    unfold angleGain
    field_simp
    ring
  -- norms
  have hεa := abs_nonneg ε
  have hE0n := norm_E0_le hd hE0 (hUb (-1)) (hUb 1) (hVb (-1)) (hVb 1)
  have hn1 : ‖(Ω * I + 2 * d : ℂ)‖ ≥ 0 := norm_nonneg _
  have hin : ‖(2 * Ω * I + 2 * d : ℂ) * (coeff hT u 1 + coeff hT u 3) +
      (coeff hT v 1 + coeff hT v 3)‖ ≤ ‖(2 * Ω * I + 2 * d : ℂ)‖ * (2 * M) + 2 * M := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (by
      linarith [hVb 1, hVb 3])))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith [hUb 1, hUb 3]))
      (norm_nonneg _)
  have hU2n : ‖coeff hT u 2‖ ≤ |ε| * M * (2 * k₀ * (‖(2 * Ω * I + 2 * d : ℂ)‖ + 1)) /
      ‖lyapDen k₀ d (2 * Ω)‖ := by
    rw [hU2, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hk.le]
    calc |ε| * k₀ * ‖(2 * Ω * I + 2 * d : ℂ) * (coeff hT u 1 + coeff hT u 3) +
          (coeff hT v 1 + coeff hT v 3)‖ / ‖lyapDen k₀ d (2 * Ω)‖
        ≤ |ε| * k₀ * (‖(2 * Ω * I + 2 * d : ℂ)‖ * (2 * M) + 2 * M) /
          ‖lyapDen k₀ d (2 * Ω)‖ := by gcongr
      _ = _ := by ring
  have hV2n : ‖coeff hT v 2‖ = 2 * Ω * ‖coeff hT u 2‖ := by
    rw [hV2, norm_mul, norm_mul, Complex.norm_I, one_mul, show (2 * Ω : ℂ) = ((2 * Ω : ℝ) : ℂ)
      by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [key, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hk.le]
  have hD1p : 0 < ‖lyapDen k₀ d Ω‖ := norm_pos_iff.2 hD1
  have hD2p : 0 < ‖lyapDen k₀ d (2 * Ω)‖ := norm_pos_iff.2 hD2
  have hinner : ‖(Ω * I + 2 * d : ℂ) * (E0 + coeff hT u 2) + coeff hT v 2‖ ≤
      ‖(Ω * I + 2 * d : ℂ)‖ * (|ε| * M * (1 / (2 * d) + 1)) +
        (‖(Ω * I + 2 * d : ℂ)‖ + 2 * Ω) * (|ε| * M * (2 * k₀ *
          (‖(2 * Ω * I + 2 * d : ℂ)‖ + 1)) / ‖lyapDen k₀ d (2 * Ω)‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hV2n]
    have := (norm_add_le E0 (coeff hT u 2))
    nlinarith [mul_le_mul_of_nonneg_left (this.trans (add_le_add hE0n hU2n)) hn1,
      mul_le_mul_of_nonneg_left hU2n (by positivity : (0 : ℝ) ≤ 2 * Ω)]
  calc |ε| * k₀ * ‖(Ω * I + 2 * d : ℂ) * (E0 + coeff hT u 2) + coeff hT v 2‖ /
        ‖lyapDen k₀ d Ω‖
      ≤ |ε| * k₀ * (‖(Ω * I + 2 * d : ℂ)‖ * (|ε| * M * (1 / (2 * d) + 1)) +
        (‖(Ω * I + 2 * d : ℂ)‖ + 2 * Ω) * (|ε| * M * (2 * k₀ *
          (‖(2 * Ω * I + 2 * d : ℂ)‖ + 1)) / ‖lyapDen k₀ d (2 * Ω)‖)) / ‖lyapDen k₀ d Ω‖ := by
        gcongr
    _ = remConst k₀ d Ω * M * ε ^ 2 := by
        unfold remConst
        rw [← sq_abs ε]
        field_simp

section Matrix

open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

/-- **First harmonic of the angle variance of the weakly pumped oscillator.** For
`ẍ + d ẋ + k(t) x = noise` with `k(t) = k₀(1 + ε cos(2πt/T))` (`pump`), `k₀, d > 0`, noise in the
speed equation (`B Q Bᵀ = diag(0, σ²)`), every `T`-periodic solution `P` of the covariance flow
`Ṗ = A P + P Aᵀ + diag(0, σ²)`, `A = pumpedA k d`, with entries bounded by `M` has
`‖c₁(P₁₁) − εa/2‖ ≤ 2 C M ε²`, `a = angleGain k₀ d σ Ω`, `C = remConst k₀ d Ω`, `Ω = 2π/T`. -/
@[tmio T, powerlib_foundation] theorem angleVar_first_harmonic (hT : 0 < T) {k₀ d ε σ M : ℝ}
    (hk : 0 < k₀) (hd : 0 < d) {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ t, HasDerivAt P (pumpedA (pump k₀ ε T) d t * P t +
      P t * (pumpedA (pump k₀ ε T) d t)ᵀ + !![0, 0; 0, σ ^ 2]) t)
    (hper : Periodic P T) (hM : ∀ t i j, |P t i j| ≤ M) :
    ‖coeff hT (fun t => P t 0 0) 1 - ε * angleGain k₀ d σ (2 * Real.pi / T) / 2‖ ≤
      2 * remConst k₀ d (2 * Real.pi / T) * M * ε ^ 2 := by
  have hent : ∀ t (i j : Fin 2), HasDerivAt (fun t => P t i j)
      ((pumpedA (pump k₀ ε T) d t * P t + P t * (pumpedA (pump k₀ ε T) d t)ᵀ +
        !![0, 0; 0, σ ^ 2]) i j) t := fun t i j => by
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    exact L.hasFDerivAt.comp_hasDerivAt t (hP t)
  have hu : ∀ t, HasDerivAt (fun t => P t 0 0) (P t 0 1 + P t 1 0) t := fun t => by
    convert hent t 0 0 using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  have hv : ∀ t, HasDerivAt (fun t => P t 0 1 + P t 1 0) (2 * P t 1 1 -
      2 * pump k₀ ε T t * P t 0 0 - d * (P t 0 1 + P t 1 0)) t := fun t => by
    convert (hent t 0 1).add (hent t 1 0) using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  have hw : ∀ t, HasDerivAt (fun t => P t 1 1) (-(pump k₀ ε T t * (P t 0 1 + P t 1 0)) -
      2 * d * P t 1 1 + σ ^ 2) t := fun t => by
    convert hent t 1 1 using 1
    simp [pumpedA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring
  have h := coeff_one_core hT (M := 2 * M) hk hd hu hv hw (fun t => by simp only [hper t])
    (fun t => by simp only [hper t]) (fun t => by simp only [hper t])
    (fun t => by linarith [hM t 0 0, abs_nonneg (P t 0 0)])
    (fun t => (abs_add_le _ _).trans (by linarith [hM t 0 1, hM t 1 0]))
  calc _ ≤ _ := h
    _ = _ := by ring

end Matrix

section Uniform

open scoped Matrix.Norms.Operator

@[tmio T, powerlib_foundation] private theorem continuous_pumpedA {k₀ ε : ℝ} (d : ℝ) :
    Continuous (pumpedA (pump k₀ ε T) d) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [pumpedA, pump] <;> fun_prop

/-- Uniform entry decay of the transition matrix of the weakly pumped oscillator: below the
robust threshold (`Periodic.Robust.norm_transition_le`) the decay rate does not depend on `ε`. -/
@[tmio T, powerlib_foundation] private theorem entry_decay {k₀ d : ℝ} (hk : 0 < k₀)
    (hd : 0 < d) : ∃ ε₀ > 0, ∃ K β : ℝ, 0 < β ∧ ∀ ε, |ε| ≤ ε₀ → ∀ s t, s ≤ t → ∀ i j,
      |Periodic.transition (pumpedA (pump k₀ ε T) d) t s i j| ≤
        K * Real.exp (-(β * (t - s))) := by
  set A₀ := Periodic.oscMatrix (d / 2) k₀ with hA₀
  have hH : LinearSystems.IsHurwitz A₀ := by
    rw [Criteria.isHurwitz_fin_two_iff, Periodic.trace_oscMatrix, Periodic.det_oscMatrix]
    constructor <;> linarith
  obtain ⟨K, α, hα, hexp⟩ := (Periodic.Robust.isHurwitz_iff_exists_exp_bound A₀).1 hH
  have hK0 := Periodic.Robust.exp_bound_nonneg hexp
  refine ⟨α / (2 * (K + 1) * k₀), by positivity, K, α / 2, by positivity,
    fun ε hε s t hst i j => ?_⟩
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r =>
    Periodic.oscMatrix (d / 2) (pump k₀ ε T r) - A₀ with hBdef
  have hB : Continuous B := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [hBdef, Periodic.oscMatrix, pump] <;> fun_prop
  have hb : ∀ r, ‖B r‖ ≤ |ε| * k₀ := fun r => by
    refine (Periodic.Robust.norm_oscMatrix_sub_le _ _ _).trans ?_
    rw [show pump k₀ ε T r - k₀ = k₀ * ε * Real.cos (2 * Real.pi * r / T) by
      simp only [pump]; ring, abs_mul, abs_mul, abs_of_pos hk]
    calc k₀ * |ε| * |Real.cos (2 * Real.pi * r / T)| ≤ k₀ * |ε| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = |ε| * k₀ := by ring
  have hfun : pumpedA (pump k₀ ε T) d = fun r => A₀ + B r := by
    funext r
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hBdef, hA₀, Periodic.oscMatrix, pumpedA]; ring
  have h := Periodic.Robust.norm_transition_le hexp hB hb hst
  rw [← hfun] at h
  have hKb : K * (|ε| * k₀) ≤ α / 2 := by
    have h1 : |ε| * k₀ ≤ α / (2 * (K + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1) * k₀)).1 hε
      nlinarith
    calc K * (|ε| * k₀) ≤ K * (α / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ α / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  refine (LTI.abs_entry_le_norm _ i j).trans (h.trans ?_)
  gcongr
  nlinarith [sub_nonneg.2 hst]

end Uniform

section UniformMatrix

open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

/-- **The closed form holds uniformly for small pump depth.** For `k₀, d > 0` there are
`ε₀ > 0` and `C` such that for every `|ε| ≤ ε₀` every `T`-periodic solution `P` of the
covariance flow of the pumped oscillator (in particular the periodic covariance `P̄` of
`cyclic_signature_angle`, whose `Ω`-component is the cyclic correlation `R₁₁^Ω(0)`) satisfies
`‖c₁(P₁₁) − εa/2‖ ≤ C ε²`: `R₁₁^Ω(0) = εa/2 + O(ε²)`. -/
@[tmio T, powerlib_foundation] theorem angleVar_first_harmonic_uniform (hT : 0 < T)
    {k₀ d : ℝ} (hk : 0 < k₀) (hd : 0 < d) (σ : ℝ) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε, |ε| ≤ ε₀ → ∀ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t, HasDerivAt P (pumpedA (pump k₀ ε T) d t * P t +
        P t * (pumpedA (pump k₀ ε T) d t)ᵀ + !![0, 0; 0, σ ^ 2]) t) → Periodic P T →
      ‖coeff hT (fun t => P t 0 0) 1 - ε * angleGain k₀ d σ (2 * Real.pi / T) / 2‖ ≤
        C * ε ^ 2 := by
  obtain ⟨ε₀, hε₀, K, β, hβ, hdec⟩ := entry_decay (T := T) hk hd
  set q := ‖(!![0, 0; 0, σ ^ 2] : Matrix (Fin 2) (Fin 2) ℝ)‖ with hq
  set Mb := (2 * K) ^ 2 * q / (2 * β) with hMb
  refine ⟨ε₀, hε₀, 2 * remConst k₀ d (2 * Real.pi / T) * Mb, fun ε hε P hP hper => ?_⟩
  have hA := continuous_pumpedA (k₀ := k₀) (ε := ε) (T := T) d
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin 2) hA
  have hΦ0 : ∀ s, Periodic.transition (pumpedA (pump k₀ ε T) d) s s = 1 :=
    LinearSystems.stateTransitionMatrix_self
  have hK : ∀ s t, s ≤ t → ‖Periodic.transition (pumpedA (pump k₀ ε T) d) t s‖ ≤
      2 * K * Real.exp (-(β * (t - s))) := fun s t hst => by
    have h0 : 0 ≤ K * Real.exp (-(β * (t - s))) :=
      (abs_nonneg _).trans (hdec ε hε s t hst 0 0)
    have h := Stochastic.PeriodicCov.norm_le_of_abs_entry_le h0 (hdec ε hε s t hst)
    calc _ ≤ _ := h
      _ = _ := by push_cast; ring
  have hPeq := Stochastic.PeriodicCov.eq_pullbackCov_of_periodic hA continuous_const hΦ hΦ0 hβ
    hK (Q := fun _ => !![0, 0; 0, σ ^ 2]) (q := q) (fun _ => le_rfl) hP hT hper
  refine angleVar_first_harmonic hT hk hd hP hper fun t i j => ?_
  refine (Stochastic.Lyapunov.abs_entry_le_norm _ i j).trans ?_
  rw [hPeq]
  exact Stochastic.PeriodicCov.norm_pullbackCov_le hβ hK (fun _ => le_rfl) t

end UniformMatrix

/-! ## The rotating frame: lag-`τ` autocovariance -/

section Rotation

open scoped Matrix.Norms.Operator

variable {a T : ℝ} {b θ : ℝ → ℝ}

/-- The rotation matrix `[[cos φ, −sin φ], [sin φ, cos φ]]`. -/
def rotM (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

@[tmio T, powerlib_foundation] private theorem continuous_rotA' (hb : Continuous b) :
    Continuous (rotA a b) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotA] <;> fun_prop

/-- **Transition matrix of the rotating frame.** For `A(t) = −a I + b(t) J` with `b` continuous
and `T`-periodic and `θ` an antiderivative of `b`: `Φ(t, s) = e^{−a(t − s)} R(θ(t) − θ(s))` for
`s ≤ t`, `R` the rotation matrix. -/
@[tmio T, powerlib_foundation] theorem transition_rotA (hb : Continuous b) (hbT : Periodic b T)
    (hT : 0 < T) (hθ : ∀ t, HasDerivAt θ (b t) t) {s t : ℝ} (hst : s ≤ t) :
    Periodic.transition (rotA a b) t s = Real.exp (-(a * (t - s))) • rotM (θ t - θ s) := by
  have hA := continuous_rotA' (a := a) hb
  obtain ⟨M, hM⟩ := Periodic.exists_bound_of_periodic hA (fun t => by
    simp only [rotA, hbT t]) hT
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] with hJ
  set f₁ : ℝ → ℝ := fun r => Real.exp (-(a * (r - s))) * Real.cos (θ r - θ s) with hf₁
  set f₂ : ℝ → ℝ := fun r => Real.exp (-(a * (r - s))) * Real.sin (θ r - θ s) with hf₂
  have hY : ∀ r, Real.exp (-(a * (r - s))) • rotM (θ r - θ s) =
      f₁ r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + f₂ r • J := fun r => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotM, hf₁, hf₂, hJ]
  have hE : ∀ r, HasDerivAt (fun r => Real.exp (-(a * (r - s)))) (-a * Real.exp (-(a * (r - s))))
      r := fun r => by
    have h1 : HasDerivAt (fun r => -(a * (r - s))) (-a) r := by
      have h0 := ((hasDerivAt_id r).sub_const s).const_mul (-a)
      simp only [id, mul_one] at h0
      convert h0 using 2
      ring
    convert h1.exp using 1; ring
  have hd₁ : ∀ r, HasDerivAt f₁ (-a * f₁ r - b r * f₂ r) r := fun r => by
    have h := (hE r).mul (((hθ r).sub_const (θ s)).cos)
    convert h using 1; simp only [hf₁, hf₂]; ring
  have hd₂ : ∀ r, HasDerivAt f₂ (-a * f₂ r + b r * f₁ r) r := fun r => by
    have h := (hE r).mul (((hθ r).sub_const (θ s)).sin)
    convert h using 1; simp only [hf₁, hf₂]; ring
  have hcurve : IsIntegralCurveOn (fun r => f₁ r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + f₂ r • J)
      (Periodic.matField (rotA a b)) (Ici s) := fun r _ => by
    refine (((hd₁ r).smul_const _).add ((hd₂ r).smul_const _)).hasDerivWithinAt.congr_deriv ?_
    simp only [Periodic.matField]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotA, hJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h := Periodic.transition_unique hA hM hcurve t hst
  rw [hY t, h]
  have h0 : f₁ s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + f₂ s • J = 1 := by
    simp [hf₁, hf₂]
  rw [h0, Matrix.mul_one]

end Rotation

section RotationCov

open scoped Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

variable {a T : ℝ} {b : ℝ → ℝ}

/-- **The rotating frame is visible at nonzero lag.** For `A(t) = −a I + b(t) J` (`a ≠ 0`, `b`
continuous `T`-periodic) with Schur-stable monodromy and isotropic intensity `σ² I`, the periodic
lag-`τ` autocovariance of `x₁` is `R₁₁(t + τ, t) = e^{−aτ} (σ²/(2a)) cos ∫_t^{t+τ} b`
(`τ ≥ 0`): unlike the zero-lag covariance (`rotation_zeroLag_stationary`) it varies with `t`
whenever `∫_t^{t+τ} b` does. -/
@[tmio T, powerlib_foundation] theorem rotation_lag_autoCov (ha : a ≠ 0) (hb : Continuous b)
    (hbT : Periodic b T) (hT : 0 < T)
    (hρ : spectralRadius ℂ ((Periodic.monodromy (rotA a b) T 0).map (algebraMap ℝ ℂ)) < 1)
    (σ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    Stochastic.PeriodicSDE.autoCov (Periodic.transition (rotA a b))
        (σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) τ 0 0 t =
      Real.exp (-(a * τ)) * (σ ^ 2 / (2 * a)) * Real.cos (∫ r in t..t + τ, b r) := by
  have hA := continuous_rotA' (a := a) hb
  have hP : Periodic (rotA a b) T := fun t => by simp only [rotA, hbT t]
  obtain ⟨K, β, hβ, hK⟩ := Stochastic.PeriodicCov.exists_decay hA hP hT hρ
  have hΦ := Dynamics.stm_hasDerivAt (X := Fin 2) hA
  have hΦ0 : ∀ s, Periodic.transition (rotA a b) s s = 1 :=
    LinearSystems.stateTransitionMatrix_self
  have hconst := Stochastic.PeriodicCov.eq_pullbackCov_of_periodic hA continuous_const hΦ hΦ0
    hβ hK (q := ‖σ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖) (fun _ => le_rfl)
    (fun t => rotA_const_solution ha σ t) hT (fun _ => rfl)
  have hθ : ∀ t, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, b r) (b t) t := fun t =>
    (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  have htr := transition_rotA (a := a) hb hbT hT hθ (s := t) (t := t + τ) (by linarith)
  unfold Stochastic.PeriodicSDE.autoCov
  rw [← congrFun hconst t, htr, intervalIntegral.integral_interval_sub_left
    (hb.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  simp [rotM, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end RotationCov

end CyclicFirstOrder
end powerlib.ParametricResonance
