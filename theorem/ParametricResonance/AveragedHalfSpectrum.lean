import theorem.Stochastic.PeriodicCovariance
import theorem.Stochastic.SpectralDensity

/-! # The period-averaged half-frequency spectrum of a noise-driven periodic system

`ModeMeterSpectrum.half_frequency_spectrum` gives the noise version of the flip precursor for the
record sampled once per pump period: the spectral density of the stroboscopic mode coordinate at
`θ = π` is `(wᵀQw)/(1 + μ)²`. This file proves the continuous-time version. The response of
`dx = A(t) x dt + B dw` (`T`-periodic `A`, exponentially stable) is cyclostationary: in the periodic
regime its lag-`τ` autocovariance is `Φ(t + τ, t) P̄(t)` (`PeriodicSDE.autoCov`, `P̄` the periodic
covariance `PeriodicCov.pullbackCov`), periodic in `t`. A cyclostationary process has the
period-averaged autocovariance `r̄(τ) = T⁻¹ ∫₀ᵀ R(t + τ, t) dt` and the averaged spectral density
`S̄(ν) = ∫ r̄(|τ|) e^{−iντ} dτ` (`Periodogram.spectralDensity`). For a real multiplier `μ` of the
monodromy with left eigenvector `w` the observable is the Floquet mode coordinate
`y(t) = ℓ(t) · x(t)`, `ℓ` the `T`-periodic left Floquet vector (`modeVec`; `ℓ(jT) = w`, so the
strobe samples of `y` are the mode coordinate of `ModeMeterSpectrum`). Its averaged
autocovariance is geometric from period to period, `r̄(kT + σ) = μᵏ h(σ)`, with an explicit
profile `h` (`avgModeCov_cell`); summing over the periods and integrating by parts on one cell
gives the exact averaged spectrum at the pump half frequency `Ω/2 = π/T`:
`S̄(π/T) = (2/(π (1 + μ)²)) ∫₀ᵀ g(t) sin(πt/T) dt`, `g(t) = μ⁻² uₜᵀ G_t uₜ` the noise injected
into the mode over one period from phase `t` (`half_frequency_avg_spectrum`). As `μ → −1` with
the noise fixed it grows like `1/(1 + μ)²`, as in the stroboscopic case; the relation is an
identity, with no remainder.

Scope.
* Deterministic matrix analysis on `Fin n`: an abstract fundamental matrix `Φ` of `ẋ = A(t) x`
  (`A` continuous) with `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}` (Frobenius norm) and
  `Φ(t + T, s + T) = Φ(t, s)` (for `Periodic.transition A` with Schur-stable monodromy these are
  `PeriodicCov.exists_decay`, `PeriodicCov.transition_shift`); constant noise intensity
  `K_c = B Q_w Bᵀ`; a real multiplier `0 < |μ| < 1` with a left eigenvector `w` of `Φ(T, 0)`.
* Stochastic meaning (not restated here): `Φ(t + τ, t) P̄(t)` is the periodic-regime
  autocovariance of the pathwise solution, which the covariance from any initial state
  approaches at the rate `e^{−β(τ + 2s)}` (`PeriodicSDE.abs_covariance_ltvSol_sub_le`).
* Only the Floquet mode coordinate is treated, for which the relation is exact. The averaged
  spectrum of an arbitrary fixed output `c · x` near the flip (the mode part plus the
  contribution of the other multipliers and the cross terms) is not stated here; its averaged
  autocovariance splits into a part geometric with ratio `μ` and a remainder `O(ρᵏ)`
  (`AveragedOutput.avgStateCov_split`), and its half-frequency density is the mode term plus an
  explicit remainder (`AveragedOutput.half_frequency_output_spectrum`), dominated by the
  `1/(1 + μ)²` law as `μ → −1` (`AveragedOutput.half_frequency_output_dominance`).
* Generic mathematics; no model family, no measured record.

Source: wave-14 brief H3, item 2 (wave-13 report G3b, item 1: "the continuous-time, time-averaged
spectral density of the cyclostationary response is missing"); W. A. Gardner,
*Cyclostationarity in Communications and Signal Processing*, IEEE Press (1994) (time-averaged
autocorrelation and spectrum of a cyclostationary process); S. Bittanti, P. Colaneri, *Periodic
Systems: Filtering and Control*, Springer (2009) (periodic Lyapunov and Stein equations); IEEE
PES TR-110 "Forced Oscillations in Power Systems" (2023) §2.1 and §3.6 (ambient records);
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026);
`ModeMeterSpectrum.half_frequency_spectrum`, `PeriodicCov.pullbackCov_strobe`.

Results.
* `integral_Ioi_geometric` — a function geometric from period cell to period cell,
  `f(kT + σ) = cᵏ φ(σ)` with `|c| < 1`, is integrable on `(0, ∞)` with
  `∫₀^∞ f = (∫₀ᵀ φ)/(1 − c)`.
* `integral_Ioi_geometric_approx` — the same up to a summable remainder: if
  `|f(a + kT + σ) − cᵏ φ(σ)| ≤ D_k`, then `|∫_a^∞ f − (∫₀ᵀ φ)/(1 − c)| ≤ T ∑ D_k`.
* `spectralDensity_abs` — the spectral density of an even extension `r(|·|)` is
  `2 ∫₀^∞ r(τ) cos(ωτ) dτ`.
* `modeVec`, `avgModeCov` — the periodic left Floquet vector and the period-averaged
  autocovariance of the mode coordinate.
* `mode_stein` — the Stein equation of the mode coordinate at phase `t`:
  `(1 − μ²) uₜᵀ P̄(t) uₜ = uₜᵀ G_t uₜ`, `uₜ = Φ(T, t)ᵀ w`.
* `half_frequency_avg_spectrum` — `r̄(|·|)` is integrable and
  `S̄(π/T) = (2/(π (1 + μ)²)) ∫₀ᵀ g(t) sin(πt/T) dt`.

Corrections.
* `ModeMeterSpectrum` (Corrections) and `PrecursorChannels` (Scope) record the continuous-time
  averaged spectrum as not formalized; for the Floquet mode coordinate it is
  `half_frequency_avg_spectrum`, and the `1/(1 + μ)²` law of the stroboscopic record carries over
  exactly.

Family and connection conclusions.
None: static evidence on linear periodic systems (second moments).
-/

noncomputable section
namespace powerlib.ParametricResonance.AveragedSpectrum

open MeasureTheory Set Filter Matrix Function
open powerlib.LinearAlgebra powerlib.Stochastic.PeriodicCov
open scoped Topology Matrix.Norms.Frobenius

attribute [local instance] powerlib.LinearAlgebra.frobeniusENormedAddMonoid

/-! ## Functions geometric from period to period -/

section Geometric

variable {T c : ℝ} {f φ : ℝ → ℝ}

/-- The period cells `[kT, (k + 1)T)` tile `[0, ∞)`. -/
@[tmio T, powerlib_foundation] private theorem iUnion_cells (hT : 0 < T) :
    (⋃ k : ℕ, Ico (k * T) ((k + 1) * T)) = Ici 0 := by
  ext x
  simp only [mem_iUnion, mem_Ico, mem_Ici]
  constructor
  · rintro ⟨k, hk, -⟩
    exact (by positivity : (0 : ℝ) ≤ k * T).trans hk
  · intro hx
    refine ⟨⌊x / T⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg hx hT.le)
      rwa [le_div_iff₀ hT] at this
    · have := Nat.lt_floor_add_one (x / T)
      rwa [div_lt_iff₀ hT] at this

@[tmio T, powerlib_foundation] private theorem cells_disjoint (hT : 0 < T) :
    Pairwise (Disjoint on fun k : ℕ => Ico (k * T) ((k + 1) * T)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  have h1 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (hi.1.trans_lt hj.2) hT.le
  have h2 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (hj.1.trans_lt hi.2) hT.le
  have h1' : i < j + 1 := by exact_mod_cast h1
  have h2' : j < i + 1 := by exact_mod_cast h2
  omega

/-- On the cell `[kT, (k + 1)T)` a period-geometric function is `c^k φ(τ − kT)`. -/
@[tmio T, powerlib_foundation] private theorem eqOn_cell
    (hf : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → f (k * T + σ) = c ^ k * φ σ) (k : ℕ) :
    EqOn f (fun τ => c ^ k * φ (τ - k * T)) (Ico (k * T) ((k + 1) * T)) := fun τ hτ => by
  have h := hf k (τ - k * T) (by linarith [hτ.1]) (by linarith [hτ.2])
  rwa [add_sub_cancel] at h

@[tmio T, powerlib_foundation] private theorem integral_cell (hT : 0 < T) (hφ : Continuous φ)
    (hf : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → f (k * T + σ) = c ^ k * φ σ) (k : ℕ) :
    IntegrableOn f (Ico (k * T) ((k + 1) * T)) ∧
      ∫ τ in Ico (k * T) ((k + 1) * T), f τ = c ^ k * ∫ σ in (0 : ℝ)..T, φ σ := by
  have hc : Continuous fun τ => c ^ k * φ (τ - k * T) := by fun_prop
  have hle : k * T ≤ (k + 1) * T := by nlinarith
  refine ⟨((hc.integrableOn_Icc).mono_set Ico_subset_Icc_self).congr_fun
    (eqOn_cell hf k).symm measurableSet_Ico, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico (eqOn_cell hf k), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

/-- **A period-geometric function on the half-line.** If `f(kT + σ) = c^k φ(σ)` for every
`k ∈ ℕ` and `σ ∈ [0, T)`, with `φ` continuous and `|c| < 1`, then `f` is integrable on `(0, ∞)`
and `∫₀^∞ f = (∫₀ᵀ φ)/(1 − c)` (the sum over the period cells is geometric). -/
@[tmio T, powerlib_foundation] theorem integral_Ioi_geometric (hT : 0 < T)
    (hc : |c| < 1) (hφ : Continuous φ)
    (hf : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → f (k * T + σ) = c ^ k * φ σ) :
    IntegrableOn f (Ioi 0) ∧ ∫ τ in Ioi 0, f τ = (∫ σ in (0 : ℝ)..T, φ σ) / (1 - c) := by
  have hn : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → |f (k * T + σ)| = |c| ^ k * |φ σ| := fun k σ h0 h1 => by
    rw [hf k σ h0 h1, abs_mul, abs_pow]
  have hnorm : ∀ k : ℕ, ∫ τ in Ico (k * T) ((k + 1) * T), ‖f τ‖ =
      |c| ^ k * ∫ σ in (0 : ℝ)..T, |φ σ| := fun k => by
    simp only [Real.norm_eq_abs]
    exact (integral_cell (f := fun τ => |f τ|) hT hφ.abs hn k).2
  have hint : IntegrableOn f (⋃ k : ℕ, Ico (k * T) ((k + 1) * T)) :=
    integrableOn_iUnion_of_summable_integral_norm (fun k => (integral_cell hT hφ hf k).1)
      (by simp only [hnorm]
          exact (summable_geometric_of_lt_one (abs_nonneg c) hc).mul_right _)
  rw [iUnion_cells hT] at hint
  refine ⟨hint.mono_set Ioi_subset_Ici_self, ?_⟩
  have hs := hasSum_integral_iUnion (fun k : ℕ => measurableSet_Ico) (cells_disjoint hT)
    (by rwa [iUnion_cells hT])
  simp only [fun k => (integral_cell hT hφ hf k).2] at hs
  rw [iUnion_cells hT, integral_Ici_eq_integral_Ioi] at hs
  have hg := (hasSum_geometric_of_abs_lt_one hc).mul_right (∫ σ in (0 : ℝ)..T, φ σ)
  rw [hs.unique hg, div_eq_inv_mul]

/-- **A period-geometric function up to a summable remainder.** Let `T > 0`, `|c| < 1`, `φ`
continuous, `f` integrable on every cell `[a + kT, a + (k + 1)T)` and
`|f(a + kT + σ) − c^k φ(σ)| ≤ D_k` for every `k ∈ ℕ` and `σ ∈ [0, T)`, with `(D_k)` summable.
Then `f` is integrable on `(a, ∞)` and
`|∫_a^∞ f − (∫₀ᵀ φ)/(1 − c)| ≤ T ∑ₖ D_k`: the cell sum of `integral_Ioi_geometric`, with each
cell integral off its geometric value by at most `T D_k`. -/
@[tmio T, powerlib_foundation] theorem integral_Ioi_geometric_approx (hT : 0 < T)
    (hc : |c| < 1) (hφ : Continuous φ) (a : ℝ)
    (hfi : ∀ k : ℕ, IntegrableOn f (Ico (a + k * T) (a + (k + 1) * T))) {D : ℕ → ℝ}
    (hD : Summable D)
    (hf : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → |f (a + k * T + σ) - c ^ k * φ σ| ≤ D k) :
    IntegrableOn f (Ioi a) ∧
      |(∫ τ in Ioi a, f τ) - (∫ σ in (0 : ℝ)..T, φ σ) / (1 - c)| ≤ T * ∑' k, D k := by
  set S : ℕ → Set ℝ := fun k => Ico (a + k * T) (a + (k + 1) * T) with hSdef
  have hSi : ∀ k, S k = (fun x => a + x) '' Ico (k * T) ((k + 1) * T) := fun k => by
    rw [hSdef, Set.image_const_add_Ico]
  have hU : (⋃ k, S k) = Ici a := by
    simp only [hSi, ← Set.image_iUnion, iUnion_cells hT, Set.image_const_add_Ici, add_zero]
  have hdisj : Pairwise (Disjoint on S) := fun i j hij => by
    simp only [Function.onFun, hSi]
    exact (Set.disjoint_image_iff (add_right_injective a)).2 (cells_disjoint hT hij)
  have hvol : ∀ k, volume (S k) = ENNReal.ofReal T := fun k => by
    rw [hSdef, Real.volume_Ico]; congr 1; ring
  have hvolr : ∀ k, volume.real (S k) = T := fun k => by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hT.le]
  have hmem : ∀ k, ∀ τ ∈ S k, 0 ≤ τ - a - k * T ∧ τ - a - k * T < T := fun k τ hτ => by
    obtain ⟨h1, h2⟩ := hτ
    constructor <;> nlinarith
  have hrw : ∀ k τ, a + k * T + (τ - a - k * T) = τ := fun k τ => by ring
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Icc 0 T))
  have hpt : ∀ k, ∀ τ ∈ S k, ‖f τ‖ ≤ |c| ^ k * Mφ + D k := fun k τ hτ => by
    obtain ⟨h0, h1⟩ := hmem k τ hτ
    have h := hf k _ h0 h1
    rw [hrw] at h
    have hφb := hMφ _ ⟨h0, h1.le⟩
    rw [Real.norm_eq_abs] at hφb ⊢
    calc |f τ| ≤ |c ^ k * φ (τ - a - k * T)| + D k := by
          have := abs_sub_abs_le_abs_sub (f τ) (c ^ k * φ (τ - a - k * T)); linarith
      _ ≤ |c| ^ k * Mφ + D k := by
          rw [abs_mul, abs_pow]; gcongr
  have hnorm : ∀ k, ∫ τ in S k, ‖f τ‖ ≤ (|c| ^ k * Mφ + D k) * T := fun k => by
    have h := norm_setIntegral_le_of_norm_le_const (hvol k ▸ ENNReal.ofReal_lt_top)
      (f := fun τ => ‖f τ‖) (fun τ hτ => by rw [norm_norm]; exact hpt k τ hτ)
    rw [hvolr] at h
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)
  have hsum : Summable fun k => ∫ τ in S k, ‖f τ‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hnorm ?_
    exact (((summable_geometric_of_lt_one (abs_nonneg c) hc).mul_right Mφ).add hD).mul_right T
  have hint : IntegrableOn f (⋃ k, S k) := integrableOn_iUnion_of_summable_integral_norm hfi hsum
  rw [hU] at hint
  refine ⟨hint.mono_set Ioi_subset_Ici_self, ?_⟩
  have hs := hasSum_integral_iUnion (fun k => measurableSet_Ico) hdisj (by rwa [hU])
  rw [hU, integral_Ici_eq_integral_Ioi] at hs
  have hgeo : ∀ k : ℕ, ∫ τ in S k, c ^ k * φ (τ - a - k * T) =
      c ^ k * ∫ σ in (0 : ℝ)..T, φ σ := fun k => by
    have hle : a + k * T ≤ a + (k + 1) * T := by nlinarith
    rw [hSdef, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const_mul]
    congr 1
    rw [show (fun τ => φ (τ - a - k * T)) = fun τ => φ (τ - (a + k * T)) from
      funext fun τ => by ring_nf, intervalIntegral.integral_comp_sub_right]
    congr 1 <;> ring
  have hcell : ∀ k : ℕ, |(∫ τ in S k, f τ) - c ^ k * ∫ σ in (0 : ℝ)..T, φ σ| ≤ T * D k :=
    fun k => by
    have hgi : IntegrableOn (fun τ => c ^ k * φ (τ - a - k * T)) (S k) :=
      ((by fun_prop : Continuous fun τ => c ^ k * φ (τ - a - k * T)).integrableOn_Icc
        (a := a + k * T) (b := a + (k + 1) * T)).mono_set Ico_subset_Icc_self
    rw [← hgeo, ← integral_sub (hfi k) hgi]
    have h := norm_setIntegral_le_of_norm_le_const (hvol k ▸ ENNReal.ofReal_lt_top)
      (f := fun τ => f τ - c ^ k * φ (τ - a - k * T)) (C := D k) (fun τ hτ => by
        obtain ⟨h0, h1⟩ := hmem k τ hτ
        have h := hf k _ h0 h1
        rwa [hrw, ← Real.norm_eq_abs] at h)
    rw [hvolr, Real.norm_eq_abs] at h
    linarith
  have hg := (hasSum_geometric_of_abs_lt_one hc).mul_right (∫ σ in (0 : ℝ)..T, φ σ)
  have hd := hs.sub hg
  have hTD := hD.hasSum.mul_left T
  have hup := hasSum_le (fun k => (le_abs_self _).trans (hcell k)) hd hTD
  have hlo := hasSum_le (fun k => (neg_le_abs _).trans (hcell k)) hd.neg hTD
  rw [abs_le]
  constructor <;> [skip; skip] <;> rw [div_eq_inv_mul] <;> linarith

end Geometric

/-! ## Spectral density of an even extension -/

/-- **The spectral density of an even covariance.** If `r` is integrable on `(0, ∞)`, its even
extension `τ ↦ r(|τ|)` is integrable and its spectral density is real:
`S(ω) = 2 ∫₀^∞ r(τ) cos(ωτ) dτ`. -/
@[tmio T, powerlib_foundation] theorem spectralDensity_abs {r : ℝ → ℝ}
    (hr : IntegrableOn r (Ioi 0)) (ω : ℝ) :
    Integrable (fun τ => r |τ|) ∧ Stochastic.Periodogram.spectralDensity (fun τ => r |τ|) ω =
      ((2 * ∫ x in Ioi 0, r x * Real.cos (ω * x) : ℝ) : ℂ) := by
  set R : ℝ → ℝ := fun τ => r |τ| with hRdef
  have hR1 : IntegrableOn R (Ioi 0) :=
    hr.congr_fun (fun x hx => by simp [hRdef, abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi
  have hR2 : IntegrableOn R (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, hRdef, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hR1
  have hRi : Integrable R := by
    have := hR2.union hR1
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hRi, ?_⟩
  unfold Stochastic.Periodogram.spectralDensity
  rw [← integral_re_add_im (Stochastic.Periodogram.integrable_spectralIntegrand hRi ω)]
  have hexp : ∀ τ : ℝ, -(↑ω * ↑τ) * Complex.I = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := fun τ => by
    push_cast; ring
  have hre : ∀ τ, RCLike.re ((R τ : ℂ) * Complex.exp (-(↑ω * ↑τ) * Complex.I)) =
      (fun x => r x * Real.cos (ω * x)) |τ| := fun τ => by
    rw [hexp, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, hRdef]
    simp only
    rcases abs_choice τ with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  have him : ∀ τ, RCLike.im ((R τ : ℂ) * Complex.exp (-(↑ω * ↑τ) * Complex.I)) =
      -(R τ * Real.sin (ω * τ)) := fun τ => by
    rw [hexp, RCLike.im_to_complex, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, mul_neg]
  have hodd : ∫ τ, R τ * Real.sin (ω * τ) = 0 := by
    have h1 := integral_neg_eq_self (fun τ => R τ * Real.sin (ω * τ)) (volume : Measure ℝ)
    have h2 : (fun τ => R (-τ) * Real.sin (ω * -τ)) = fun τ => -(R τ * Real.sin (ω * τ)) :=
      funext fun τ => by rw [hRdef]; simp only [abs_neg, mul_neg, Real.sin_neg]
    simp only [h2, integral_neg] at h1
    linarith
  simp only [hre, him, integral_neg, hodd, neg_zero]
  rw [integral_comp_abs (f := fun y => r y * Real.cos (ω * y)), RCLike.ofReal_zero, zero_mul,
    add_zero]
  rfl

/-! ## The cell profile at the half frequency -/

section Profile

/-- **Integration by parts on one cell.** For continuous `v` and `T > 0`, the profile
`h(σ) = T⁻¹ (∫₀^{T−σ} v + μ ∫_{T−σ}^T v)` satisfies
`∫₀ᵀ h(σ) cos(πσ/T) dσ = ((1 − μ)/π) ∫₀ᵀ v(t) sin(πt/T) dt`. -/
@[tmio T, powerlib_foundation] private theorem integral_profile_cos {T : ℝ} (hT : 0 < T)
    {v : ℝ → ℝ} (hv : Continuous v) (μ : ℝ) :
    ∫ σ in (0 : ℝ)..T, T⁻¹ * ((∫ t in (0 : ℝ)..(T - σ), v t) + μ * ∫ t in (T - σ)..T, v t) *
      Real.cos (Real.pi / T * σ) =
    (1 - μ) / Real.pi * ∫ t in (0 : ℝ)..T, v t * Real.sin (Real.pi / T * t) := by
  set V : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, v t with hV
  have hVd : ∀ x, HasDerivAt V (v x) x := fun x => (hv.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun x => (hVd x).continuousAt
  have hsplit : ∀ σ, (∫ t in (T - σ)..T, v t) = V T - V (T - σ) := fun σ => by
    rw [hV]; simp only
    rw [intervalIntegral.integral_interval_sub_left (hv.intervalIntegrable _ _)
      (hv.intervalIntegrable _ _)]
  set a := Real.pi / T with ha
  have haT : T / Real.pi * a = 1 := by rw [ha]; field_simp
  set H : ℝ → ℝ := fun σ => T⁻¹ * ((1 - μ) * V (T - σ) + μ * V T) with hH
  set F : ℝ → ℝ := fun σ => T / Real.pi * Real.sin (a * σ) * H σ with hF
  have hFd : ∀ σ, HasDerivAt F (Real.cos (a * σ) * H σ -
      (1 - μ) / Real.pi * (Real.sin (a * σ) * v (T - σ))) σ := fun σ => by
    have h1 : HasDerivAt (fun σ => Real.sin (a * σ)) (Real.cos (a * σ) * a) σ := by
      simpa using ((hasDerivAt_id σ).const_mul a).sin
    have h2 : HasDerivAt (fun σ => V (T - σ)) (v (T - σ) * (-1)) σ := by
      have := (hVd (T - σ)).comp σ ((hasDerivAt_id σ).const_sub T)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt H (T⁻¹ * ((1 - μ) * (v (T - σ) * (-1)))) σ := by
      simpa [hH] using ((h2.const_mul (1 - μ)).add_const (μ * V T)).const_mul T⁻¹
    have h4 := (h1.const_mul (T / Real.pi)).mul h3
    convert h4 using 1
    have hT0 : T ≠ 0 := hT.ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hH, ha]; simp only; field_simp; ring
  have hHc : Continuous H := by rw [hH]; fun_prop
  have hcont : Continuous fun σ => Real.cos (a * σ) * H σ -
      (1 - μ) / Real.pi * (Real.sin (a * σ) * v (T - σ)) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hFd σ)
    (hcont.intervalIntegrable 0 T)
  have hFT : F T - F 0 = 0 := by
    show T / Real.pi * Real.sin (a * T) * H T - T / Real.pi * Real.sin (a * 0) * H 0 = 0
    rw [ha, div_mul_cancel₀ _ hT.ne']; simp
  rw [hFT, intervalIntegral.integral_sub ((by fun_prop : Continuous fun σ =>
      Real.cos (a * σ) * H σ).intervalIntegrable _ _) ((by fun_prop : Continuous fun σ =>
      (1 - μ) / Real.pi * (Real.sin (a * σ) * v (T - σ))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hFTC
  have hlhs : (∫ σ in (0 : ℝ)..T, T⁻¹ * ((∫ t in (0 : ℝ)..(T - σ), v t) +
      μ * ∫ t in (T - σ)..T, v t) * Real.cos (Real.pi / T * σ)) =
      ∫ σ in (0 : ℝ)..T, Real.cos (a * σ) * H σ := by
    refine intervalIntegral.integral_congr fun σ _ => ?_
    rw [hsplit σ, hH]; simp only [hV]; ring
  rw [hlhs, hFTC]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t => Real.sin (a * (T - t)) * v t) (a := 0) (b := T) T
  simp only [sub_sub_cancel, sub_zero, sub_self] at hsub
  rw [hsub]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show a * (T - t) = Real.pi - a * t by rw [ha]; field_simp, Real.sin_pi_sub]
  ring

end Profile

/-! ## The Floquet mode coordinate -/

section Mode

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
  {T μ : ℝ} {w : Fin n → ℝ}

/-- The `T`-periodic left Floquet vector of a multiplier `μ` with left eigenvector `w` of the
monodromy `Φ(T, 0)`: `ℓ(t)ᵀ = μ⁻¹ wᵀ Φ((j + 1)T, t)` on the cell `[jT, (j + 1)T)`. The mode
coordinate of a state `x(t)` is `ℓ(t) · x(t)`; at the strobe times `ℓ(jT) · x = w · x`. -/
def modeVec (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (T μ : ℝ) (w : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  μ⁻¹ • (w ᵥ* Φ (T * (⌊t / T⌋ + 1)) t)

/-- The period average `r̄(τ) = T⁻¹ ∫₀ᵀ ℓ(t + τ)ᵀ Φ(t + τ, t) P̄(t) ℓ(t) dt` of the lag-`τ`
autocovariance of the mode coordinate in the periodic regime (`P̄ = pullbackCov Φ (K_c)`, the
periodic covariance of `dx = A(t) x dt + B dw` with `K_c = B Q_w Bᵀ`). -/
def avgModeCov (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (Kc : Matrix (Fin n) (Fin n) ℝ)
    (T μ : ℝ) (w : Fin n → ℝ) (τ : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, modeVec Φ T μ w (t + τ) ⬝ᵥ
    ((Φ (t + τ) t * pullbackCov Φ (fun _ => Kc) t) *ᵥ modeVec Φ T μ w t)

/-- `wᵀ Φ((k + 1)T, T) = μᵏ wᵀ`. -/
@[tmio T, powerlib_foundation] private theorem vecMul_fund_periods (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (hT : 0 ≤ T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (hw : w ᵥ* Φ T 0 = μ • w) (k : ℕ) : w ᵥ* Φ (T * (k + 1)) T = μ ^ k • w := by
  induction k with
  | zero => simp [hΦ0]
  | succ k ih =>
    have h1 : Φ (T * ((k + 1 : ℕ) + 1)) T = Φ (T * (k + 1)) T * Φ (T + T) T := by
      rw [← hper T (T * (k + 1)) (by nlinarith), fund_cocycle hA hΦ hΦ0]
      push_cast; ring_nf
    have h2 : Φ (T + T) T = Φ T 0 := by simpa using hper 0 T hT
    rw [h1, h2, ← vecMul_vecMul, ih, smul_vecMul, hw, smul_smul, pow_succ]

/-- On the phase cell `[0, T)` the Floquet vector is `μ⁻¹ wᵀ Φ(T, t)`. -/
@[tmio T, powerlib_foundation] private theorem modeVec_cell (hT : 0 < T) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t < T) : modeVec Φ T μ w t = μ⁻¹ • (w ᵥ* Φ T t) := by
  have hfl : ⌊t / T⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using div_nonneg ht0 hT.le, by
    rw [Int.cast_zero, zero_add, div_lt_one hT]; exact htT⟩
  simp [modeVec, hfl]

/-- **The mode coordinate is geometric along the lag.** For `t ∈ [0, T)` and
`kT ≤ t + τ < (k + 1)T`: `ℓ(t + τ)ᵀ Φ(t + τ, t) P ℓ(t) = μᵏ μ⁻² (wᵀΦ(T, t)) P (wᵀΦ(T, t))ᵀ`
for every matrix `P`. -/
@[tmio T, powerlib_foundation] private theorem modeVec_lag (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (hw : w ᵥ* Φ T 0 = μ • w) (P : Matrix (Fin n) (Fin n) ℝ) {t τ : ℝ} (ht0 : 0 ≤ t)
    (htT : t < T) {k : ℕ} (hk1 : k * T ≤ t + τ) (hk2 : t + τ < (k + 1) * T) :
    modeVec Φ T μ w (t + τ) ⬝ᵥ ((Φ (t + τ) t * P) *ᵥ modeVec Φ T μ w t) =
      μ ^ k * (μ⁻¹ ^ 2 * ((w ᵥ* Φ T t) ⬝ᵥ (P *ᵥ (w ᵥ* Φ T t)))) := by
  have hfl : ⌊(t + τ) / T⌋ = (k : ℤ) := Int.floor_eq_iff.2
    ⟨by rw [le_div_iff₀ hT]; push_cast; linarith, by rw [div_lt_iff₀ hT]; push_cast; linarith⟩
  have hm1 : modeVec Φ T μ w (t + τ) = μ⁻¹ • (w ᵥ* Φ (T * (k + 1)) (t + τ)) := by
    simp only [modeVec, hfl]; push_cast; rfl
  have hv : (w ᵥ* Φ (T * (k + 1)) (t + τ)) ᵥ* Φ (t + τ) t = μ ^ k • (w ᵥ* Φ T t) := by
    rw [vecMul_vecMul, fund_cocycle hA hΦ hΦ0, ← fund_cocycle hA hΦ hΦ0 _ T t,
      ← vecMul_vecMul, vecMul_fund_periods hA hΦ hΦ0 hT.le hper hw k, smul_vecMul]
  rw [hm1, modeVec_cell hT ht0 htT, ← mulVec_mulVec, dotProduct_mulVec, smul_vecMul, hv,
    mulVec_smul, smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- `(wᵀΦ(T, t)) Φ(t + T, t) = μ wᵀΦ(T, t)` for `t ≥ 0`: `wᵀΦ(T, t)` is a left eigenvector of
the monodromy at phase `t`. -/
@[tmio T, powerlib_foundation] private theorem vecMul_monodromy_phase (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s) (hw : w ᵥ* Φ T 0 = μ • w) {t : ℝ}
    (ht : 0 ≤ t) : (w ᵥ* Φ T t) ᵥ* Φ (t + T) t = μ • (w ᵥ* Φ T t) := by
  have h1 : Φ (t + T) T = Φ t 0 := by simpa using hper 0 t ht
  rw [vecMul_vecMul, ← fund_cocycle hA hΦ hΦ0 (t + T) T t, h1, ← Matrix.mul_assoc,
    fund_cocycle hA hΦ hΦ0, ← vecMul_vecMul, hw, smul_vecMul]

/-- **The averaged mode covariance on a lag cell.** For `σ ∈ [0, T)`:
`r̄(kT + σ) = μᵏ T⁻¹ (∫₀^{T−σ} v + μ ∫_{T−σ}^T v)` with
`v(t) = μ⁻² (wᵀΦ(T, t)) P̄(t) (wᵀΦ(T, t))ᵀ`. -/
@[tmio T, powerlib_foundation] private theorem avgModeCov_cell (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (hw : w ᵥ* Φ T 0 = μ • w) (Kc : Matrix (Fin n) (Fin n) ℝ) {v : ℝ → ℝ} (hv : Continuous v)
    (hvdef : ∀ t, v t = μ⁻¹ ^ 2 *
      ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ (w ᵥ* Φ T t))))
    (k : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσT : σ < T) :
    avgModeCov Φ Kc T μ w (k * T + σ) =
      μ ^ k * (T⁻¹ * ((∫ t in (0 : ℝ)..(T - σ), v t) + μ * ∫ t in (T - σ)..T, v t)) := by
  set f : ℝ → ℝ := fun t => modeVec Φ T μ w (t + (k * T + σ)) ⬝ᵥ
    ((Φ (t + (k * T + σ)) t * pullbackCov Φ (fun _ => Kc) t) *ᵥ modeVec Φ T μ w t) with hf
  have e1 : EqOn f (fun t => μ ^ k * v t) (Ioo 0 (T - σ)) := fun t ht => by
    simp only [hf, hvdef]
    exact modeVec_lag hA hΦ hΦ0 hT hper hw _ ht.1.le (by linarith [ht.2]) (by linarith [ht.1])
      (by linarith [ht.2])
  have e2 : EqOn f (fun t => μ ^ (k + 1) * v t) (Ioo (T - σ) T) := fun t ht => by
    simp only [hf, hvdef]
    refine modeVec_lag hA hΦ hΦ0 hT hper hw _ (by linarith [ht.1]) ht.2 ?_ ?_
    · push_cast; linarith [ht.1]
    · push_cast; linarith [ht.2]
  have hc1 : Continuous fun t => μ ^ k * v t := by fun_prop
  have hc2 : Continuous fun t => μ ^ (k + 1) * v t := by fun_prop
  have hle1 : (0 : ℝ) ≤ T - σ := by linarith
  have hle2 : T - σ ≤ T := by linarith
  have hi1 : IntervalIntegrable f volume 0 (T - σ) :=
    (hc1.intervalIntegrable _ _).congr_uIoo (by rw [uIoo_of_le hle1]; exact e1.symm)
  have hi2 : IntervalIntegrable f volume (T - σ) T :=
    (hc2.intervalIntegrable _ _).congr_uIoo (by rw [uIoo_of_le hle2]; exact e2.symm)
  have hsum : (∫ t in (0 : ℝ)..T, f t) =
      (∫ t in (0 : ℝ)..(T - σ), f t) + ∫ t in (T - σ)..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rw [avgModeCov, ← hf, hsum, intervalIntegral.integral_congr_Ioo_of_le hle1 e1,
    intervalIntegral.integral_congr_Ioo_of_le hle2 e2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, pow_succ]
  ring

/-- **Stein equation of the mode coordinate.** For `t ≥ 0`, with `u = wᵀΦ(T, t)` and the
one-period noise `G_t = ∫_t^{t+T} Φ(t + T, s) K_c Φ(t + T, s)ᵀ ds`:
`(1 − μ²) uᵀ P̄(t) u = uᵀ G_t u`. -/
@[tmio T, powerlib_foundation] theorem mode_stein (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (hw : w ᵥ* Φ T 0 = μ • w) (Kc : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (1 - μ ^ 2) * ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ (w ᵥ* Φ T t))) =
      (w ᵥ* Φ T t) ⬝ᵥ ((∫ s in t..(t + T), Φ (t + T) s * Kc * (Φ (t + T) s)ᵀ) *ᵥ
        (w ᵥ* Φ T t)) := by
  set u := w ᵥ* Φ T t with hu
  set P := pullbackCov Φ (fun _ => Kc) with hP
  have hst := pullbackCov_strobe hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
    hT.le t
  rw [← hP, show P (t + T) = P t from pullbackCov_add_period hper (fun _ => rfl) t] at hst
  have huM := vecMul_monodromy_phase hA hΦ hΦ0 hper hw ht
  rw [← hu] at huM
  have hq : u ⬝ᵥ (P t *ᵥ u) = μ ^ 2 * (u ⬝ᵥ (P t *ᵥ u)) +
      u ⬝ᵥ ((∫ s in t..(t + T), Φ (t + T) s * Kc * (Φ (t + T) s)ᵀ) *ᵥ u) := by
    conv_lhs => rw [hst]
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, huM,
      dotProduct_mulVec, huM, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  linarith

/-- **The period-averaged spectrum of the mode coordinate at the pump half frequency.** Let `Φ`
be a fundamental matrix of `ẋ = A(t) x` (`A` continuous) with `‖Φ(t, s)‖ ≤ K e^{−β(t − s)}`
(`β > 0`), `T`-periodic (`Φ(t + T, s + T) = Φ(t, s)`), `K_c = B Q_w Bᵀ` the noise intensity,
and `w` a left eigenvector of the monodromy, `wᵀΦ(T, 0) = μ wᵀ`, `0 < |μ| < 1`. The
period-averaged autocovariance `r̄` of the Floquet mode coordinate in the periodic regime
(`avgModeCov`, extended evenly) is integrable, and its spectral density at the pump half
frequency `Ω/2 = π/T` is exactly
`S̄(π/T) = (2/(π (1 + μ)²)) ∫₀ᵀ g(t) sin(πt/T) dt`, with
`g(t) = μ⁻² uₜᵀ G_t uₜ`, `uₜ = Φ(T, t)ᵀ w` and `G_t = ∫_t^{t+T} Φ(t + T, s) K_c Φ(t + T, s)ᵀ ds`
the noise injected into the mode over one period from phase `t`. -/
@[tmio T, powerlib_foundation] theorem half_frequency_avg_spectrum (hA : Continuous A)
    (hΦ : ∀ t s, HasDerivAt (fun z => Φ z s) (A t * Φ t s) t) (hΦ0 : ∀ s, Φ s s = 1)
    {K β : ℝ} (hβ : 0 < β) (hK : ∀ s t, s ≤ t → ‖Φ t s‖ ≤ K * Real.exp (-(β * (t - s))))
    (hT : 0 < T) (hper : ∀ s t, s ≤ t → Φ (t + T) (s + T) = Φ t s)
    (Kc : Matrix (Fin n) (Fin n) ℝ) (hμ0 : μ ≠ 0) (hμ1 : |μ| < 1) (hw : w ᵥ* Φ T 0 = μ • w) :
    Integrable (fun τ => avgModeCov Φ Kc T μ w |τ|) ∧
      Stochastic.Periodogram.spectralDensity (fun τ => avgModeCov Φ Kc T μ w |τ|)
        (Real.pi / T) =
      ((2 / (Real.pi * (1 + μ) ^ 2) * ∫ t in (0 : ℝ)..T, μ⁻¹ ^ 2 *
        ((w ᵥ* Φ T t) ⬝ᵥ ((∫ s in t..(t + T), Φ (t + T) s * Kc * (Φ (t + T) s)ᵀ) *ᵥ
          (w ᵥ* Φ T t))) * Real.sin (Real.pi / T * t) : ℝ) : ℂ) := by
  set v : ℝ → ℝ := fun t => μ⁻¹ ^ 2 *
    ((w ᵥ* Φ T t) ⬝ᵥ (pullbackCov Φ (fun _ => Kc) t *ᵥ (w ᵥ* Φ T t))) with hvdef
  have hPc : Continuous (pullbackCov Φ (fun _ => Kc)) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_pullbackCov hA continuous_const hΦ hΦ0 hβ hK (q := ‖Kc‖) (fun _ => le_rfl)
      t).continuousAt
  have hu : Continuous fun t => w ᵥ* Φ T t :=
    continuous_const.matrix_vecMul (fund_continuous_snd hA hΦ hΦ0 T)
  have hv : Continuous v := continuous_const.mul (hu.dotProduct (hPc.matrix_mulVec hu))
  set V : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, v t with hV
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun x =>
    (hv.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  set h : ℝ → ℝ := fun σ => T⁻¹ * ((∫ t in (0 : ℝ)..(T - σ), v t) +
    μ * ∫ t in (T - σ)..T, v t) with hhdef
  have hh : Continuous h := by
    have e : h = fun σ => T⁻¹ * (V (T - σ) + μ * (V T - V (T - σ))) := funext fun σ => by
      rw [hhdef, hV]; simp only
      rw [intervalIntegral.integral_interval_sub_left (hv.intervalIntegrable _ _)
        (hv.intervalIntegrable _ _)]
    rw [e]; fun_prop
  have hr : ∀ (k : ℕ) σ, 0 ≤ σ → σ < T → avgModeCov Φ Kc T μ w (k * T + σ) = μ ^ k * h σ :=
    fun k σ h0 h1 => avgModeCov_cell hA hΦ hΦ0 hT hper hw Kc hv (fun t => rfl) k h0 h1
  have hμ' : |-μ| < 1 := by rwa [abs_neg]
  obtain ⟨hint, -⟩ := integral_Ioi_geometric hT hμ1 hh hr
  obtain ⟨-, hcos⟩ := integral_Ioi_geometric
    (f := fun x => avgModeCov Φ Kc T μ w x * Real.cos (Real.pi / T * x))
    (φ := fun σ => h σ * Real.cos (Real.pi / T * σ)) hT hμ' (by fun_prop)
    (fun k σ h0 h1 => by
      rw [hr k σ h0 h1, show Real.pi / T * (k * T + σ) = Real.pi / T * σ + k * Real.pi by
        field_simp; ring, Real.cos_add_nat_mul_pi, neg_pow]
      ring)
  have hprof := integral_profile_cos hT hv μ
  obtain ⟨hRi, hS⟩ := spectralDensity_abs hint (Real.pi / T)
  refine ⟨hRi, ?_⟩
  set ω := Real.pi / T with hω
  have hμ2 : 1 - μ ^ 2 ≠ 0 := by
    have : μ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg μ]
    linarith
  have hst : ∫ t in (0 : ℝ)..T, v t * Real.sin (ω * t) = (1 - μ ^ 2)⁻¹ *
      ∫ t in (0 : ℝ)..T, μ⁻¹ ^ 2 * ((w ᵥ* Φ T t) ⬝ᵥ
        ((∫ s in t..(t + T), Φ (t + T) s * Kc * (Φ (t + T) s)ᵀ) *ᵥ (w ᵥ* Φ T t))) *
          Real.sin (ω * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 : 0 ≤ t := by rw [uIcc_of_le hT.le] at ht; exact ht.1
    have hs := mode_stein hA hΦ hΦ0 hβ hK hT hper hw Kc ht0
    simp only [hvdef]
    rw [← hs]
    field_simp
  have h1 : 1 + μ ≠ 0 := by intro h; rw [show μ = -1 by linarith] at hμ1; norm_num at hμ1
  have h2 : 1 - μ ≠ 0 := by intro h; rw [show μ = 1 by linarith] at hμ1; norm_num at hμ1
  have key : ∀ X : ℝ, 2 * ((1 - μ) / Real.pi * ((1 - μ ^ 2)⁻¹ * X) / (1 - -μ)) =
      2 / (Real.pi * (1 + μ) ^ 2) * X := fun X => by
    rw [show 1 - μ ^ 2 = (1 - μ) * (1 + μ) by ring, sub_neg_eq_add]
    field_simp
  rw [hS, hcos, hprof, hst, key]

end Mode

end powerlib.ParametricResonance.AveragedSpectrum
