import theorem.ParametricResonance.MarginRateUniform
import theorem.Periodic.ParameterDerivative
import theorem.LinearAlgebra.SimpleEigenvalueDerivative
import theorem.ParametricResonance.BlockThirdOrderClosedForm

/-! # The pointwise parameter derivative of the exact margin at fixed `ε`

For a periodic linear system `ẋ = A(r, t) x` that depends on a parameter `r`, the monodromy
`Φ_r(T)` is differentiable in `r` with the Duhamel derivative
`∂_rΦ = ∫₀ᵀ Φ_r(T, τ) ∂_rA(r, τ) Φ_r(τ, 0) dτ` (`Periodic.hasDerivAt_transition_param`), and a
simple multiplier `μ(r)` near `e = μ(r₀)` has `μ'(r₀) = (w ∂_rΦ v)/(w v)`
(`Semisimple.hasDerivAt_simple_eigenvalue`). The margin `1 − |μ|` of a nonzero multiplier is then
differentiable with `m'(r₀) = −Re(μ'(r₀) ē)/|e|` (`hasDerivAt_margin`; for a real multiplier
`−sgn(e) Re μ'(r₀)`): `hasDerivAt_margin_multiplier`. For the `n`-state core of
`MarginRateUniform` (`BlockAveraging.fullN`, pump `A(r)` differentiable in `r`) at a fixed `ε`,
the derivative of the exact margin of every simple multiplier exists and is `ε` times a Duhamel
compression: `m'(r₀) = −ε Re((w S'_ε v)/(w v) · ē)/|e|` with
`S'_ε = ∫₀ᵀ Φ_ε(T, τ) Re{A'(r₀) e^{jωτ}} Φ_ε(τ, 0) dτ` (`fullN_hasDerivAt_margin`).

Scope.
* Generic: real state matrices on a finite index type with the operator `L∞` norm; the
  complexified monodromy; a simple multiplier (root multiplicity `1`) with right and left
  eigenvectors `v`, `w`, `w v ≠ 0`, and `e ≠ 0`; the derivative is at the point `r₀`, for every
  selection of the multiplier near `e`.
* The core `fullN` at one fixed `ε` with a continuous bounded remainder `R_ε`; the simplicity of
  the critical multiplier `μ_c` is a hypothesis here. `BlockMargin.block_margin` places `μ_c`
  within `Kε²` of `−1 − εTλ₁`, the other cluster multiplier near `−1 − εTλ₂`,
  `λ₁ − λ₂ = 2w(r) > 0`; that `μ_c` is simple is `MarginDerivativeUniform.block_margin_simple`.
* The comparison `m'(ε, r) = −εT w'(r) + O(ε²)` uniformly in `r` (the pointwise form of
  `MarginRate.averagingN_margin_secant_rate`) is
  `MarginDerivativeUniform.fullN_margin_derivative_uniform`: the eigenvector projection of
  `μ_c` is `O(ε)`-close to the slow eigenprojection of `M_slow(r)`
  (`BlockEigenprojection.block_eigenprojection`), `S'_ε = ∂_r S₁ + O(ε)`
  (`fullN_duhamel_sub_le`), and `(∂_r S₁)₁₁ = −T ∂_r M_slow(r)`
  (`MarginDerivativeUniform.duhamel_unperturbed_toBlocks₁₁`), whose projection on the slow
  eigenvector is `−T w'(r)`; there `μ_c < 0`, its simplicity and eigenvectors `w v ≠ 0`
  (`Modal.exists_eigenvectors_dotProduct_ne_zero`) are derived.

Source: first-order eigenvalue perturbation (Kato, *Perturbation Theory for Linear Operators*,
Ch. II §2.2) and the variation-of-constants derivative (Hartman, *Ordinary Differential
Equations*, Ch. V); wave-14 brief H4, item 3; `MarginRateUniform` (Scope: "the pointwise
`r`-derivative at fixed `ε` is not proved"); `Periodic.hasDerivAt_transition_param`,
`Semisimple.hasDerivAt_simple_eigenvalue`, `BlockAveraging.continuous_fullN`,
`BlockThirdOrderClosedForm.norm_modN_le`.

Results.
* `hasDerivAt_margin` — `d/dr (1 − |μ(r)|) = −Re(μ' μ̄)/|μ|` for `μ(r) ≠ 0`.
* `hasDerivAt_margin_multiplier` — the margin of a simple multiplier of a parametrized periodic
  system is differentiable, with the Duhamel derivative of the monodromy.
* `fullN_hasDerivAt_margin` — the same for the `n`-state core at fixed `ε`: `m'(r₀)` is `ε` times
  the Duhamel compression of `Re{A'(r₀) e^{jωt}}`.
* `fullN_duhamel_sub_le` — that compression is `∂_r S₁ + O(ε)`, uniformly over bounded `A₁`, `A'`.
* `modReal_sub_sub_smul` — `Re{· e^{jωt}}` is linear (used for `∂_r fullN = ε Re{A' e^{jωt}}`).
* `norm_smul_modReal_le`, `norm_fullN_le`, `fullN_sub_sub_smul_le` — the time-uniform bound of
  the core and its pump derivative `ε Re{A' e^{jωt}}` (little-o uniformly in time).

Corrections.
* `MarginRateUniform` ("the pointwise `r`-derivative at fixed `ε` is not proved"): at fixed `ε`
  the exact margin of a simple critical multiplier is differentiable in `r`, with an explicit
  formula; its `O(ε²)`-uniform comparison with the slow-flow rate is
  `MarginDerivativeUniform.fullN_margin_derivative_uniform`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section

namespace powerlib.ParametricResonance.MarginDerivative

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator ComplexConjugate
open Margin (margin)
open TwoToOne (modReal)
open Transform (complexSymm)
open BlockAveraging (fullN)
open Periodic (monodromy transition)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The derivative of the margin.** If `μ` is differentiable at `r` with `μ(r) ≠ 0`, then
`r ↦ 1 − |μ(r)|` has derivative `−Re(μ'(r) μ̄(r))/|μ(r)|`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_margin {μ : ℝ → ℂ} {μ' : ℂ} {r : ℝ}
    (hμ : HasDerivAt μ μ' r) (h0 : μ r ≠ 0) :
    HasDerivAt (fun r => margin (μ r)) (-((μ' * conj (μ r)).re / ‖μ r‖)) r := by
  have hsq := hμ.norm_sq
  have hpos : ‖μ r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hsqrt := hsq.sqrt hpos
  have e1 : (fun x => √(‖μ x‖ ^ 2)) = fun x => ‖μ x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg _)
  rw [e1, Real.sqrt_sq (norm_nonneg _), Complex.inner] at hsqrt
  have e2 : 2 * (μ' * conj (μ r)).re / (2 * ‖μ r‖) = (μ' * conj (μ r)).re / ‖μ r‖ := by
    field_simp
  rw [e2] at hsqrt
  exact hsqrt.const_sub 1

/-- The complexification `Φ ↦ Φᶜ` as a continuous `ℝ`-linear map. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_map_algebraMap {F : ℝ → Matrix X X ℝ}
    {F' : Matrix X X ℝ} {r : ℝ} (hF : HasDerivAt F F' r) :
    HasDerivAt (fun r => (F r).map (algebraMap ℝ ℂ)) (F'.map (algebraMap ℝ ℂ)) r := by
  let L : Matrix X X ℝ →L[ℝ] Matrix X X ℂ :=
    LinearMap.toContinuousLinearMap ((AlgHom.mapMatrix (Algebra.ofId ℝ ℂ)).toLinearMap)
  have hL : ∀ N : Matrix X X ℝ, L N = N.map (algebraMap ℝ ℂ) := fun N => rfl
  have h := L.hasFDerivAt.comp_hasDerivAt r hF
  simp only [Function.comp_def, hL] at h
  exact h

/-- **The margin of a simple multiplier of a parametrized periodic system.** Let `A(ρ, ·)` satisfy
the hypotheses of `Periodic.hasDerivAt_transition_param` at `r₀` (derivative `A'`, uniform in
time), `T ≥ 0`, and let `e ≠ 0` be a simple eigenvalue of the complexified monodromy
`Φ_{r₀}(T)ᶜ` with `Φᶜ v = e v`, `w Φᶜ = e w`, `w v ≠ 0`. There is `ρ > 0` such that every
selection `μ(r)` of a multiplier in `B(e, ρ)` (for `r` near `r₀`) has
`μ'(r₀) = (w (∂_rΦ)ᶜ v)/(w v)`, `∂_rΦ = ∫₀ᵀ Φ_{r₀}(T, τ) A'(τ) Φ_{r₀}(τ, 0) dτ`, and the margin
`1 − |μ(r)|` has derivative `−Re(μ'(r₀) ē)/|e|` at `r₀`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_margin_multiplier {A : ℝ → ℝ → Matrix X X ℝ}
    {A' : ℝ → Matrix X X ℝ} {r₀ M M' T : ℝ} (hT : 0 ≤ T) (hA : ∀ ρ, Continuous (A ρ))
    (hA' : Continuous A') (hM : ∀ τ, ‖A r₀ τ‖ ≤ M) (hM' : ∀ τ, ‖A' τ‖ ≤ M')
    (hd : ∀ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ τ, ‖A (r₀ + h) τ - A r₀ τ - h • A' τ‖ ≤ η * |h|)
    {e : ℂ} {v w : X → ℂ} (hv : (monodromy (A r₀) T 0).map (algebraMap ℝ ℂ) *ᵥ v = e • v)
    (hw : w ᵥ* (monodromy (A r₀) T 0).map (algebraMap ℝ ℂ) = e • w) (hwv : w ⬝ᵥ v ≠ 0)
    (hsimple : ((monodromy (A r₀) T 0).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1)
    (he : e ≠ 0) :
    ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ r in 𝓝 r₀,
        μ r ∈ spectrum ℂ ((monodromy (A r) T 0).map (algebraMap ℝ ℂ)) ∧ μ r ∈ ball e ρ) →
      HasDerivAt μ ((w ⬝ᵥ ((∫ τ in (0 : ℝ)..T, transition (A r₀) T τ * A' τ *
          transition (A r₀) τ 0).map (algebraMap ℝ ℂ) *ᵥ v)) / (w ⬝ᵥ v)) r₀ ∧
      HasDerivAt (fun r => margin (μ r))
        (-(((w ⬝ᵥ ((∫ τ in (0 : ℝ)..T, transition (A r₀) T τ * A' τ *
          transition (A r₀) τ 0).map (algebraMap ℝ ℂ) *ᵥ v)) / (w ⬝ᵥ v) * conj e).re / ‖e‖))
        r₀ := by
  have hΦ : HasDerivAt (fun r => (monodromy (A r) T 0).map (algebraMap ℝ ℂ))
      ((∫ τ in (0 : ℝ)..T, transition (A r₀) T τ * A' τ *
        transition (A r₀) τ 0).map (algebraMap ℝ ℂ)) r₀ := by
    have h := Periodic.hasDerivAt_transition_param hA hA' hM hM' hd hT
    simp only [monodromy, zero_add]
    exact hasDerivAt_map_algebraMap h
  obtain ⟨ρ, hρ, -, hsel⟩ :=
    LinearAlgebra.Semisimple.hasDerivAt_simple_eigenvalue hΦ hv hw hwv hsimple
  refine ⟨ρ, hρ, fun μ hμ => ?_⟩
  obtain ⟨hμ0, hder⟩ := hsel μ hμ
  refine ⟨hder, ?_⟩
  have h := hasDerivAt_margin hder (by rw [hμ0]; exact he)
  rw [hμ0] at h
  exact h

omit [Fintype X] [DecidableEq X] in
/-- `Re{(X − Y − hZ) e^{jωt}} = Re{X e^{jωt}} − Re{Y e^{jωt}} − h Re{Z e^{jωt}}`. -/
@[tmio T, powerlib_foundation] theorem modReal_sub_sub_smul (X₁ Y₁ Z : Matrix X X ℂ)
    (h ω t : ℝ) :
    modReal (X₁ - Y₁ - h • Z) ω t = modReal X₁ ω t - modReal Y₁ ω t - h • modReal Z ω t := by
  ext i j
  simp only [modReal, NormalForm.pumpRe, Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul]
  ring

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `‖ε Re{X e^{jωt}}‖ ≤ |ε| ‖X‖`. -/
@[tmio T, powerlib_foundation] theorem norm_smul_modReal_le (ε : ℝ)
    (X₁ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (ω t : ℝ) :
    ‖ε • modReal X₁ ω t‖ ≤ |ε| * ‖X₁‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (BlockThirdOrderClosedForm.norm_modN_le _ ω t) (abs_nonneg ε)

/-- The core is bounded uniformly in time:
`‖fullN(τ)‖ ≤ ‖diag(S(−εs, ω/2 − εd), A_s)‖ + |ε|(‖A₁‖ + ‖B‖) + ε² C_R` for `‖R_ε‖ ≤ C_R`. -/
@[tmio T, powerlib_foundation] theorem norm_fullN_le (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A₁ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε CR : ℝ} (hRb : ∀ t, ‖Rm ε t‖ ≤ CR)
    (τ : ℝ) :
    ‖fullN s d ω As A₁ B Rm ε τ‖ ≤ ‖fromBlocks (complexSymm (-(ε * s)) (ω / 2 - ε * d)) 0 0 As‖ +
      |ε| * (‖A₁‖ + ‖B‖) + ε ^ 2 * CR := by
  simp only [fullN]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (BlockThirdOrderClosedForm.norm_modN_le _ ω τ) le_rfl)) (abs_nonneg ε)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hRb τ) (sq_nonneg ε)

/-- **The pump derivative of the core**, uniformly in time: for `A` differentiable at `ρ`,
`‖fullN(A(ρ + h))(τ) − fullN(A(ρ))(τ) − h ε Re{A' e^{jωτ}}‖ ≤ η|h|` for all small `h` and all
`τ`. -/
@[tmio T, powerlib_foundation] theorem fullN_sub_sub_smul_le (s d ω : ℝ) (As : Matrix Y Y ℝ)
    {A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} {A' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} {ρ : ℝ}
    (hAd : HasDerivAt A A' ρ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    ∀ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ τ, ‖fullN s d ω As (A (ρ + h)) B Rm ε τ -
      fullN s d ω As (A ρ) B Rm ε τ - h • (ε • modReal A' ω τ)‖ ≤ η * |h| := by
  intro η hη
  have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp hAd
  filter_upwards [Asymptotics.isLittleO_iff.mp hlo (show 0 < η / (|ε| + 1) by positivity)]
    with h hh τ
  have e1 : fullN s d ω As (A (ρ + h)) B Rm ε τ - fullN s d ω As (A ρ) B Rm ε τ -
      h • (ε • modReal A' ω τ) = ε • modReal (A (ρ + h) - A ρ - h • A') ω τ := by
    rw [modReal_sub_sub_smul]
    simp only [fullN, smul_add, smul_sub, smul_smul, mul_comm h ε]
    abel
  rw [e1]
  rw [Real.norm_eq_abs] at hh
  calc ‖ε • modReal (A (ρ + h) - A ρ - h • A') ω τ‖ ≤ |ε| * (η / (|ε| + 1) * |h|) :=
        (norm_smul_modReal_le ε _ ω τ).trans (mul_le_mul_of_nonneg_left hh (abs_nonneg ε))
    _ ≤ η * |h| := by
        rw [← mul_assoc, mul_div_assoc']
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg ε]

/-- **The exact margin of the `n`-state core at fixed `ε` is differentiable in the pump.** For
the core `BlockAveraging.fullN` with first-order matrix `A(r)` (pump `Re{A(r) e^{jωt}}`)
differentiable at `r₀` with derivative `A'`, a fixed `ε`, a continuous remainder `‖R_ε‖ ≤ C_R`,
`T = 2π/ω`, and a simple nonzero multiplier `e` of the complexified monodromy at `r₀` with
eigenvectors `v`, `w`, `w v ≠ 0`: there is `ρ > 0` such that for every selection `μ(r)` of a
multiplier in `B(e, ρ)` the margin `1 − |μ(r)|` is differentiable at `r₀` with
`m'(r₀) = −ε Re(((w S'ᶜ v)/(w v)) ē)/|e|`,
`S' = ∫₀ᵀ Φ(T, τ) Re{A' e^{jωτ}} Φ(τ, 0) dτ` (`hasDerivAt_margin_multiplier` with
`∂_r fullN = ε Re{A' e^{jωt}}`). -/
@[tmio T, powerlib_foundation] theorem fullN_hasDerivAt_margin {s d ω : ℝ} (As : Matrix Y Y ℝ)
    {A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} {A' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} {r₀ : ℝ}
    (hAd : HasDerivAt A A' r₀) (hω : 0 < ω) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε CR : ℝ} (hRc : Continuous (Rm ε))
    (hRb : ∀ t, ‖Rm ε t‖ ≤ CR) {e : ℂ} {v w : Fin 2 ⊕ Y → ℂ}
    (hv : (monodromy (fullN s d ω As (A r₀) B Rm ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)
      *ᵥ v = e • v)
    (hw : w ᵥ* (monodromy (fullN s d ω As (A r₀) B Rm ε) (2 * Real.pi / ω) 0).map
      (algebraMap ℝ ℂ) = e • w) (hwv : w ⬝ᵥ v ≠ 0)
    (hsimple : ((monodromy (fullN s d ω As (A r₀) B Rm ε) (2 * Real.pi / ω) 0).map
      (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) (he : e ≠ 0) :
    ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ r in 𝓝 r₀, μ r ∈ spectrum ℂ
        ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
        μ r ∈ ball e ρ) →
      HasDerivAt (fun r => margin (μ r))
        (-(((ε : ℂ) * ((w ⬝ᵥ ((∫ τ in (0 : ℝ)..2 * Real.pi / ω,
          transition (fullN s d ω As (A r₀) B Rm ε) (2 * Real.pi / ω) τ * modReal A' ω τ *
            transition (fullN s d ω As (A r₀) B Rm ε) τ 0).map (algebraMap ℝ ℂ) *ᵥ v)) /
              (w ⬝ᵥ v)) * conj e).re / ‖e‖)) r₀ := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 ≤ T := by positivity
  set F : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun r => fullN s d ω As (A r) B Rm ε
    with hF
  set F' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun t => ε • modReal A' ω t with hF'
  have hFc : ∀ ρ, Continuous (F ρ) := fun ρ => BlockAveraging.continuous_fullN s d ω As (A ρ) B
    Rm ε hRc
  have hF'c : Continuous F' := (TwoToOne.continuous_modReal A' ω).const_smul ε
  have hFb := norm_fullN_le s d ω As (A r₀) B Rm hRb
  have hF'b : ∀ τ, ‖F' τ‖ ≤ |ε| * ‖A'‖ := norm_smul_modReal_le ε A' ω
  have hd := fullN_sub_sub_smul_le s d ω As hAd B Rm ε
  obtain ⟨ρ, hρ, hmain⟩ := hasDerivAt_margin_multiplier (A := F) (A' := F') hT hFc hF'c hFb
    hF'b hd hv hw hwv hsimple he
  refine ⟨ρ, hρ, fun μ hμ => ?_⟩
  refine (hmain μ hμ).2.congr_deriv ?_
  have e2 : (∫ τ in (0 : ℝ)..T, transition (F r₀) T τ * F' τ * transition (F r₀) τ 0) =
      ε • ∫ τ in (0 : ℝ)..T, transition (F r₀) T τ * modReal A' ω τ * transition (F r₀) τ 0 := by
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext τ
    simp only [hF', Matrix.mul_smul, Matrix.smul_mul]
  rw [e2]
  congr 3
  have e3 : ∀ N : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      (ε • N).map (algebraMap ℝ ℂ) = (ε : ℂ) • N.map (algebraMap ℝ ℂ) :=
    Linear.complexify_smul ε
  rw [e3, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]

/-- **The Duhamel compression of the core is `O(ε)`-close to its unperturbed value, uniformly.**
For the core `BlockAveraging.fullN` with remainders `R_ε` continuous and `‖R_ε‖ ≤ C_R`
(`0 < ε ≤ ε₁`), `T = 2π/ω`, and bounds `a`, `a'`: there is `K` such that for all first-order
matrices `‖A₁‖ ≤ a`, all `‖A'‖ ≤ a'` and all `0 < ε ≤ min(1, ε₁)`,
`‖S'_ε − S'_0‖ ≤ Kε`, where `S'_ε = ∫₀ᵀ Φ_ε(T, τ) Re{A' e^{jωτ}} Φ_ε(τ, 0) dτ` along the core and
`S'_0` is the same compression along the unperturbed flow `A₀ = diag(complexSymm(0, ω/2), A_s)`.
`S'_0 = ∂_r S₁` is the parameter derivative of the first-order term
`S₁ = ∫₀ᵀ Φ₀(T, τ)(Re{A₁(r) e^{jωτ}} + B)Φ₀(τ, 0) dτ` of `Φ_ε(T) = Φ₀(T) + εS₁ + O(ε²)` when
`A₁ = A₁(r)`, `A' = ∂_rA₁` (`Periodic.norm_duhamel_sub_le`). -/
@[tmio T, powerlib_foundation] theorem fullN_duhamel_sub_le (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR a a' : ℝ}
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    ∃ K, 0 ≤ K ∧ ∀ A A' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ, ‖A‖ ≤ a → ‖A'‖ ≤ a' →
      ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 →
      ‖(∫ τ in (0 : ℝ)..2 * Real.pi / ω,
          transition (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) τ * modReal A' ω τ *
            transition (fullN s d ω As A B Rm ε) τ 0) -
        ∫ τ in (0 : ℝ)..2 * Real.pi / ω,
          transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (2 * Real.pi / ω) τ *
            modReal A' ω τ *
            transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) τ 0‖ ≤ K * ε := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 ≤ T := by positivity
  set A₀ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fromBlocks (complexSymm 0 (ω / 2)) 0 0 As
    with hA₀
  set c₀ := ‖fromBlocks (complexSymm (-s) (-d)) 0 0 (0 : Matrix Y Y ℝ)‖ with hc₀
  set k := c₀ + max a 0 + ‖B‖ + max CR 0 with hk
  have hk0 : 0 ≤ k := by positivity
  set a'' := max a' 0 with ha''
  set K := 2 * k * a'' * T ^ 2 * ‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ ^ 2 *
    Real.exp (2 * (‖A₀‖ + k + ‖A₀‖) * T) with hK
  refine ⟨K, by positivity, fun A A' hA hA' ε hε hε1 hεε1 => ?_⟩
  have hsplit : ∀ t, fullN s d ω As A B Rm ε t - A₀ =
      ε • (fromBlocks (complexSymm (-s) (-d)) 0 0 (0 : Matrix Y Y ℝ) + (modReal A ω t + B)) +
        ε ^ 2 • Rm ε t := by
    intro t
    have e : fromBlocks (complexSymm (-(ε * s)) (ω / 2 - ε * d)) 0 0 As - A₀ =
        ε • fromBlocks (complexSymm (-s) (-d)) 0 0 (0 : Matrix Y Y ℝ) := by
      rw [hA₀]
      ext (i | i) (j | j)
      · fin_cases i <;> fin_cases j <;> simp [complexSymm]
      all_goals simp
    simp only [fullN]
    rw [smul_add ε (fromBlocks (complexSymm (-s) (-d)) 0 0 (0 : Matrix Y Y ℝ)), ← e]
    abel
  have hη : ∀ t, ‖fullN s d ω As A B Rm ε t - A₀‖ ≤ ε * k := by
    intro t
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (sq_nonneg ε)]
    have h1 : ‖fromBlocks (complexSymm (-s) (-d)) 0 0 (0 : Matrix Y Y ℝ) + (modReal A ω t + B)‖ ≤
        c₀ + max a 0 + ‖B‖ := by
      refine (norm_add_le _ _).trans ?_
      have := (norm_add_le (modReal A ω t) B).trans (add_le_add
        ((BlockThirdOrderClosedForm.norm_modN_le A ω t).trans (hA.trans (le_max_left a 0)))
        (le_refl ‖B‖))
      linarith
    have h2 : ε ^ 2 * ‖Rm ε t‖ ≤ ε * max CR 0 := by
      have h3 : ‖Rm ε t‖ ≤ max CR 0 := (hRb ε hε hεε1 t).trans (le_max_left _ _)
      have h4 : ε ^ 2 ≤ ε := by nlinarith
      calc ε ^ 2 * ‖Rm ε t‖ ≤ ε ^ 2 * max CR 0 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
        _ ≤ ε * max CR 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    have h5 := mul_le_mul_of_nonneg_left h1 hε.le
    rw [hk]
    nlinarith
  have hMA : ∀ t, ‖fullN s d ω As A B Rm ε t‖ ≤ ‖A₀‖ + k := by
    intro t
    calc ‖fullN s d ω As A B Rm ε t‖ = ‖A₀ + (fullN s d ω As A B Rm ε t - A₀)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖A₀‖ + ‖fullN s d ω As A B Rm ε t - A₀‖ := norm_add_le _ _
      _ ≤ ‖A₀‖ + k := by have := hη t; nlinarith
  have hMF : ∀ t, ‖modReal A' ω t‖ ≤ a'' :=
    fun t => (BlockThirdOrderClosedForm.norm_modN_le A' ω t).trans (hA'.trans (le_max_left _ _))
  have h := Periodic.norm_duhamel_sub_le (BlockAveraging.continuous_fullN s d ω As A B Rm ε
    (hRc ε hε hεε1)) (continuous_const (y := A₀)) (TwoToOne.continuous_modReal A' ω) hMA
    (fun _ => le_rfl) hMF hη hT
  refine h.trans (le_of_eq ?_)
  rw [hK, sub_zero]
  ring

end powerlib.ParametricResonance.MarginDerivative
