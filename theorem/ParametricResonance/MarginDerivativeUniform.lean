import theorem.ParametricResonance.MarginDerivative
import theorem.ParametricResonance.BlockEigenprojection
import theorem.ParametricResonance.ForcedOrbitFloquet

/-! # The margin rate of the full core at fixed `ε` as a derivative, uniformly in the weakening

`MarginRateUniform.averagingN_margin_secant_rate` gives the slow-flow rate of the exact margin of
the `n`-state core (`BlockAveraging.fullN`) only as a secant rate for `ε ≪ |r| ≪ 1`;
`MarginDerivative.fullN_hasDerivAt_margin` gives the pointwise `r`-derivative at fixed `ε`,
`m'(ε, r) = −ε Re((w S'_ε v)/(w v) μ̄_c)/|μ_c|`. This file compares the two: for the weakened
core with pump coefficient `c − r c_e` (`A(r)` differentiable, `A'` continuous) there are
`r₀, ε₀, K` such that for all `|r| ≤ r₀`, `0 < ε ≤ ε₀`, every real critical multiplier `μ_c < 0`
that is simple, with eigenvectors `w v ≠ 0`, and every selection `μ(r')` of a multiplier near
`μ_c`, the margin `1 − |μ(r')|` is differentiable at `r` with
`|m'(ε, r) − εT Re(c_e conj(c − r c_e))/w(r)| ≤ Kε²`, `w(r) = √(|c − r c_e|² − Δ²)`, and
`T Re(c_e conj(c − r c_e))/w(r) = d/dr[T(α₀ − w(r))] = −T w'(r)`
(`fullN_margin_derivative_uniform`): `m'(ε, r) = −εT w'(r) + O(ε²)` uniformly in `r`.

The proof assembles four pieces.
* The eigenprojection of `μ_c`: the blocks of the monodromy from
  `BlockAveraging.monodromy_blocks_uniform`, `μ_c` identified with the root of
  `BlockMargin.block_margin` (both real, negative and of maximal modulus), and
  `BlockEigenprojection.block_eigenprojection` with `G = S'_ε`, bounded through
  `MarginDerivative.fullN_duhamel_sub_le`: `(w S'_ε v)/(w v) = tr((S'_0)₁₁ Π) + O(ε)`, `Π` the
  slow eigenprojection of `M_slow(r)` (the change `S'_ε − S'_0 = O(ε)` costs `O(ε)` by
  `BlockEigenprojection.abs_trace_proj_le`).
* The averaging identity (`duhamel_unperturbed_toBlocks₁₁`): along the unperturbed flow
  `Φ₀(t) = Ψ(t) = diag(R(ωt/2), e^{tA_s})` (`ForcedOrbit.expS_block`) the critical block of the
  Duhamel compression of `Re{A' e^{jωt}}` is `−T M_slow(0, 0, g'/2)`, `g' = u A'₁₁ r̄`
  (`TwoToOne.integral_stdForm`); with `g'/2 = −c_e` this is `−T ∂_r M_slow(r)`.
* The slow-eigenvalue derivative (`slowFlow_hasDerivAt_eigenvalue`): for
  `M(r) = M_slow(α₀, Δ, g(r))` with larger eigenvalue `λ₁ = −α₀ + √(|g|² − Δ²)`,
  `λ₁' = tr(M'(M − λ₂ I))/(λ₁ − λ₂) = Re(g' ḡ)/√(|g|² − Δ²)`.
* For `μ_c < 0` the margin `1 − |μ|` has derivative `Re μ'`.

Scope.
* Generic: the core `fullN` of `MarginRateUniform` (continuous bounded `O(ε²)` remainder
  independent of `r`, `ρ(e^{TA_s}) < 1`, `Δ² < |c|²`), with `A` differentiable everywhere,
  `A'` continuous and pump coefficient `c − r c_e`; `|r| ≤ r₀` with `r₀` the neighbourhood of
  `averagingN_margin_expansion_uniform`; one constant `K` for all such `r` and all
  `0 < ε ≤ ε₀`.
* Hypotheses at the critical multiplier: `μ_c < 0` (the root near `−1`; that no multiplier of
  maximal modulus sits near `+1` is not derived), root multiplicity `1` in the characteristic
  polynomial (needed by `Semisimple.hasDerivAt_simple_eigenvalue`), and right and left
  eigenvectors with `w v ≠ 0`. Their derivation from the Riccati decoupling
  (`BlockDecoupling.spectrum_decoupled`, as in `ClusterMultiplicity`) is not done here.
* Not proved: continuity of `r ↦ m'(ε, r)` (`C¹` of a simple eigenvalue); the estimate holds at
  every `r` where the hypotheses on `μ_c` hold.

Source: wave-14 brief H4c; `MarginRateUniform.averagingN_margin_secant_rate` (the secant rate),
`MarginDerivative.fullN_hasDerivAt_margin`, `MarginDerivative.fullN_duhamel_sub_le`,
`BlockEigenprojection.block_eigenprojection`, `BlockMargin.block_margin`; Kato, *Perturbation
Theory for Linear Operators*, Ch. II §2 (derivative of a simple eigenvalue); J. A. Sanders,
F. Verhulst, J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems* (2007), ch. 2.

Results.
* `duhamel_unperturbed_toBlocks₁₁` — `(∫₀ᵀ Φ₀(T, τ) Re{A' e^{jωτ}} Φ₀(τ, 0) dτ)₁₁ =
  −T M_slow(0, 0, g'/2)`.
* `slowFlow_hasDerivAt_eigenvalue` — the derivative of the larger slow exponent and its
  eigenprojection formula.
* `fullN_margin_derivative_uniform` — `m'(ε, r) = −εT w'(r) + O(ε²)`, uniformly for `|r| ≤ r₀`.

Corrections.
* `MarginRateUniform`, `MarginDerivative` (Scope: "its comparison with the slow-flow rate up to
  `O(ε²)` uniformly in `r` is not assembled"): assembled here, under the hypotheses on `μ_c`
  listed in Scope.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section

namespace powerlib.ParametricResonance.MarginDerivativeUniform

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator ComplexConjugate
open Margin (margin)
open TwoToOne (modReal left right stdForm)
open Transform (complexSymm rot)
open BlockAveraging (fullN Psi expS shiftRe shiftIm)
open Periodic (monodromy transition)
open MarginDerivative (fullN_duhamel_sub_le fullN_hasDerivAt_margin)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Along the unperturbed flow `A₀ = diag(complexSymm(0, ω/2), A_s)` the Duhamel compression is
`∫₀ᵀ Ψ(T − τ) F(τ) Ψ(τ) dτ` (`Periodic.transition_const`, `ForcedOrbit.expS_block`). -/
@[tmio T, powerlib_foundation] private theorem duhamel_unperturbed_eq {ω T : ℝ} (As : Matrix Y Y ℝ)
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (hT : 0 ≤ T) :
    (∫ τ in (0 : ℝ)..T, transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) T τ *
        F τ * transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) τ 0) =
      ∫ τ in (0 : ℝ)..T, Psi ω As (T - τ) * F τ * Psi ω As τ := by
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hT] at hτ
  rw [Periodic.transition_const _ hτ.2, Periodic.transition_const _ hτ.1, sub_zero]
  rw [← BlockAveraging.expS, ← BlockAveraging.expS, ForcedOrbit.expS_block,
    ForcedOrbit.expS_block]

/-- **The averaging identity for the parameter derivative.** Along the unperturbed flow
`A₀ = diag(complexSymm(0, ω/2), A_s)`, `T = 2π/ω`, the critical block of the Duhamel compression
of `Re{A' e^{jωτ}}` is `(∫₀ᵀ Φ₀(T, τ) Re{A' e^{jωτ}} Φ₀(τ, 0) dτ)₁₁ = −T M_slow(0, 0, g'/2)`,
`g' = u A'₁₁ r̄`. For `A' = ∂_rA₁` this is `(∂_r S₁)₁₁ = −T ∂_r M_slow`. -/
@[tmio T, powerlib_foundation] theorem duhamel_unperturbed_toBlocks₁₁ {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    (∫ τ in (0 : ℝ)..2 * Real.pi / ω,
        transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (2 * Real.pi / ω) τ *
          modReal A' ω τ *
          transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) τ 0).toBlocks₁₁ =
      -((2 * Real.pi / ω) • slowFlowMatrix 0 0 (Element.pump A'.toBlocks₁₁ left right / 2)) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  rw [duhamel_unperturbed_eq As _ hT.le]
  have hc : Continuous fun τ => Psi ω As (T - τ) * modReal A' ω τ * Psi ω As τ :=
    (((BlockAveraging.continuous_psi ω As).comp (continuous_const.sub continuous_id)).mul
      (TwoToOne.continuous_modReal A' ω)).mul (BlockAveraging.continuous_psi ω As)
  have h := (BlockAveraging.blk11 (Y := Y)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  refine h.symm.trans ?_
  have hpt : ∀ τ, (BlockAveraging.blk11 (Y := Y)) (Psi ω As (T - τ) * modReal A' ω τ * Psi ω As τ) =
      -stdForm 0 0 ω A'.toBlocks₁₁ τ := by
    intro τ
    show (Psi ω As (T - τ) * modReal A' ω τ * Psi ω As τ).toBlocks₁₁ = _
    have h11 : (modReal A' ω τ).toBlocks₁₁ = modReal A'.toBlocks₁₁ ω τ := rfl
    have hrot : rot (ω * (T - τ) / 2) = -rot (-(ω * τ / 2)) := by
      rw [← TwoToOne.rot_add_pi]
      congr 1
      rw [hTdef]; field_simp; ring
    rw [Psi, Psi, ← fromBlocks_toBlocks (modReal A' ω τ), fromBlocks_multiply,
      fromBlocks_multiply, toBlocks_fromBlocks₁₁, h11, hrot, TwoToOne.stdForm]
    have h0 : slowFlowMatrix 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
    simp [h0]
  refine (intervalIntegral.integral_congr (fun τ _ => hpt τ)).trans ?_
  rw [intervalIntegral.integral_neg, TwoToOne.integral_stdForm 0 0 hω]

/-- The unperturbed Duhamel compression is bounded uniformly over `‖A'‖ ≤ a'`. -/
@[tmio T, powerlib_foundation] private theorem exists_bound_duhamel_unperturbed (ω : ℝ)
    (As : Matrix Y Y ℝ) {T : ℝ} (hT : 0 ≤ T) (a' : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ A' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ, ‖A'‖ ≤ a' →
      ‖∫ τ in (0 : ℝ)..T, transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) T τ *
        modReal A' ω τ * transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) τ 0‖
        ≤ K := by
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  refine ⟨CP * max a' 0 * CP * T, by positivity, fun A' hA' => ?_⟩
  rw [duhamel_unperturbed_eq As _ hT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun τ => Psi ω As (T - τ) * modReal A' ω τ * Psi ω As τ) (C := CP * max a' 0 * CP)
    (fun τ hτ => by
      rw [uIoc_of_le hT] at hτ
      have h1 := (hCP (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).1
      have h2 := (hCP τ ⟨hτ.1.le, hτ.2⟩).1
      have h3 : ‖modReal A' ω τ‖ ≤ max a' 0 :=
        (BlockThirdOrderClosedForm.norm_modN_le A' ω τ).trans (hA'.trans (le_max_left _ _))
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) hCP0)) h2
        (norm_nonneg _) (by positivity))
  rw [sub_zero, abs_of_nonneg hT] at h
  exact h

omit [DecidableEq Y] in
/-- If the pump coefficient of `A(r)` is `c − r c_e` and `A' = ∂_rA`, then `u A'₁₁ r̄/2 = −c_e`. -/
@[tmio T, powerlib_foundation] private theorem pump_deriv
    {A A' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} (hAd : ∀ r, HasDerivAt A (A' r) r) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ) (r : ℝ) :
    Element.pump (A' r).toBlocks₁₁ left right / 2 = -cₑ := by
  let L : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => Element.pump M.toBlocks₁₁ left right / 2
      map_add' := fun M N => by
        simp only [TwoToOne.pump_left_right]
        simp [Matrix.toBlocks₁₁]; ring
      map_smul' := fun x M => by
        simp only [TwoToOne.pump_left_right]
        simp [Matrix.toBlocks₁₁]; ring }
  have hL : ∀ M, L M = Element.pump M.toBlocks₁₁ left right / 2 := fun M => rfl
  have h1 := L.hasFDerivAt.comp_hasDerivAt r (hAd r)
  have hfun : (L ∘ A) = fun x : ℝ => c - (x : ℂ) * cₑ := funext fun x => by
    simp only [Function.comp_apply, hL, hpump]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun x : ℝ => c - (x : ℂ) * cₑ) (-cₑ) r := by
    have := ((hasDerivAt_id r).ofReal_comp.mul_const cₑ).const_sub c
    simpa using this
  rw [← hL]
  exact h1.unique h2

/-- **The derivative of the larger slow exponent.** For `g` differentiable at `r` with
`Δ² < |g(r)|²`, the larger eigenvalue `λ₁(x) = −α + √(|g(x)|² − Δ²)` of
`M(x) = M_slow(α, Δ, g(x))` has derivative `Re(g' ḡ)/√(|g|² − Δ²)` at `r`, and this is the
eigenprojection formula `tr(M'(M − λ₂ I))/(λ₁ − λ₂)` with `M' = M_slow(0, 0, g')`,
`λ₂ = tr M − λ₁`. -/
@[tmio T, powerlib_foundation] theorem slowFlow_hasDerivAt_eigenvalue (α Δ : ℝ) {g : ℝ → ℂ}
    {g' : ℂ} {r : ℝ} (hg : HasDerivAt g g' r) (hΔ : Δ ^ 2 < ‖g r‖ ^ 2) :
    HasDerivAt (fun x => -α + Real.sqrt (‖g x‖ ^ 2 - Δ ^ 2))
        ((g' * conj (g r)).re / Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2)) r ∧
      (slowFlowMatrix 0 0 g' * (slowFlowMatrix α Δ (g r) -
          ((slowFlowMatrix α Δ (g r)).trace - (-α + Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2))) • 1)).trace /
        (2 * (-α + Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2)) - (slowFlowMatrix α Δ (g r)).trace) =
      (g' * conj (g r)).re / Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2) := by
  set w := Real.sqrt (‖g r‖ ^ 2 - Δ ^ 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  constructor
  · have h1 := (hg.norm_sq.sub_const (Δ ^ 2)).sqrt (by linarith)
    have h2 := h1.const_add (-α)
    refine h2.congr_deriv ?_
    rw [Complex.inner, ← hw]
    field_simp
  · rw [trace_slowFlowMatrix]
    have e : 2 * (-α + w) - -2 * α = 2 * w := by ring
    rw [e]
    rw [div_eq_div_iff (by positivity) hw0.ne']
    simp [slowFlowMatrix, Matrix.trace_fin_two, Fin.sum_univ_two,
      Complex.mul_re, vecMul, dotProduct]
    ring

set_option maxHeartbeats 1600000 in
/-- **The margin rate of the full core at fixed `ε` is the slow-flow rate, uniformly.** In the
setting of `MarginRateUniform.averagingN_margin_expansion_uniform` with `A` differentiable
(`A'` continuous) and pump coefficient `c − r c_e`, `Δ² < |c|²`, `T = 2π/ω`,
`w(r) = √(|c − r c_e|² − Δ²)`: there are `r₀, ε₀ > 0` and `K` such that for every `|r| ≤ r₀`
the first-order coefficient `T(α₀ − w(r))` has derivative `T Re(c_e conj(c − r c_e))/w(r)`
(`= −T w'(r)`), and for every `0 < ε ≤ ε₀`, every real critical multiplier `μ_c < 0` (every
multiplier of modulus `≤ |μ_c|`) that is a simple root of the characteristic polynomial with
right and left eigenvectors `w v ≠ 0`, there is `ρ > 0` such that for every selection `μ(x)` of a
multiplier in `B(μ_c, ρ)` near `r` the margin `1 − |μ(x)|` has a derivative `m'` at `r` with
`|m' − εT Re(c_e conj(c − r c_e))/w(r)| ≤ Kε²`. -/
@[tmio T, powerlib_foundation] theorem fullN_margin_derivative_uniform {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) {A A' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    (hAd : ∀ r, HasDerivAt A (A' r) r)
    (hA' : Continuous A') (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ)
    (hsplit : (d - shiftIm B) ^ 2 < ‖c‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ r₀ > 0, ∃ ε₀ > 0, ∃ K, 0 ≤ K ∧ ∀ r : ℝ, |r| ≤ r₀ →
      HasDerivAt (fun x : ℝ => 2 * Real.pi / ω * (s - shiftRe B -
          Real.sqrt (‖c - (x : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)))
        (2 * Real.pi / ω * ((cₑ * conj (c - (r : ℂ) * cₑ)).re /
          Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2))) r ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ μc : ℝ, μc < 0 →
      (μc : ℂ) ∈ spectrum ℂ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) →
      ∀ v w : Fin 2 ⊕ Y → ℂ,
      (monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v =
        (μc : ℂ) • v →
      w ᵥ* (monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) =
        (μc : ℂ) • w → w ⬝ᵥ v ≠ 0 →
      ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (μc : ℂ) = 1 →
      ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ x in 𝓝 r, μ x ∈ spectrum ℂ
          ((monodromy (fullN s d ω As (A x) B Rm ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ)) ∧ μ x ∈ ball (μc : ℂ) ρ) →
        ∃ m' : ℝ, HasDerivAt (fun x => margin (μ x)) m' r ∧
          |m' - ε * (2 * Real.pi / ω * ((cₑ * conj (c - (r : ℂ) * cₑ)).re /
            Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)))| ≤ K * ε ^ 2 := by
  set α₀ := s - shiftRe B with hα₀
  set Δ := d - shiftIm B with hΔ
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  -- a neighbourhood of `r = 0` on which the slow exponents stay separated by `γ`
  set γ := ‖c‖ - |Δ| with hγ
  have hγ0 : 0 < γ := by
    have h1 : |Δ| < ‖c‖ := by
      rw [← abs_norm]; exact sq_lt_sq.1 hsplit
    linarith
  set r₀ := γ / (2 * (‖cₑ‖ + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hwr : ∀ r : ℝ, |r| ≤ r₀ → γ ^ 2 / 4 ≤ ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 := by
    intro r hr
    have h1 : |r| * ‖cₑ‖ ≤ γ / 2 := by
      calc |r| * ‖cₑ‖ ≤ r₀ * (‖cₑ‖ + 1) :=
            mul_le_mul hr (by linarith) (norm_nonneg _) hr₀0.le
        _ = γ / 2 := by rw [hr₀]; field_simp
    have h2 : ‖c‖ - |r| * ‖cₑ‖ ≤ ‖c - (r : ℂ) * cₑ‖ := by
      have := norm_sub_norm_le c ((r : ℂ) * cₑ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have h3 : |Δ| + γ / 2 ≤ ‖c - (r : ℂ) * cₑ‖ := by linarith
    have h4 : (|Δ| + γ / 2) ^ 2 ≤ ‖c - (r : ℂ) * cₑ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : Δ ^ 2 = |Δ| ^ 2 := (sq_abs Δ).symm
    nlinarith [abs_nonneg Δ]
  -- the slow matrices and exponents are bounded on `[−r₀, r₀]`
  have hMc : Continuous fun r : ℝ => slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix] <;> fun_prop
  have hfc : Continuous fun r : ℝ => ‖slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)‖ +
      |-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)| := by
    refine hMc.norm.add ?_
    fun_prop
  obtain ⟨Bd, hBd⟩ := (isCompact_Icc (a := -r₀) (b := r₀)).exists_bound_of_continuousOn
    hfc.continuousOn
  set Bm := max Bd 0 with hBm
  have hBm0 : 0 ≤ Bm := le_max_right _ _
  have hbnd : ∀ r : ℝ, |r| ≤ r₀ → ‖slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)‖ ≤ Bm ∧
      |-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)| ≤ Bm := by
    intro r hr
    have h := (hBd r (abs_le.1 hr)).trans (le_max_left Bd 0)
    rw [Real.norm_of_nonneg (by positivity)] at h
    exact ⟨by linarith [abs_nonneg (-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2))],
      by linarith [norm_nonneg (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ))]⟩
  -- bounds on the pump and its derivative
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun r => (hAd r).continuousAt
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := -r₀) (b := r₀)).exists_bound_of_continuousOn
    hAc.continuousOn
  obtain ⟨a', ha'⟩ := (isCompact_Icc (a := -r₀) (b := r₀)).exists_bound_of_continuousOn
    hA'.continuousOn
  have hpd := pump_deriv hAd hpump
  -- uniform constants
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks_uniform s d hω As
    ((isCompact_Icc (a := -r₀) (b := r₀)).image hAc) B Rm hRc hRb
  obtain ⟨KD, hKD, hD⟩ := fullN_duhamel_sub_le s d hω As B Rm (a := a) (a' := a') hRc hRb
  obtain ⟨KG, hKG, hG0⟩ := exists_bound_duhamel_unperturbed ω As hT.le a'
  set Bt := max Bm (KG + KD) with hBt
  have hBt0 : 0 ≤ Bt := hBm0.trans (le_max_left _ _)
  obtain ⟨Km, hKm, hm⟩ := BlockMargin.block_margin (Y := Y) hT hρ (B := Bt) (g := γ) hBt0 hγ0
    hC
  obtain ⟨Ke, hKe, he⟩ := BlockEigenprojection.block_eigenprojection (Y := Y) hT hρ (B := Bt)
    (g := γ) (C := C) (K₀ := Km) hBt0 hγ0 hC hKm
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (T * Bt + Km) < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (T * Bt + Km + 1) by positivity)] with ε
      ⟨h0, h1⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((((hm.and he).and hneg).and (Ioo_mem_nhdsGT one_pos)).and (Ioo_mem_nhdsGT hε1))
  have hu0' : (0 : ℝ) < u := hu0
  set B2 := max Bm KD with hB2
  have hB20 : 0 ≤ B2 := hBm0.trans (le_max_left _ _)
  refine ⟨r₀, hr₀0, u / 2, by positivity, Ke + (2 * B2 + 8 * B2 ^ 2 / γ), by positivity,
    fun r hr => ?_⟩
  have hgr : Δ ^ 2 < ‖c - (r : ℂ) * cₑ‖ ^ 2 := by nlinarith [hwr r hr]
  have hgd : HasDerivAt (fun x : ℝ => c - (x : ℂ) * cₑ) (-cₑ) r := by
    have := ((hasDerivAt_id r).ofReal_comp.mul_const cₑ).const_sub c
    simpa using this
  obtain ⟨hslow, htrace⟩ := slowFlow_hasDerivAt_eigenvalue α₀ Δ hgd hgr
  set wr := Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2) with hwrdef
  set Ms := slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ) with hMs
  have hrate : (-cₑ * conj (c - (r : ℂ) * cₑ)).re = -(cₑ * conj (c - (r : ℂ) * cₑ)).re := by
    simp [neg_mul]
  refine ⟨?_, fun ε hε hεu μc hμneg hμc hμmax v w hv hw hwv hsimple => ?_⟩
  · have h := hslow.const_mul (-T)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · rw [hrate]; ring
    · simp only; ring
  obtain ⟨⟨⟨⟨hmε, heε⟩, hnε⟩, ⟨_, hε1'⟩⟩, ⟨_, hεe⟩⟩ := hu ⟨hε, by linarith⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ :=
    hblk (A r) ⟨r, abs_le.1 hr, rfl⟩ ε hε hε1'.le hεe.le
  rw [hpump] at hP
  have hw2 : wr ^ 2 = ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (by nlinarith [hwr r hr])
  have hwγ : γ / 2 ≤ wr := by
    rw [hwrdef]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hwr r hr]
  have htr := trace_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  have hdet := det_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  have hroot : (-α₀ + wr) ^ 2 - Ms.trace * (-α₀ + wr) + Ms.det = 0 := by
    rw [htr, hdet]; linear_combination hw2
  have hgap : Ms.trace + γ ≤ 2 * (-α₀ + wr) := by rw [htr]; linarith
  have hMsB : ‖Ms‖ ≤ Bt := (hbnd r hr).1.trans (le_max_left _ _)
  have hlamB : |-α₀ + wr| ≤ Bt := (hbnd r hr).2.trans (le_max_left _ _)
  obtain ⟨z, hz, hzmax, hzloc, -⟩ := hmε Ms (-α₀ + wr) hMsB hlamB hroot hgap P Q R S hP hQ hR hS
  -- the critical multiplier is `z`
  have hz0 : z < 0 := by
    have h1 := (abs_le.1 hzloc).2
    have h2 : |ε * T * (-α₀ + wr)| ≤ ε * (T * Bt) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ε * T)]
      have := mul_le_mul_of_nonneg_left hlamB (by positivity : 0 ≤ ε * T)
      linarith
    have h3 : Km * ε ^ 2 ≤ Km * ε := mul_le_mul_of_nonneg_left (by nlinarith) hKm
    have h4 := (abs_le.1 h2).1
    nlinarith
  have hmap := congrArg (fun M => M.map (algebraMap ℝ ℂ)) heq
  have hμz : μc = z := by
    have h1 := hzmax _ (hmap ▸ hμc)
    have h2 := hμmax _ (hmap ▸ hz)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
    rw [abs_of_neg hμneg, abs_of_neg hz0] at h1 h2
    linarith
  -- the Duhamel compressions
  set Gε := ∫ τ in (0 : ℝ)..T, transition (fullN s d ω As (A r) B Rm ε) T τ *
    modReal (A' r) ω τ * transition (fullN s d ω As (A r) B Rm ε) τ 0 with hGε
  set G0 := ∫ τ in (0 : ℝ)..T,
    transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) T τ * modReal (A' r) ω τ *
      transition (fun _ => fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) τ 0 with hG0def
  have hAr : ‖A r‖ ≤ a := ha r (abs_le.1 hr)
  have hA'r : ‖A' r‖ ≤ a' := ha' r (abs_le.1 hr)
  have hdiff : ‖Gε - G0‖ ≤ KD * ε := hD (A r) (A' r) hAr hA'r ε hε hε1'.le hεe.le
  have hGεb : ‖Gε‖ ≤ Bt := by
    have h1 : ‖Gε‖ ≤ ‖G0‖ + ‖Gε - G0‖ := by
      calc ‖Gε‖ = ‖G0 + (Gε - G0)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 : KD * ε ≤ KD := by nlinarith
    exact h1.trans ((add_le_add (hG0 (A' r) hA'r) (hdiff.trans h2)).trans (le_max_right _ _))
  -- the eigenprojection of `μ_c`
  have hproj := heε Ms (-α₀ + wr) hMsB hlamB hgap P Q R S hP hQ hR hS μc
    (hμz ▸ hzloc) v w (hmap ▸ hv) (hmap ▸ hw) hwv Gε hGεb
  -- the averaging identity and the slow eigenvalue derivative
  have h11 : G0.toBlocks₁₁ = -(T • slowFlowMatrix 0 0 (-cₑ)) := by
    rw [hG0def, duhamel_unperturbed_toBlocks₁₁ hω, hpd]
  set Pj := Ms - (Ms.trace - (-α₀ + wr)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) with hPj
  set den := 2 * (-α₀ + wr) - Ms.trace with hden
  have hden0 : γ ≤ den := by rw [hden]; linarith
  have ht0 : (G0.toBlocks₁₁ * Pj).trace / den = T * ((cₑ * conj (c - (r : ℂ) * cₑ)).re / wr) := by
    rw [h11, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      neg_div, mul_div_assoc, htrace, hrate]
    ring
  -- the `O(ε)` change of the projected trace
  have htd : |(Gε.toBlocks₁₁ * Pj).trace / den - (G0.toBlocks₁₁ * Pj).trace / den| ≤
      (2 * B2 + 8 * B2 ^ 2 / γ) * ε := by
    set X := (ε⁻¹ • (Gε - G0)).toBlocks₁₁ with hX
    have hXe : (Gε.toBlocks₁₁ * Pj).trace / den - (G0.toBlocks₁₁ * Pj).trace / den =
        ε * ((X * Pj).trace / den) := by
      have e1 : X = ε⁻¹ • (Gε.toBlocks₁₁ - G0.toBlocks₁₁) := rfl
      rw [e1, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, smul_eq_mul]
      field_simp
    have hXn : ‖X‖ ≤ KD := by
      refine ((BlockAveraging.norm_toBlocks_le _).1).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_le_iff₀ hε]
      linarith
    have hb := BlockEigenprojection.abs_trace_proj_le (G := X) (Ms := Ms) (B := B2)
      (fun i j => (LTI.abs_entry_le_norm X i j).trans (hXn.trans (le_max_right _ _)))
      (fun i j => (LTI.abs_entry_le_norm Ms i j).trans ((hbnd r hr).1.trans (le_max_left _ _)))
      ((hbnd r hr).2.trans (le_max_left _ _)) hgap hγ0
    rw [hXe, abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hε.le
  -- the derivative
  obtain ⟨ρ, hρ0, hder⟩ := fullN_hasDerivAt_margin As (hAd r) hω B Rm (hRc ε hε hεe.le)
    (hRb ε hε hεe.le) hv hw hwv hsimple (by exact_mod_cast hμneg.ne)
  refine ⟨ρ, hρ0, fun μ hμ => ⟨_, hder μ hμ, ?_⟩⟩
  set Xc := w ⬝ᵥ (Gε.map (algebraMap ℝ ℂ) *ᵥ v) / (w ⬝ᵥ v) with hXc
  have hval : -(((ε : ℂ) * Xc * conj (μc : ℂ)).re / ‖(μc : ℂ)‖) = ε * Xc.re := by
    rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hμneg]
    have e : ((ε : ℂ) * Xc * (μc : ℂ)).re = ε * μc * Xc.re := by
      simp [Complex.mul_re]; ring
    rw [e]
    field_simp
    exact mul_div_cancel_left₀ _ hμneg.ne
  rw [hval]
  set t1 := (Gε.toBlocks₁₁ * Pj).trace / den with ht1
  have hre : |Xc.re - t1| ≤ Ke * ε := by
    have h := Complex.abs_re_le_norm (Xc - (t1 : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact h.trans hproj
  rw [ht0] at htd
  have : ε * Xc.re - ε * (T * ((cₑ * conj (c - (r : ℂ) * cₑ)).re / wr)) =
      ε * ((Xc.re - t1) + (t1 - T * ((cₑ * conj (c - (r : ℂ) * cₑ)).re / wr))) := by ring
  rw [this, abs_mul, abs_of_pos hε]
  have h3 := (abs_add_le _ _).trans (add_le_add hre htd)
  calc ε * |Xc.re - t1 + (t1 - T * ((cₑ * conj (c - (r : ℂ) * cₑ)).re / wr))|
      ≤ ε * (Ke * ε + (2 * B2 + 8 * B2 ^ 2 / γ) * ε) := mul_le_mul_of_nonneg_left h3 hε.le
    _ = (Ke + (2 * B2 + 8 * B2 ^ 2 / γ)) * ε ^ 2 := by ring

end powerlib.ParametricResonance.MarginDerivativeUniform
