import theorem.ParametricResonance.MarginDerivative
import theorem.ParametricResonance.BlockEigenprojection
import theorem.ParametricResonance.ForcedOrbitFloquet
import theorem.ParametricResonance.ClusterMultiplicity

/-! # The margin rate of the full core at fixed `ε` as a derivative, uniformly in the weakening

`MarginRateUniform.averagingN_margin_secant_rate` gives the slow-flow rate of the exact margin of
the `n`-state core (`BlockAveraging.fullN`) only as a secant rate for `ε ≪ |r| ≪ 1`;
`MarginDerivative.fullN_hasDerivAt_margin` gives the pointwise `r`-derivative at fixed `ε`,
`m'(ε, r) = −ε Re((w S'_ε v)/(w v) μ̄_c)/|μ_c|`. This file compares the two: for the weakened
core with pump coefficient `c − r c_e` (`A(r)` differentiable, `A'` continuous) there are
`r₀, ε₀, K` such that for all `|r| ≤ r₀`, `0 < ε ≤ ε₀` a real critical multiplier exists, every
real critical multiplier `μ_c` is negative and simple, and there is `ρ > 0` such that for
every selection `μ(r')` of a multiplier near `μ_c`, the margin `1 − |μ(r')|` is
differentiable at `r` with `|m'(ε, r) − εT Re(c_e conj(c − r c_e))/w(r)| ≤ Kε²`,
`w(r) = √(|c − r c_e|² − Δ²)`, and
`T Re(c_e conj(c − r c_e))/w(r) = d/dr[T(α₀ − w(r))] = −T w'(r)`
(`fullN_margin_derivative_uniform`): `m'(ε, r) = −εT w'(r) + O(ε²)` uniformly in `r`.

The proof assembles five pieces.
* The critical multiplier is unique and simple (`block_margin_simple`): by the Riccati
  decoupling `charpoly Φ = charpoly(P − Q X) · charpoly(S + X Q)`
  (`BlockDecoupling.charpoly_decoupled_complex`) every real multiplier of maximal modulus is a root
  of the `2 × 2` factor, whose roots are the root `z` of `BlockMargin.block_margin` and
  `tr(P − Q X) − z ∈ (z, 0)`; so it is `z`, negative, and of root multiplicity `1`
  (`ClusterMultiplicity.roots_eq_pair`, `BlockDecoupling.lower_block_inside`).
* The eigenprojection of `μ_c`: the blocks of the monodromy from
  `BlockAveraging.monodromy_blocks_uniform`, and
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
* The sign and the simplicity of the critical multiplier are derived (`block_margin_simple`),
  and so are right and left eigenvectors `v`, `w` with `w v ≠ 0`
  (`Modal.exists_eigenvectors_dotProduct_ne_zero`); no hypothesis is left at `μ_c`.
* Continuity of `r ↦ m'(ε, r)`: the monodromy is `C¹` in `r` (`fullN_contDiff_monodromy`,
  `Periodic.contDiff_transition_param`), so a simple nonzero multiplier and its margin are `C¹`
  (`fullN_contDiffAt_margin`, `Semisimple.contDiffAt_simple_eigenvalue`); in particular the
  margin of every selection of `μ_c` in `fullN_margin_derivative_uniform` is `C¹` at `r`, so its
  derivative `m'(ε, ·)` exists near `r` and is continuous at `r`.

Source: wave-14 briefs H4c and H5c (item 3); `MarginRateUniform.averagingN_margin_secant_rate`
(the secant rate), `MarginDerivative.fullN_hasDerivAt_margin`,
`MarginDerivative.fullN_duhamel_sub_le`, `BlockEigenprojection.block_eigenprojection`,
`BlockMargin.block_margin`, `ClusterMultiplicity.block_cluster_simple` (the same decoupling
argument on the boundary); Kato, *Perturbation Theory for Linear Operators*, Ch. II §2
(derivative of a simple eigenvalue); J. A. Sanders, F. Verhulst, J. Murdock, *Averaging Methods
in Nonlinear Dynamical Systems* (2007), ch. 2.

Results.
* `duhamel_unperturbed_toBlocks₁₁` — `(∫₀ᵀ Φ₀(T, τ) Re{A' e^{jωτ}} Φ₀(τ, 0) dτ)₁₁ =
  −T M_slow(0, 0, g'/2)`.
* `slowFlow_hasDerivAt_eigenvalue` — the derivative of the larger slow exponent and its
  eigenprojection formula.
* `block_margin_simple` — the critical multiplier of `BlockMargin.block_margin` is the only real
  multiplier of maximal modulus, negative and simple.
* `fullN_contDiff_monodromy` — the monodromy of the core is `C¹` in the pump parameter.
* `fullN_contDiffAt_margin` — a simple nonzero multiplier and its margin are `C¹`; `m'` is
  continuous.
* `fullN_margin_derivative_uniform` — `m'(ε, r) = −εT w'(r) + O(ε²)`, uniformly for `|r| ≤ r₀`,
  with the margin `C¹` at `r`.

Corrections.
* `MarginRateUniform`, `MarginDerivative` (Scope: "its comparison with the slow-flow rate up to
  `O(ε²)` uniformly in `r` is not assembled"): assembled here, with no hypothesis at the
  critical multiplier.
* `MarginDerivative` (Scope: `BlockMargin.block_margin` "does not expose the multiplicity"): the
  critical multiplier is simple (`block_margin_simple`).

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

open Polynomial in
/-- The other root of a real `2 × 2` characteristic polynomial: if `z` is a root, so is
`tr N − z`. -/
@[tmio T, powerlib_foundation] private theorem isRoot_trace_sub {N : Matrix (Fin 2) (Fin 2) ℝ}
    {z : ℝ}
    (h : (N.map (algebraMap ℝ ℂ)).charpoly.IsRoot (z : ℂ)) :
    (N.map (algebraMap ℝ ℂ)).charpoly.IsRoot ((N.trace - z : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two] at h ⊢
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h ⊢
  rw [Matrix.trace_fin_two] at h ⊢
  rw [Matrix.trace_fin_two]
  simp only [Matrix.map_apply] at h ⊢
  push_cast
  linear_combination h

set_option maxHeartbeats 1000000 in
open Polynomial in
/-- **The critical multiplier of `BlockMargin.block_margin` is the only one, and it is simple.**
In the setting of `BlockMargin.block_margin` (`T > 0`, `ρ(E) < 1`, `‖M_s‖, |λ| ≤ B`,
`λ² − tr M_s λ + det M_s = 0`, gap `2λ − tr M_s ≥ g > 0`, blocks with constant `C`) there is
`K ≥ 0` such that for all small `ε > 0` the complexified `Φ = [[P, Q], [R, S]]` has a real
eigenvalue of maximal modulus, and every real eigenvalue `μ_c` of maximal modulus is negative,
satisfies `|μ_c − (−1 − εTλ)| ≤ Kε²` and is a simple root of the characteristic polynomial.
(`charpoly Φ = charpoly(P − Q X) · charpoly(S + X Q)`; the `2 × 2` factor has the two distinct
negative roots `μ_c < tr(P − Q X) − μ_c`, the other factor no root of modulus `≥ c`.) -/
@[tmio T, powerlib_foundation] theorem block_margin_simple {T : ℝ} (hT : 0 < T)
    {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {B g C : ℝ} (hB : 0 ≤ B) (hg : 0 < g)
    (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Ms : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      ‖Ms‖ ≤ B → |lam| ≤ B → lam ^ 2 - Ms.trace * lam + Ms.det = 0 →
      Ms.trace + g ≤ 2 * lam →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      (∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) ∧
        ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      ∀ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) →
        (∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) →
        μc < 0 ∧ |μc - (-1 - ε * T * lam)| ≤ K * ε ^ 2 ∧
        ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (μc : ℂ) = 1 := by
  obtain ⟨Km, hKm, hm⟩ := BlockMargin.block_margin (Y := Y) hT hρ hB hg hC
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := T * B + C) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  obtain ⟨c, η, hc0, hc1, hη, hlow⟩ := BlockDecoupling.lower_block_inside hρ
  set C₂ := C + 2 * κ * C * C with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a < b := by
    intro a b hb
    filter_upwards [Ioo_mem_nhdsGT (show 0 < b / (|a| + 1) by positivity)] with ε ⟨h0, h1⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [le_abs_self a, abs_nonneg a]
  refine ⟨Km, hKm, ?_⟩
  filter_upwards [hm, ev 1 1 one_pos, ev 1 ε₀ hε₀, ev (C + 2 * κ * C * C) η hη,
    ev (T * B + Km) (1 - c) (by linarith), ev (2 * C₂ + 2 * Km) (T * g) (by positivity),
    ev (3 * T * B + 2 * C₂ + Km) 1 one_pos, self_mem_nhdsWithin] with ε hmε hε1 hεε₀ hεη hεc
    hεg hεz hε
  rw [mul_one] at hε1 hεε₀
  have hε : 0 < ε := hε
  have hεsq : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le two_ne_zero
  intro Ms lam hMs hlam hroot hgap P Q R S hP hQ hR hS
  obtain ⟨z, hz, hzmax, hzloc, -⟩ := hmε Ms lam hMs hlam hroot hgap P Q R S hP hQ hR hS
  -- decoupling
  have hP1 : ‖P + 1‖ ≤ (T * B + C) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • Ms) - (ε * T) • Ms := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left hεsq hC
    have h2 : ε * T * ‖Ms‖ ≤ ε * T * B := mul_le_mul_of_nonneg_left hMs (by positivity)
    linarith
  obtain ⟨-, -, X, hX, hXn⟩ := hric ε hε hεε₀.le P Q R S hP1 hQ hR hS
  have hQX : ‖Q * X‖ ≤ C * ε * (2 * κ * C * ε) :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul hQ hXn (norm_nonneg _) (by positivity))
  have hXQ : ‖X * Q‖ ≤ 2 * κ * C * ε * (C * ε) :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul hXn hQ (norm_nonneg _) (by positivity))
  set N := P - Q * X with hNdef
  have hN : ‖N + 1 + (ε * T) • Ms‖ ≤ C₂ * ε ^ 2 := by
    have e : N + 1 + (ε * T) • Ms = (P + 1 + (ε * T) • Ms) - Q * X := by rw [hNdef]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [hC₂]; nlinarith
  have hlow' : ∀ ν ∈ spectrum ℂ ((S + X * Q).map (algebraMap ℝ ℂ)), ‖ν‖ < c := by
    refine hlow _ ?_
    have e : S + X * Q - E = (S - E) + X * Q := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : 2 * κ * C * ε * (C * ε) ≤ 2 * κ * C * C * ε := by
      have : 2 * κ * C * ε * (C * ε) = (2 * κ * C * C * ε) * ε := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hε1.le
    nlinarith
  have hfac := BlockDecoupling.charpoly_decoupled_complex P Q R S hX
  have hne0 : (N.map (algebraMap ℝ ℂ)).charpoly *
      ((S + X * Q).map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero
  -- the trace of the critical block
  have htrN : |N.trace - (-2 - ε * T * Ms.trace)| ≤ 2 * C₂ * ε ^ 2 := by
    have h := Boundary.abs_trace_fin_two_le (N + 1 + (ε * T) • Ms)
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at h
    have e : N.trace - (-2 - ε * T * Ms.trace) = N.trace + (2 : ℕ) + ε * T * Ms.trace := by
      push_cast; ring
    rw [e]
    linarith
  have htrMs : |Ms.trace| ≤ 2 * B := (Boundary.abs_trace_fin_two_le Ms).trans (by linarith)
  have hzl := abs_le.1 hzloc
  have htrl := abs_le.1 htrN
  have hMl := abs_le.1 htrMs
  have hll := abs_le.1 hlam
  have hKε : Km * ε ^ 2 ≤ Km * ε := mul_le_mul_of_nonneg_left hεsq hKm
  have hC₂ε : C₂ * ε ^ 2 ≤ C₂ * ε := mul_le_mul_of_nonneg_left hεsq hC₂0
  have hTl : ε * T * |lam| ≤ ε * T * B := mul_le_mul_of_nonneg_left hlam (by positivity)
  have hTl' := abs_le.1 (show |ε * T * lam| ≤ ε * T * B by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε * T)]; exact hTl)
  -- `z` is negative, with `|z| > c`
  have hz0 : z < 0 := by nlinarith
  have hzc : c < |z| := by rw [abs_of_neg hz0]; nlinarith
  -- the other root of the critical block
  set z' := N.trace - z with hz'
  have hzz' : z < z' := by
    have h1 : ε * T * g ≤ ε * T * (2 * lam - Ms.trace) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hz'0 : z' < 0 := by
    have h1 : ε * T * (lam - Ms.trace) ≤ ε * T * (3 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hnotlow : ∀ ν : ℂ, c ≤ ‖ν‖ → ¬ ((S + X * Q).map (algebraMap ℝ ℂ)).charpoly.IsRoot ν :=
    fun ν hν h => absurd (hlow' ν (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h)) (not_lt.mpr hν)
  have hrootN : ∀ ν : ℝ, (ν : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) →
      c ≤ |ν| → (N.map (algebraMap ℝ ℂ)).charpoly.IsRoot (ν : ℂ) := by
    intro ν hν hνc
    have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hν
    rw [hfac, Polynomial.root_mul] at h
    rcases h with h | h
    · exact h
    · exact absurd h (hnotlow _ (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hνc))
  have hrz := hrootN z hz hzc.le
  have hroots : (N.map (algebraMap ℝ ℂ)).charpoly.roots = {(z : ℂ), (z' : ℂ)} :=
    ClusterMultiplicity.roots_eq_pair (Matrix.charpoly_monic _).ne_zero
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) hrz (isRoot_trace_sub hrz)
      (fun h => hzz'.ne (Complex.ofReal_injective h))
  refine ⟨⟨z, hz, hzmax⟩, fun μc hμc hμmax => ?_⟩
  have h1 := hzmax _ hμc
  have h2 := hμmax _ hz
  rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
  have hμabs : |μc| = |z| := le_antisymm h1 h2
  have hμN := hrootN μc hμc (by rw [hμabs]; exact hzc.le)
  have hmem : (μc : ℂ) ∈ (N.map (algebraMap ℝ ℂ)).charpoly.roots :=
    (mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμN
  rw [hroots] at hmem
  have hμz : μc = z := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Complex.ofReal_injective h
    · have h' : μc = z' := Complex.ofReal_injective h
      rw [h', abs_of_neg hz'0, abs_of_neg hz0] at hμabs
      exact absurd hμabs (by linarith)
  rw [hμz]
  refine ⟨hz0, hzloc, ?_⟩
  rw [hfac, Polynomial.rootMultiplicity_mul hne0,
    Polynomial.rootMultiplicity_eq_zero (hnotlow _ (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hzc.le)), add_zero,
    ← Polynomial.count_roots, hroots]
  simp [hzz'.ne]

/-- **The monodromy of the core is `C¹` in the pump parameter.** For `A` differentiable with
`A'` continuous, a fixed `ε`, a continuous remainder `‖R_ε‖ ≤ C_R` and `T ≥ 0`,
`r ↦ Φ_r(T) = monodromy (fullN s d ω A_s (A r) B R ε) T 0` is `C¹`
(`Periodic.contDiff_transition_param` with `∂_r fullN = ε Re{A'(r) e^{jωt}}`, uniform in `t`
by `BlockThirdOrderClosedForm.norm_modN_le`). -/
@[tmio T, powerlib_foundation] theorem fullN_contDiff_monodromy (s d ω : ℝ) (As : Matrix Y Y ℝ)
    {A A' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} (hAd : ∀ r, HasDerivAt A (A' r) r)
    (hA' : Continuous A') (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε CR : ℝ} (hRc : Continuous (Rm ε))
    (hRb : ∀ t, ‖Rm ε t‖ ≤ CR) {T : ℝ} (hT : 0 ≤ T) :
    ContDiff ℝ 1 (fun r => monodromy (fullN s d ω As (A r) B Rm ε) T 0) := by
  set F : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun r => fullN s d ω As (A r) B Rm ε
    with hF
  set F' : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun r t => ε • modReal (A' r) ω t
    with hF'
  have hFc : ∀ ρ, Continuous (F ρ) := fun ρ =>
    BlockAveraging.continuous_fullN s d ω As (A ρ) B Rm ε hRc
  have hF'c : ∀ ρ, Continuous (F' ρ) := fun ρ =>
    (TwoToOne.continuous_modReal (A' ρ) ω).const_smul ε
  have hFb : ∀ ρ, ∃ M, ∀ τ, ‖F ρ τ‖ ≤ M := fun ρ => by
    refine ⟨‖fromBlocks (complexSymm (-(ε * s)) (ω / 2 - ε * d)) 0 0 As‖ +
      |ε| * (‖A ρ‖ + ‖B‖) + ε ^ 2 * CR, fun τ => ?_⟩
    simp only [hF, fullN]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
      ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (BlockThirdOrderClosedForm.norm_modN_le _ ω τ) le_rfl)) (abs_nonneg ε)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left (hRb τ) (sq_nonneg ε)
  have hmod : ∀ (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) τ, ‖ε • modReal X ω τ‖ ≤ |ε| * ‖X‖ :=
    fun X τ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (BlockThirdOrderClosedForm.norm_modN_le _ ω τ)
        (abs_nonneg ε)
  have hF'b : ∀ ρ, ∃ M', ∀ τ, ‖F' ρ τ‖ ≤ M' := fun ρ => ⟨|ε| * ‖A' ρ‖, hmod (A' ρ)⟩
  have hd : ∀ ρ, ∀ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ τ,
      ‖F (ρ + h) τ - F ρ τ - h • F' ρ τ‖ ≤ η * |h| := by
    intro ρ η hη
    have hlo := hasDerivAt_iff_isLittleO_nhds_zero.mp (hAd ρ)
    filter_upwards [Asymptotics.isLittleO_iff.mp hlo (show 0 < η / (|ε| + 1) by positivity)]
      with h hh τ
    have e1 : F (ρ + h) τ - F ρ τ - h • F' ρ τ =
        ε • modReal (A (ρ + h) - A ρ - h • A' ρ) ω τ := by
      rw [MarginDerivative.modReal_sub_sub_smul]
      simp only [hF, hF', fullN, smul_add, smul_sub, smul_smul, mul_comm h ε]
      abel
    rw [e1]
    rw [Real.norm_eq_abs] at hh
    calc ‖ε • modReal (A (ρ + h) - A ρ - h • A' ρ) ω τ‖ ≤ |ε| * (η / (|ε| + 1) * |h|) :=
          (hmod _ τ).trans (mul_le_mul_of_nonneg_left hh (abs_nonneg ε))
      _ ≤ η * |h| := by
          rw [← mul_assoc, mul_div_assoc']
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
          rw [div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg ε]
  have hc : ∀ ρ, ∀ η > 0, ∀ᶠ ρ' in 𝓝 ρ, ∀ τ, ‖F' ρ' τ - F' ρ τ‖ ≤ η := by
    intro ρ η hη
    filter_upwards [Metric.tendsto_nhds.1 (hA'.tendsto ρ) (η / (|ε| + 1)) (by positivity)]
      with ρ' hρ' τ
    have e1 : F' ρ' τ - F' ρ τ = ε • modReal (A' ρ' - A' ρ - (0 : ℝ) • A' ρ) ω τ := by
      rw [MarginDerivative.modReal_sub_sub_smul]
      simp only [hF', zero_smul, sub_zero, smul_sub]
    rw [e1, zero_smul, sub_zero]
    rw [dist_eq_norm] at hρ'
    calc ‖ε • modReal (A' ρ' - A' ρ) ω τ‖ ≤ |ε| * (η / (|ε| + 1)) :=
          (hmod _ τ).trans (mul_le_mul_of_nonneg_left hρ'.le (abs_nonneg ε))
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg ε]
  have h := Periodic.contDiff_transition_param hFc hF'c hFb hF'b hd hc hT
  simpa only [monodromy, zero_add] using h

/-- **The margin of a simple multiplier of the core is `C¹` in the pump parameter.** In the
setting of `fullN_contDiff_monodromy`, let `e ≠ 0` be a simple root of the characteristic
polynomial of the complexified monodromy at `r₀`. There is `ρ > 0` such that every selection
`μ(r)` of a multiplier in `B(e, ρ)` near `r₀` is `C¹` at `r₀`, and so is its margin `1 − |μ(r)|`:
`m'(r) = d/dr (1 − |μ(r)|)` exists near `r₀` and is continuous at `r₀`
(`Semisimple.contDiffAt_simple_eigenvalue` on the `C¹` entries of the monodromy). -/
@[tmio T, powerlib_foundation] theorem fullN_contDiffAt_margin (s d ω : ℝ) (As : Matrix Y Y ℝ)
    {A A' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} (hAd : ∀ r, HasDerivAt A (A' r) r)
    (hA' : Continuous A') (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε CR : ℝ} (hRc : Continuous (Rm ε))
    (hRb : ∀ t, ‖Rm ε t‖ ≤ CR) {T : ℝ} (hT : 0 ≤ T) {r₀ : ℝ} {e : ℂ}
    (hsimple : ((monodromy (fullN s d ω As (A r₀) B Rm ε) T 0).map
      (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) (he : e ≠ 0) :
    ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ r in 𝓝 r₀, μ r ∈ spectrum ℂ
        ((monodromy (fullN s d ω As (A r) B Rm ε) T 0).map (algebraMap ℝ ℂ)) ∧
        μ r ∈ ball e ρ) →
      ContDiffAt ℝ 1 μ r₀ ∧ ContDiffAt ℝ 1 (fun r => margin (μ r)) r₀ ∧
      ∃ m' : ℝ → ℝ, ContinuousAt m' r₀ ∧
        ∀ᶠ r in 𝓝 r₀, HasDerivAt (fun x => margin (μ x)) (m' r) r := by
  have hΦ := fullN_contDiff_monodromy s d ω As hAd hA' B Rm hRc hRb hT
  have hent : ∀ i j, ContDiffAt ℝ 1 (fun r => ((monodromy (fullN s d ω As (A r) B Rm ε) T 0).map
      (algebraMap ℝ ℂ)) i j) r₀ := fun i j => by
    let E : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
    have h := (Complex.ofRealCLM.contDiff.comp (E.contDiff.comp hΦ)).contDiffAt (x := r₀)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)
  obtain ⟨ρ, hρ, hsel⟩ := LinearAlgebra.Semisimple.contDiffAt_simple_eigenvalue hent hsimple
  refine ⟨min ρ (‖e‖ / 2), lt_min hρ (by positivity), fun μ hμ => ?_⟩
  have hμC : ContDiffAt ℝ 1 μ r₀ := hsel μ (hμ.mono fun r hr =>
    ⟨hr.1, ball_subset_ball (min_le_left _ _) hr.2⟩)
  have hμ0 : μ r₀ ≠ 0 := by
    intro h0
    have h := (hμ.self_of_nhds).2
    rw [h0, mem_ball, dist_zero_left] at h
    have : ‖e‖ / 2 < ‖e‖ := half_lt_self (norm_pos_iff.2 he)
    linarith [min_le_right ρ (‖e‖ / 2)]
  have hmC : ContDiffAt ℝ 1 (fun r => margin (μ r)) r₀ := by
    have h := (contDiffAt_const (c := (1 : ℝ))).sub ((contDiffAt_norm ℝ hμ0).comp r₀ hμC)
    simpa [margin, Function.comp_def] using h
  refine ⟨hμC, hmC, ?_⟩
  obtain ⟨f', u, hu, hf'c, hf'⟩ := contDiffAt_one_iff.1 hmC
  refine ⟨fun r => f' r 1, (hf'c.continuousAt hu).clm_apply continuousAt_const, ?_⟩
  filter_upwards [hu] with r hr
  exact (hf' r hr).hasDerivAt

set_option maxHeartbeats 1600000 in
/-- **The margin rate of the full core at fixed `ε` is the slow-flow rate, uniformly.** In the
setting of `MarginRateUniform.averagingN_margin_expansion_uniform` with `A` differentiable
(`A'` continuous) and pump coefficient `c − r c_e`, `Δ² < |c|²`, `T = 2π/ω`,
`w(r) = √(|c − r c_e|² − Δ²)`: there are `r₀, ε₀ > 0` and `K` such that for every `|r| ≤ r₀`
the first-order coefficient `T(α₀ − w(r))` has derivative `T Re(c_e conj(c − r c_e))/w(r)`
(`= −T w'(r)`), and for every `0 < ε ≤ ε₀` the monodromy has a real critical multiplier, every
real critical multiplier `μ_c` (every multiplier of modulus `≤ |μ_c|`) is negative and a simple
root of the characteristic polynomial, and there is `ρ > 0` such that for every selection
`μ(x)` of a multiplier in `B(μ_c, ρ)` near `r` the margin `1 − |μ(x)|` is `C¹` at `r`
(`fullN_contDiffAt_margin`: `m'(ε, ·)` is continuous at `r`) and has a derivative `m'` at `r`
with `|m' − εT Re(c_e conj(c − r c_e))/w(r)| ≤ Kε²` (right and left eigenvectors of `μ_c` with
`w v ≠ 0` exist by `Modal.exists_eigenvectors_dotProduct_ne_zero`). -/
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
      ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ
          ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
        ∀ μ ∈ spectrum ℂ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      ∀ μc : ℝ,
      (μc : ℂ) ∈ spectrum ℂ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) →
      μc < 0 ∧ ((monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (μc : ℂ) = 1 ∧
      ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ x in 𝓝 r, μ x ∈ spectrum ℂ
          ((monodromy (fullN s d ω As (A x) B Rm ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ)) ∧ μ x ∈ ball (μc : ℂ) ρ) →
        ContDiffAt ℝ 1 (fun x => margin (μ x)) r ∧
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
  obtain ⟨Km, hKm, hm⟩ := block_margin_simple (Y := Y) hT hρ (B := Bt) (g := γ) hBt0 hγ0 hC
  obtain ⟨Ke, hKe, he⟩ := BlockEigenprojection.block_eigenprojection (Y := Y) hT hρ (B := Bt)
    (g := γ) (C := C) (K₀ := Km) hBt0 hγ0 hC hKm
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((hm.and he).and (Ioo_mem_nhdsGT one_pos)).and (Ioo_mem_nhdsGT hε1))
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
  refine ⟨?_, fun ε hε hεu => ?_⟩
  · have h := hslow.const_mul (-T)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · rw [hrate]; ring
    · simp only; ring
  obtain ⟨⟨⟨hmε, heε⟩, ⟨_, hε1'⟩⟩, ⟨_, hεe⟩⟩ := hu ⟨hε, by linarith⟩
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
  obtain ⟨hex, huniq⟩ := hmε Ms (-α₀ + wr) hMsB hlamB hroot hgap P Q R S hP hQ hR hS
  have hmap := congrArg (fun M => M.map (algebraMap ℝ ℂ)) heq
  refine ⟨?_, fun μc hμc hμmax => ?_⟩
  · obtain ⟨z, hz, hzmax⟩ := hex
    exact ⟨z, hmap ▸ hz, hmap ▸ hzmax⟩
  obtain ⟨hμneg, hμloc, hsimple⟩ := huniq μc (hmap ▸ hμc) (hmap ▸ hμmax)
  have hsimple' : ((monodromy (fullN s d ω As (A r) B Rm ε) T 0).map
      (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (μc : ℂ) = 1 := hmap ▸ hsimple
  obtain ⟨v, w, hv, hw, hwv⟩ := Modal.exists_eigenvectors_dotProduct_ne_zero hsimple'
  refine ⟨hμneg, hsimple', ?_⟩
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
    hμloc v w (hmap ▸ hv) (hmap ▸ hw) hwv Gε hGεb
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
    (hRb ε hε hεe.le) hv hw hwv hsimple' (by exact_mod_cast hμneg.ne)
  obtain ⟨ρ₂, hρ₂, hC1⟩ := fullN_contDiffAt_margin s d ω As hAd hA' B Rm (hRc ε hε hεe.le)
    (hRb ε hε hεe.le) hT.le hsimple' (by exact_mod_cast hμneg.ne)
  refine ⟨min ρ ρ₂, lt_min hρ0 hρ₂, fun μ hμ => ⟨(hC1 μ (hμ.mono fun x hx =>
    ⟨hx.1, ball_subset_ball (min_le_right _ _) hx.2⟩)).2.1, _, hder μ (hμ.mono fun x hx =>
    ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩), ?_⟩⟩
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
