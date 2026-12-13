import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.Margin
import theorem.Estimation.YuleWalkerLowerTail

/-! # Exponential deviation bound for the Yule–Walker margin of a mode coordinate

The Yule–Walker margin `m̂_N = 1 − |μ̂_N|` of the stroboscopic mode coordinate `z_k = ℓ ⬝ x_k`
of a linear chain `x_{k+1} = M x_k + ξ_k` with `ℓᵀ M = μ ℓᵀ` (`Margin.ywMargin`) has, for
Gaussian projected innovations, an exponentially small deviation probability:
`P(|m̂_{N+1} − m| ≥ δ) ≤ 2 e^{−(1 − η)Nδ²/2} + e^{N(η + log(1 − η))/2}` for every `0 < η < 1`,
and `≤ 3 e^{−c N δ²}` with `c = (log 2 − 1/2)/2` for `0 < δ ≤ 1`. The bound holds for every real
`μ`: a stable, critical or unstable mode, with no stationarity of the record.

Scope.
* The projected innovations `ε = ModeMeter.modeInnov ℓ x₀ ξ` (`ε₀ = ℓ ⬝ x₀`,
  `ε_{k+1} = ℓ ⬝ ξ_k`) are mutually independent and measurable, `ε_{k+1} ~ N(0, q)` with
  `q ≠ 0`; the initial value `ℓ ⬝ x₀` is arbitrary. The other multipliers of `M` play no role.
* Generic mathematics; no model.

Source: the Yule–Walker mode meter of IEEE PES TR-110 "Forced Oscillations in Power Systems"
(2023) §2.1 and of the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026);
P. J. Brockwell, R. A. Davis, *Time Series: Theory and Methods* (1991) §8.1; the self-normalised
martingale bounds of `Estimation.YuleWalker` (V. H. de la Peña, Ann. Probab. 27 (1999)).

Results.
* `ywMargin_deviation_le_exp` — the bound in `η`.
* `ywMargin_deviation_le_uniform` — `P(|m̂_{N+1} − m| ≥ δ) ≤ 3 e^{−c N δ²}`, `0 < δ ≤ 1`.

Corrections.
* `Margin.ywMargin_deviation_le` (Chebyshev `C(δ)/N`, `|μ| < 1`): for Gaussian innovations the
  deviation of the Yule–Walker margin is exponentially small in `N`, for every real `μ`.
-/

noncomputable section
namespace powerlib.ParametricResonance.Margin

open MeasureTheory ProbabilityTheory Real Filter Finset Matrix
open scoped NNReal ENNReal

variable {X : Type*} [Fintype X] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Exponential deviation bound for the Yule–Walker margin of a mode coordinate.** Let
`x_{k+1} = M x_k + ξ_k`, `ℓᵀ M = μ ℓᵀ` (any real `μ`), and let the projected innovations
`ε = ModeMeter.modeInnov ℓ x₀ ξ` be independent and measurable with `ε_{k+1} ~ N(0, q)`,
`q ≠ 0` (`ε₀ = ℓ ⬝ x₀` arbitrary). For `δ > 0`, `0 < η < 1`, `N > 0`:
`P(|m̂_{N+1} − m| ≥ δ) ≤ 2 e^{−(1 − η)Nδ²/2} + e^{N(η + log(1 − η))/2}`, where
`m̂_{N+1} = 1 − |μ̂_{N+1}|` is the margin estimate of the record `z_k = ℓ ⬝ x_k`. -/
@[tmio T, powerlib_foundation] theorem ywMargin_deviation_le_exp
    {M : Matrix X X ℝ} {ℓ : X → ℝ} {μ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ)
    {x ξ : ℕ → Ω → X → ℝ} (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    {ε : ℕ → Ω → ℝ} (hε : ModeMeter.modeInnov ℓ (x 0) ξ = ε)
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) {q : ℝ≥0}
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (hη1 : η < 1) {N : ℕ} (hN : 0 < N) :
    P.real {ω | δ ≤ |ywMargin (fun k => ℓ ⬝ᵥ x k ω) (N + 1) - margin μ|} ≤
      2 * exp (-((1 - η) * N * δ ^ 2 / 2)) + exp (N * (η + log (1 - η)) / 2) := by
  have hz : ∀ ω, (fun k => ℓ ⬝ᵥ x k ω) = fun k => Estimation.YuleWalker.arSeq μ ε k ω :=
    fun ω => funext fun k => by rw [ModeMeter.modeCoord_eq_arSeq hℓ hstep, hε]
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (Estimation.YuleWalker.measure_abs_ywEst_sub_ge_le_exp hm hind hlaw hq hδ hη hη1 hN)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hz ω] at hω
  exact hω.trans (abs_ywMargin_sub_le _ _ _)

/-- **Exponential Yule–Walker margin bound with explicit constants.** Under the hypotheses of
`ywMargin_deviation_le_exp`, for `0 < δ ≤ 1` and `N > 0`:
`P(|m̂_{N+1} − m| ≥ δ) ≤ 3 e^{−c N δ²}` with `c = (log 2 − 1/2)/2`, for every real `μ`. -/
@[tmio T, powerlib_foundation] theorem ywMargin_deviation_le_uniform
    {M : Matrix X X ℝ} {ℓ : X → ℝ} {μ : ℝ} (hℓ : ℓ ᵥ* M = μ • ℓ)
    {x ξ : ℕ → Ω → X → ℝ} (hstep : ∀ k ω, x (k + 1) ω = M *ᵥ x k ω + ξ k ω)
    {ε : ℕ → Ω → ℝ} (hε : ModeMeter.modeInnov ℓ (x 0) ξ = ε)
    (hm : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P) {q : ℝ≥0}
    (hlaw : ∀ k, P.map (ε (k + 1)) = gaussianReal 0 q) (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {N : ℕ} (hN : 0 < N) :
    P.real {ω | δ ≤ |ywMargin (fun k => ℓ ⬝ᵥ x k ω) (N + 1) - margin μ|} ≤
      3 * exp (-((log 2 - 1 / 2) / 2 * N * δ ^ 2)) := by
  have hz : ∀ ω, (fun k => ℓ ⬝ᵥ x k ω) = fun k => Estimation.YuleWalker.arSeq μ ε k ω :=
    fun ω => funext fun k => by rw [ModeMeter.modeCoord_eq_arSeq hℓ hstep, hε]
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (Estimation.YuleWalker.measure_abs_ywEst_sub_ge_le_uniform hm hind hlaw hq hδ hδ1 hN)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hz ω] at hω
  exact hω.trans (abs_ywMargin_sub_le _ _ _)

end powerlib.ParametricResonance.Margin
