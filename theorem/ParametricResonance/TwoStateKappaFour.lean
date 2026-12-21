import theorem.ParametricResonance.TwoStatePicardFifth
import theorem.ParametricResonance.TwoStateJacobianSixth

/-! # The two-state family: `κ₄` in closed form

`TwoStateReversible.two_state_conic_kappa_four` shows that on the conic `Δ₃(b, d) = 0` the
family `ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ` has `κ₀ = ⋯ = κ₃ = 0` and is decided by the
first nonvanishing `κₖ`, `k ≥ 4`, of its critical exponent (`TwoStateConicAllOrders.cexKappa`).
This file computes `κ₄` in closed form, for every `(b, d)`:

* the frame coefficients of the family are `cexFr0`, …, `cexFr4` on `[0, π]` (the coefficients
  `R₀, …, R₃` of its variational matrix are `TwoStateJacobianSixth.cexS`,
  `TwoStateJacobianSixth.two_state_jacobian_coeffs`), so its Picard coefficients `Z₁, …, Z₅` are
  `cexW1`, …, `cexW5` on `[0, π]` (`TwoStatePicardFifth.cex_picard_deriv`, uniqueness of
  primitives); the effective coefficients of the frame monodromy are `Zₘ₊₁(π)`
  (`TwoStatePicardFifth.cex_picard_pi`);
* `two_state_kappa_four_closed` — `κ₄ = π Q(b, d)/4644864000` with the quartic
  `Q = cexQ4 b d = −18144000 (3b − 4d)⁴ − 195955200 b³ − 2090188800 b² d + 2185639200 b² + …`;
* `two_state_conic_kappa_four_sign` — on the conic the sign of `Q` decides for all small `ε > 0`:
  `Q < 0` the forced orbit is locally exponentially stable, `Q > 0` unstable;
* `two_state_conic_kappa_four_region` — on the conic, in `u = 3b − 4d`, `726 Q = q(u)` for the
  quintic `q = cexConicQ` with exactly one real root `u₀ ∈ (6/5, 121/100)`: `κ₄ < 0` (stable) for
  `u < u₀`, `κ₄ > 0` (unstable) for `u > u₀`;
* `two_state_conic_kappa_four_zero` — at `u = u₀` (`Q = 0`) also `κ₅ = 0`: the first nonvanishing
  `κₖ`, `k ≥ 6`, decides;
* `two_state_degenerate_stable` — at the degenerate point `b = −5563/4752`, `d = −5563/6336` of
  `TwoStateConicAllOrders.two_state_degenerate_all_orders`,
  `κ₄ = −1346088576661π/3372171264000 < 0`: stable.

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model.
* `κ₄` for every `(b, d)`; off the conic `κ₂ = −Δ₃/π ≠ 0` decides
  (`TwoStateConicAllOrders.two_state_family_all_orders`). On the conic `Q` changes sign exactly
  once, at the root `u₀ ≈ 1.20297` of the quintic `q` (`two_state_conic_kappa_four_region`;
  `u₀` is given by its bracket `(6/5, 121/100)`, not in radicals). At the point `u = u₀` of the
  conic `κ₄ = 0` and, by reversibility, `κ₅ = 0` (`two_state_conic_kappa_four_zero`), so `κ₆` or
  higher decides; `κ₆` is not in closed form here (numerically, a research note of wave 14:
  shooting of the forced orbit and a fit of `log(−μ_c) = κ₆ε⁷ + O(ε⁹)`, `κ₆ ≈ −1.55 < 0` at
  `u = u₀`, i.e. stable). `κ₆` in closed form and the proved verdict at `u = u₀` (stable) are in
  `theorem/ParametricResonance/TwoStateKappaSix.lean`
  (`TwoStateKappaSix.two_state_kappa_six_closed`, `TwoStateKappaSix.two_state_conic_u0_stable`).

Source: the open items of `theorem/ParametricResonance/TwoStateReversible.lean` (Scope: "`κ₄` is not
in closed form here") and of `theorem/ParametricResonance/TwoStateConicAllOrders.lean` (Scope: "`κₖ`
for `k ≥ 3` is not reduced to closed form here"); `SeriesAllOrders.seriesKappa`,
`SeriesAllOrders.seriesCoeff_regular`, `CriticalBranch.kappaCoeff`,
`TwoStateConicAllOrders.two_state_family_all_orders`, `TwoStateReversible.two_state_reversible`;
Mathlib `eq_of_has_deriv_right_eq`.

Results.
* `cexQ4` — the quartic numerator of `κ₄`.
* `two_state_kappa_four_closed` — `κ₄ = π Q(b, d)/4644864000`.
* `two_state_conic_kappa_four_sign` — the verdict on the conic by the sign of `Q`.
* `cexConicQ` — `726 Q` on the conic, a quintic in `u = 3b − 4d`.
* `two_state_conic_kappa_four_region` — the sign of `κ₄` on the conic: one root `u₀` of `q`.
* `two_state_conic_kappa_four_zero` — at `Q = 0` on the conic `κ₀ = ⋯ = κ₅ = 0`; `κₖ`, `k ≥ 6`,
  decides.
* `two_state_degenerate_stable` — the degenerate point is locally exponentially stable.
* `picard_entry`, `eff_empty`, `kappa_low`, `cex_frame_low`, `picard_all` — the steps of the
  computation (one Picard step entrywise, `Fₘ = Zₘ₊₁(T)` without a stable block, the first four
  steps of `CriticalBranch.kappaCoeff`, `F₀, …, F₄` and `Z₁, …, Z₅` on `[0, π]`), public for
  `theorem/ParametricResonance/TwoStateKappaSix.lean`.

Corrections.
* Closes the research note of `TwoStateReversible` (`κ₄ ≈ −1.254` at the degenerate point, now
  exact and proved) and the numerical sign change at `u ≈ 1.203` (wave 13), now
  `two_state_conic_kappa_four_region`.
* On `Q = 0` of the conic `κ₅` does not decide: `κ₅ = κ₂²/2 = 0` there
  (`TwoStateReversible.two_state_reversible`), so the next candidate is `κ₆`.
* On the conic `Q` is a quintic in `u = 3b − 4d`, not a quartic as an earlier scope note said:
  the quartic part of `Q` in `(b, d)` is `−18144000 u⁴`, but on the conic `b` is quadratic in `u`.

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers, local
exponential stability and instability).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateKappaFour

set_option maxSynthPendingDepth 3

open Matrix Set Filter Topology Complex
open scoped Matrix.Norms.Operator
open TwoStateCounterexample TwoStateCounterexampleOrbit TwoStateOrbitSixth TwoStateConicAllOrders
open TwoStateJacobianSixth TwoStatePicardFifth
open ForcedOrbit (matX)
open SeriesAllOrders (seriesKappa physSeries seriesFrameCoeff seriesCoeff seriesDeriv)
open CriticalBranch (kappaCoeff detCoeff effCoeff)
open BlockAveraging (physJ expS)
open Transform (complexSymm)

local notation "X₂" => Fin 2 ⊕ Empty

/-- The quartic numerator `Q(b, d)` of `κ₄ = π Q/4644864000`. -/
def cexQ4 (b d : ℝ) : ℝ :=
  -1469664000 * b ^ 4 + 7838208000 * b ^ 3 * d - 195955200 * b ^ 3 -
    15676416000 * b ^ 2 * d ^ 2 - 2090188800 * b ^ 2 * d + 2185639200 * b ^ 2 +
    13934592000 * b * d ^ 3 + 8360755200 * b * d ^ 2 - 2233716480 * b * d + 4934928960 * b -
    4644864000 * d ^ 4 - 6967296000 * d ^ 3 - 23385600 * d ^ 2 - 2802824064 * d + 780768577

/-- `Q` on the conic in `u = 3b − 4d`, times `726`: the quintic
`q(u) = 5443200000u⁵ + 12750048000u⁴ − 50860483200u³ + 213398578080u² + 902265497796u −
1346088576661` (`two_state_conic_kappa_four_region`: `726 Q(b, d) = q(3b − 4d)` on the conic). -/
def cexConicQ (u : ℝ) : ℝ :=
  5443200000 * u ^ 5 + 12750048000 * u ^ 4 - 50860483200 * u ^ 3 + 213398578080 * u ^ 2 +
    902265497796 * u - 1346088576661

/-- One step of the Picard recursion, entrywise: a function with the derivative of the entry of
`Zₙ₊₁` on `[0, T]` that vanishes at `0` is that entry on `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem picard_entry {X : Type*} [Fintype X]
    [DecidableEq X] {F : ℕ → ℝ → Matrix X X ℝ} (hF : ∀ n, Continuous (F n)) (n : ℕ) {T : ℝ}
    (i j : X) {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hg' : ∀ s ∈ Icc 0 T, seriesDeriv F (n + 1) s i j = g' s) :
    ∀ t ∈ Icc 0 T, seriesCoeff F (n + 1) t i j = g t := by
  set φ : Matrix X X ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j) with hφ
  obtain ⟨-, hd⟩ := SeriesAllOrders.seriesCoeff_regular hF (n + 1)
  have hf : ∀ s, HasDerivAt (fun t => seriesCoeff F (n + 1) t i j)
      (seriesDeriv F (n + 1) s i j) s := fun s => φ.hasFDerivAt.comp_hasDerivAt s (hd s)
  have hf0 : seriesCoeff F (n + 1) 0 i j = 0 := by
    rw [SeriesAllOrders.seriesCoeff_succ]
    simp
  have hfc : Continuous fun t => seriesCoeff F (n + 1) t i j :=
    continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  exact eq_of_has_deriv_right_eq (fun s _ => (hf s).hasDerivWithinAt)
    (fun s hs => by rw [hg' s (Ico_subset_Icc_self hs)]; exact (hg s).hasDerivWithinAt)
    hfc.continuousOn hgc.continuousOn (by rw [hf0, h0])

/-- Without a stable block the effective coefficients of a frame monodromy are the Picard
coefficients: `Fₘ = Zₘ₊₁(T)`. -/
@[tmio T, powerlib_foundation] theorem eff_empty
    (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) (T : ℝ) (E : Matrix Empty Empty ℝ)
    (m : ℕ) : effCoeff (seriesFrameCoeff F T E) m = (seriesCoeff F (m + 1) T).toBlocks₁₁ := by
  have h0 : ∀ (A : Matrix (Fin 2) Empty ℝ) (B : Matrix Empty (Fin 2) ℝ), A * B = 0 := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  rw [effCoeff, CriticalBranch.critCoeff, seriesFrameCoeff, BlockAveraging.fromBlocks_neg_one_mul]
  simp [h0]

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem fr0_eq (R : ℕ → ℝ → Matrix X₂ X₂ ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 0 s (Sum.inl i)
      (Sum.inl j) = cexFr0 s i j := by
  have hc : BlockAveraging.clampT (2 * Real.pi / 2) s = s :=
    BlockAveraging.clampT_of_mem (by rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact hs)
  have h2 : 2 * s / 2 = s := by ring
  simp only [physSeries, BlockAveraging.Fzc, hc, BlockAveraging.Fz]
  fin_cases i <;> fin_cases j <;>
    simp [BlockAveraging.Psi, BlockAveraging.PsiInv, h2, Transform.rot, TwoToOne.modReal,
      NormalForm.pumpRe, cexA1c, cexA0', slowFlowMatrix, Real.cos_two_mul, Matrix.mul_apply,
      fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two, cexFr0, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]
  · linear_combination (((-1 : ℝ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((4 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((-2 : ℝ))) * Real.sin_sq_add_cos_sq s
  · ring
  · ring

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem fr1_eq (b d : ℝ) {R : ℕ → ℝ → Matrix X₂ X₂ ℝ}
    (hR : R 0 = cexS b d 0) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 1 s (Sum.inl i)
      (Sum.inl j) = cexFr1 b d s i j := by
  have hc : BlockAveraging.clampT (2 * Real.pi / 2) s = s :=
    BlockAveraging.clampT_of_mem (by rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact hs)
  have h2 : 2 * s / 2 = s := by ring
  simp only [physSeries, RemainderSecond.frameConj, hc, hR]
  fin_cases i <;> fin_cases j <;>
    simp [BlockAveraging.Psi, BlockAveraging.PsiInv, h2, Transform.rot, cexS, cexYk,
      Finset.sum_range_succ, cexY1, cexY2, Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_two, cexFr1, -Real.sin_sq_add_cos_sq, -Real.cos_sq_add_sin_sq]
  · linear_combination (((-32 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((8 : ℝ) *
      d) * (Real.cos s ^ (1 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((8 / 3 : ℝ)) * (Real.cos s ^ (2 : ℕ))) *
      Real.sin_sq_add_cos_sq s
  · linear_combination (((16 : ℝ) * d) * (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-12 : ℝ)
      * b + (-32 : ℝ) * d + (-8 / 15 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((-8 / 3 : ℝ)) * (Real.cos s ^
      (1 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((12 : ℝ) * b + (24 : ℝ) * d + (8 / 15 : ℝ)) * (Real.cos s ^
      (2 : ℕ)) + ((-3 : ℝ) * b + (14 / 15 : ℝ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-32 : ℝ) * d) * (Real.cos s ^ (4 : ℕ)) + ((8 : ℝ) * d) * (Real.cos s ^ (2
      : ℕ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((16 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-8 / 3 :
      ℝ)) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem fr2_eq (b d : ℝ) {R : ℕ → ℝ → Matrix X₂ X₂ ℝ}
    (hR : R 1 = cexS b d 1) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 2 s (Sum.inl i)
      (Sum.inl j) = cexFr2 b d s i j := by
  have hc : BlockAveraging.clampT (2 * Real.pi / 2) s = s :=
    BlockAveraging.clampT_of_mem (by rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact hs)
  have h2 : 2 * s / 2 = s := by ring
  simp only [physSeries, RemainderSecond.frameConj, hc, hR]
  fin_cases i <;> fin_cases j <;>
    simp [BlockAveraging.Psi, BlockAveraging.PsiInv, h2, Transform.rot, cexS, cexYk,
      Finset.sum_range_succ, cexY1, cexY2, cexY3, Matrix.mul_apply, fromBlocks,
      Fintype.sum_sum_type, Fin.sum_univ_two, cexFr2, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]
  · linear_combination (((224 / 15 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((32
      / 3 : ℝ) * d) * (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-32 / 3 : ℝ) * d) *
      (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-16 : ℝ) * b + (-128 / 3 : ℝ) * d + (-64 /
      75 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((-8 / 3 : ℝ) * d) * (Real.cos s ^ (1 : ℕ) * Real.sin s ^
      (1 : ℕ)) + ((8 : ℝ) * b + (32 : ℝ) * d + (32 / 75 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((-8 / 3 :
      ℝ) * d)) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-128 / 15 : ℝ) * d) * (Real.cos s ^ (4 : ℕ) * Real.sin s ^ (2 : ℕ)) +
      ((128 / 35 : ℝ) * b + (352 / 21 : ℝ) * d + (32 / 525 : ℝ)) * (Real.cos s ^ (6 : ℕ)) + ((64 /
      15 : ℝ) * d) * (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((16 : ℝ) * b + (32 : ℝ) * d +
      (64 / 75 : ℝ)) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-192 / 35 : ℝ) * b + (-768
      / 35 : ℝ) * d + (-16 / 175 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((-8 : ℝ) * b + (-32 / 3 : ℝ) * d
      + (-32 / 75 : ℝ)) * (Real.cos s ^ (1 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-96 / 35 : ℝ) * b + (136
      / 105 : ℝ) * d + (-1592 / 525 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((16 / 7 : ℝ) * b + (64 / 105 :
      ℝ) * d + (268 / 175 : ℝ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((224 / 15 : ℝ) * d) * (Real.cos s ^ (6 : ℕ)) + ((32 / 3 : ℝ) * d) *
      (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-32 / 3 : ℝ) * d) * (Real.cos s ^ (4 : ℕ)) +
      ((-8 / 3 : ℝ) * d) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-128 / 15 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((64
      / 15 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((16 : ℝ) * b + (32 : ℝ) * d
      + (64 / 75 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((-8 : ℝ) * b + (-32 / 3 : ℝ) * d + (-32 / 75 :
      ℝ)) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem fr3_eq (b d : ℝ) {R : ℕ → ℝ → Matrix X₂ X₂ ℝ}
    (hR : R 2 = cexS b d 2) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 3 s (Sum.inl i)
      (Sum.inl j) = cexFr3 b d s i j := by
  have hc : BlockAveraging.clampT (2 * Real.pi / 2) s = s :=
    BlockAveraging.clampT_of_mem (by rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact hs)
  have h2 : 2 * s / 2 = s := by ring
  simp only [physSeries, RemainderSecond.frameConj, hc, hR]
  fin_cases i <;> fin_cases j <;>
    simp [BlockAveraging.Psi, BlockAveraging.PsiInv, h2, Transform.rot, cexS, cexYk,
      Finset.sum_range_succ, cexY1, cexY2, cexY3, cexY4, Matrix.mul_apply, fromBlocks,
      Fintype.sum_sum_type, Fin.sum_univ_two, cexFr3, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]
  · linear_combination (((-128 / 7 : ℝ) * b * d + (-512 / 7 : ℝ) * d ^ (2 : ℕ) + (-2176 / 525 : ℝ) *
      d) * (Real.cos s ^ (7 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-1408 / 225 : ℝ) * d) * (Real.cos s ^
      (4 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((768 / 35 : ℝ) * b * d + (3072 / 35 : ℝ) * d ^ (2 : ℕ) +
      (7744 / 1575 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((30304 / 3675 : ℝ) *
      b + (83392 / 2205 : ℝ) * d + (8192 / 55125 : ℝ)) * (Real.cos s ^ (6 : ℕ)) + ((704 / 225 : ℝ) *
      d) * (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-160 / 7 : ℝ) * b * d + (-128 / 21 : ℝ)
      * d ^ (2 : ℕ) + (16 / 3 : ℝ) * b + (87712 / 1575 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin
      s ^ (1 : ℕ)) + ((-30304 / 3675 : ℝ) * b + (-496928 / 11025 : ℝ) * d + (-8192 / 55125 : ℝ)) *
      (Real.cos s ^ (4 : ℕ)) + ((32 / 7 : ℝ) * b * d + (-64 / 21 : ℝ) * d ^ (2 : ℕ) + (-8528 / 525 :
      ℝ) * d) * (Real.cos s ^ (1 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-1144 / 1225 : ℝ) * b + (17008 /
      2205 : ℝ) * d + (-473632 / 165375 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((184 / 225 : ℝ) * d)) *
      Real.sin_sq_add_cos_sq s
  · linear_combination (((384 / 35 : ℝ) * b * d + (1536 / 35 : ℝ) * d ^ (2 : ℕ) + (4096 / 1575 : ℝ)
      * d) * (Real.cos s ^ (6 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-96 / 35 : ℝ) * b ^ (2 : ℕ) + (-1024
      / 35 : ℝ) * b * d + (-512 / 7 : ℝ) * d ^ (2 : ℕ) + (-2608 / 3675 : ℝ) * b + (-163328 / 33075 :
      ℝ) * d + (-608 / 99225 : ℝ)) * (Real.cos s ^ (8 : ℕ)) + ((-384 / 35 : ℝ) * b * d + (-1536 / 35
      : ℝ) * d ^ (2 : ℕ) + (-4096 / 1575 : ℝ) * d) * (Real.cos s ^ (4 : ℕ) * Real.sin s ^ (2 : ℕ)) +
      ((-30304 / 3675 : ℝ) * b + (-36224 / 1225 : ℝ) * d + (-8192 / 55125 : ℝ)) * (Real.cos s ^ (5 :
      ℕ) * Real.sin s ^ (1 : ℕ)) + ((192 / 35 : ℝ) * b ^ (2 : ℕ) + (384 / 7 : ℝ) * b * d + (4608 /
      35 : ℝ) * d ^ (2 : ℕ) + (5216 / 3675 : ℝ) * b + (60224 / 6615 : ℝ) * d + (1216 / 99225 : ℝ)) *
      (Real.cos s ^ (6 : ℕ)) + ((352 / 35 : ℝ) * b * d + (-256 / 105 : ℝ) * d ^ (2 : ℕ) + (-16 / 3 :
      ℝ) * b + (-7552 / 315 : ℝ) * d) * (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((30304 /
      3675 : ℝ) * b + (58304 / 2205 : ℝ) * d + (8192 / 55125 : ℝ)) * (Real.cos s ^ (3 : ℕ) *
      Real.sin s ^ (1 : ℕ)) + ((-48 / 5 : ℝ) * b ^ (2 : ℕ) + (-1408 / 35 : ℝ) * b * d + (-5248 / 105
      : ℝ) * d ^ (2 : ℕ) + (88552 / 3675 : ℝ) * b + (401344 / 6615 : ℝ) * d + (649552 / 496125 : ℝ))
      * (Real.cos s ^ (4 : ℕ)) + ((1144 / 1225 : ℝ) * b + (-23104 / 11025 : ℝ) * d + (473632 /
      165375 : ℝ)) * (Real.cos s ^ (1 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((48 / 7 : ℝ) * b ^ (2 : ℕ) +
      (352 / 35 : ℝ) * b * d + (-192 / 35 : ℝ) * d ^ (2 : ℕ) + (-18232 / 735 : ℝ) * b + (-1607248 /
      33075 : ℝ) * d + (-652592 / 496125 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((-54 / 35 : ℝ) * b ^ (2 :
      ℕ) + (64 / 35 : ℝ) * b * d + (747 / 245 : ℝ) * b + (102128 / 33075 : ℝ) * d + (-209966 /
      496125 : ℝ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-128 / 7 : ℝ) * b * d + (-512 / 7 : ℝ) * d ^ (2 : ℕ) + (-2176 / 525 : ℝ) *
      d) * (Real.cos s ^ (8 : ℕ)) + ((-1408 / 225 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^
      (1 : ℕ)) + ((768 / 35 : ℝ) * b * d + (3072 / 35 : ℝ) * d ^ (2 : ℕ) + (7744 / 1575 : ℝ) * d) *
      (Real.cos s ^ (6 : ℕ)) + ((704 / 225 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ))
      + ((-160 / 7 : ℝ) * b * d + (-128 / 21 : ℝ) * d ^ (2 : ℕ) + (16 / 3 : ℝ) * b + (87712 / 1575 :
      ℝ) * d) * (Real.cos s ^ (4 : ℕ)) + ((32 / 7 : ℝ) * b * d + (-64 / 21 : ℝ) * d ^ (2 : ℕ) +
      (-8528 / 525 : ℝ) * d) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((384 / 35 : ℝ) * b * d + (1536 / 35 : ℝ) * d ^ (2 : ℕ) + (4096 / 1575 : ℝ)
      * d) * (Real.cos s ^ (7 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-384 / 35 : ℝ) * b * d + (-1536 / 35
      : ℝ) * d ^ (2 : ℕ) + (-4096 / 1575 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) +
      ((-30304 / 3675 : ℝ) * b + (-36224 / 1225 : ℝ) * d + (-8192 / 55125 : ℝ)) * (Real.cos s ^ (6 :
      ℕ)) + ((352 / 35 : ℝ) * b * d + (-256 / 105 : ℝ) * d ^ (2 : ℕ) + (-16 / 3 : ℝ) * b + (-7552 /
      315 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((30304 / 3675 : ℝ) * b +
      (58304 / 2205 : ℝ) * d + (8192 / 55125 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((1144 / 1225 : ℝ) * b
      + (-23104 / 11025 : ℝ) * d + (473632 / 165375 : ℝ)) * (Real.cos s ^ (2 : ℕ))) *
      Real.sin_sq_add_cos_sq s

set_option maxHeartbeats 4000000 in
@[tmio T, powerlib_foundation] private theorem fr4_eq (b d : ℝ) {R : ℕ → ℝ → Matrix X₂ X₂ ℝ}
    (hR : R 3 = cexS b d 3) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 4 s (Sum.inl i)
      (Sum.inl j) = cexFr4 b d s i j := by
  have hc : BlockAveraging.clampT (2 * Real.pi / 2) s = s :=
    BlockAveraging.clampT_of_mem (by rw [show 2 * Real.pi / 2 = Real.pi by ring]; exact hs)
  have h2 : 2 * s / 2 = s := by ring
  simp only [physSeries, RemainderSecond.frameConj, hc, hR]
  fin_cases i <;> fin_cases j <;>
    simp [BlockAveraging.Psi, BlockAveraging.PsiInv, h2, Transform.rot, cexS, cexYk,
      Finset.sum_range_succ, cexY1, cexY2, cexY3, cexY4, cexY5, Matrix.mul_apply, fromBlocks,
      Fintype.sum_sum_type, Fin.sum_univ_two, cexFr4, -Real.sin_sq_add_cos_sq,
      -Real.cos_sq_add_sin_sq]
  · linear_combination (((40192 / 3675 : ℝ) * b * d + (1912832 / 33075 : ℝ) * d ^ (2 : ℕ) + (432256
      / 496125 : ℝ) * d) * (Real.cos s ^ (9 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((9344 / 1225 : ℝ) * b *
      d + (37376 / 1225 : ℝ) * d ^ (2 : ℕ) + (36608 / 18375 : ℝ) * d) * (Real.cos s ^ (6 : ℕ) *
      Real.sin s ^ (2 : ℕ)) + ((-67328 / 3675 : ℝ) * b * d + (-3212288 / 33075 : ℝ) * d ^ (2 : ℕ) +
      (-719104 / 496125 : ℝ) * d) * (Real.cos s ^ (7 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-9536 / 1225 :
      ℝ) * b ^ (2 : ℕ) + (-305152 / 3675 : ℝ) * b * d + (-152576 / 735 : ℝ) * d ^ (2 : ℕ) +
      (-2564224 / 1157625 : ℝ) * b + (-160945664 / 10418625 : ℝ) * d + (-625664 / 31255875 : ℝ)) *
      (Real.cos s ^ (8 : ℕ)) + ((-9344 / 1225 : ℝ) * b * d + (-37376 / 1225 : ℝ) * d ^ (2 : ℕ) +
      (-36608 / 18375 : ℝ) * d) * (Real.cos s ^ (4 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-4096 / 3675 :
      ℝ) * b * d + (2048 / 6615 : ℝ) * d ^ (2 : ℕ) + (-256 / 75 : ℝ) * b + (-5413952 / 99225 : ℝ) *
      d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((14304 / 1225 : ℝ) * b ^ (2 : ℕ) +
      (495872 / 3675 : ℝ) * b * d + (1296896 / 3675 : ℝ) * d ^ (2 : ℕ) + (1282112 / 385875 : ℝ) * b
      + (88891648 / 3472875 : ℝ) * d + (312832 / 10418625 : ℝ)) * (Real.cos s ^ (6 : ℕ)) + ((11552 /
      1225 : ℝ) * b * d + (-18176 / 3675 : ℝ) * d ^ (2 : ℕ) + (-3194176 / 165375 : ℝ) * d) *
      (Real.cos s ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((7744 / 1225 : ℝ) * b * d + (314624 / 11025 :
      ℝ) * d ^ (2 : ℕ) + (128 / 75 : ℝ) * b + (6843712 / 165375 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) *
      Real.sin s ^ (1 : ℕ)) + ((-20976 / 1225 : ℝ) * b ^ (2 : ℕ) + (-99488 / 1225 : ℝ) * b * d +
      (-500608 / 3675 : ℝ) * d ^ (2 : ℕ) + (34769696 / 1157625 : ℝ) * b + (147322688 / 2083725 : ℝ)
      * d + (267253376 / 156279375 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((2192 / 1225 : ℝ) * b * d +
      (-258304 / 33075 : ℝ) * d ^ (2 : ℕ) + (-30872 / 496125 : ℝ) * d) * (Real.cos s ^ (1 : ℕ) *
      Real.sin s ^ (1 : ℕ)) + ((8104 / 1225 : ℝ) * b ^ (2 : ℕ) + (18688 / 735 : ℝ) * b * d + (-2176
      / 525 : ℝ) * d ^ (2 : ℕ) + (-18025904 / 1157625 : ℝ) * b + (-629184256 / 10418625 : ℝ) * d +
      (-134408768 / 156279375 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((-8104 / 3675 : ℝ) * b * d + (6784 /
      3675 : ℝ) * d ^ (2 : ℕ) + (168848 / 33075 : ℝ) * d)) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-8704 / 1225 : ℝ) * b * d + (-1226752 / 33075 : ℝ) * d ^ (2 : ℕ) +
      (-290816 / 496125 : ℝ) * d) * (Real.cos s ^ (8 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((48704 / 40425
      : ℝ) * b ^ (2 : ℕ) + (2170624 / 121275 : ℝ) * b * d + (21793792 / 363825 : ℝ) * d ^ (2 : ℕ) +
      (198784 / 1819125 : ℝ) * b + (17584768 / 16372125 : ℝ) * d + (28288 / 49116375 : ℝ)) *
      (Real.cos s ^ (10 : ℕ)) + ((13056 / 1225 : ℝ) * b * d + (613376 / 11025 : ℝ) * d ^ (2 : ℕ) +
      (145408 / 165375 : ℝ) * d) * (Real.cos s ^ (6 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((9536 / 1225 :
      ℝ) * b ^ (2 : ℕ) + (85632 / 1225 : ℝ) * b * d + (27136 / 175 : ℝ) * d ^ (2 : ℕ) + (2564224 /
      1157625 : ℝ) * b + (131189504 / 10418625 : ℝ) * d + (625664 / 31255875 : ℝ)) * (Real.cos s ^
      (7 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-24352 / 8085 : ℝ) * b ^ (2 : ℕ) + (-1038848 / 24255 : ℝ)
      * b * d + (-1126912 / 8085 : ℝ) * d ^ (2 : ℕ) + (-99392 / 363825 : ℝ) * b + (-1189376 / 467775
      : ℝ) * d + (-14144 / 9823275 : ℝ)) * (Real.cos s ^ (8 : ℕ)) + ((2944 / 3675 : ℝ) * b * d +
      (77312 / 33075 : ℝ) * d ^ (2 : ℕ) + (256 / 75 : ℝ) * b + (13505536 / 496125 : ℝ) * d) *
      (Real.cos s ^ (4 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((-14304 / 1225 : ℝ) * b ^ (2 : ℕ) + (-123776
      / 1225 : ℝ) * b * d + (-53248 / 245 : ℝ) * d ^ (2 : ℕ) + (-1282112 / 385875 : ℝ) * b +
      (-62135296 / 3472875 : ℝ) * d + (-312832 / 10418625 : ℝ)) * (Real.cos s ^ (5 : ℕ) * Real.sin s
      ^ (1 : ℕ)) + ((1888 / 5775 : ℝ) * b ^ (2 : ℕ) + (1631104 / 121275 : ℝ) * b * d + (21297152 /
      363825 : ℝ) * d ^ (2 : ℕ) + (-66163136 / 4244625 : ℝ) * b + (-321570112 / 4584195 : ℝ) * d +
      (-495374144 / 1719073125 : ℝ)) * (Real.cos s ^ (6 : ℕ)) + ((-320 / 147 : ℝ) * b * d + (-345344
      / 33075 : ℝ) * d ^ (2 : ℕ) + (-128 / 75 : ℝ) * b + (-6825472 / 496125 : ℝ) * d) * (Real.cos s
      ^ (2 : ℕ) * Real.sin s ^ (2 : ℕ)) + ((20976 / 1225 : ℝ) * b ^ (2 : ℕ) + (59232 / 1225 : ℝ) * b
      * d + (58112 / 1225 : ℝ) * d ^ (2 : ℕ) + (-34769696 / 1157625 : ℝ) * b + (-572333632 /
      10418625 : ℝ) * d + (-267253376 / 156279375 : ℝ)) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 :
      ℕ)) + ((101936 / 40425 : ℝ) * b ^ (2 : ℕ) + (2263936 / 121275 : ℝ) * b * d + (1671424 / 51975
      : ℝ) * d ^ (2 : ℕ) + (301212832 / 12733875 : ℝ) * b + (10750935808 / 114604875 : ℝ) * d +
      (745536416 / 1719073125 : ℝ)) * (Real.cos s ^ (4 : ℕ)) + ((-8104 / 1225 : ℝ) * b ^ (2 : ℕ) +
      (-4768 / 1225 : ℝ) * b * d + (18176 / 3675 : ℝ) * d ^ (2 : ℕ) + (18025904 / 1157625 : ℝ) * b +
      (213158464 / 10418625 : ℝ) * d + (134408768 / 156279375 : ℝ)) * (Real.cos s ^ (1 : ℕ) *
      Real.sin s ^ (1 : ℕ)) + ((147572 / 40425 : ℝ) * b ^ (2 : ℕ) + (-327568 / 24255 : ℝ) * b * d +
      (-2182144 / 121275 : ℝ) * d ^ (2 : ℕ) + (-26757512 / 12733875 : ℝ) * b + (-97473512 / 4584195
      : ℝ) * d + (5973290744 / 1719073125 : ℝ)) * (Real.cos s ^ (2 : ℕ)) + ((-94834 / 40425 : ℝ) * b
      ^ (2 : ℕ) + (163904 / 40425 : ℝ) * b * d + (-62464 / 121275 : ℝ) * d ^ (2 : ℕ) + (-7387868 /
      2546775 : ℝ) * b + (-56836448 / 114604875 : ℝ) * d + (-3110983948 / 1719073125 : ℝ))) *
      Real.sin_sq_add_cos_sq s
  · linear_combination (((40192 / 3675 : ℝ) * b * d + (1912832 / 33075 : ℝ) * d ^ (2 : ℕ) + (432256
      / 496125 : ℝ) * d) * (Real.cos s ^ (10 : ℕ)) + ((9344 / 1225 : ℝ) * b * d + (37376 / 1225 : ℝ)
      * d ^ (2 : ℕ) + (36608 / 18375 : ℝ) * d) * (Real.cos s ^ (7 : ℕ) * Real.sin s ^ (1 : ℕ)) +
      ((-67328 / 3675 : ℝ) * b * d + (-3212288 / 33075 : ℝ) * d ^ (2 : ℕ) + (-719104 / 496125 : ℝ) *
      d) * (Real.cos s ^ (8 : ℕ)) + ((-9344 / 1225 : ℝ) * b * d + (-37376 / 1225 : ℝ) * d ^ (2 : ℕ)
      + (-36608 / 18375 : ℝ) * d) * (Real.cos s ^ (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-4096 / 3675 :
      ℝ) * b * d + (2048 / 6615 : ℝ) * d ^ (2 : ℕ) + (-256 / 75 : ℝ) * b + (-5413952 / 99225 : ℝ) *
      d) * (Real.cos s ^ (6 : ℕ)) + ((11552 / 1225 : ℝ) * b * d + (-18176 / 3675 : ℝ) * d ^ (2 : ℕ)
      + (-3194176 / 165375 : ℝ) * d) * (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((7744 / 1225
      : ℝ) * b * d + (314624 / 11025 : ℝ) * d ^ (2 : ℕ) + (128 / 75 : ℝ) * b + (6843712 / 165375 :
      ℝ) * d) * (Real.cos s ^ (4 : ℕ)) + ((2192 / 1225 : ℝ) * b * d + (-258304 / 33075 : ℝ) * d ^ (2
      : ℕ) + (-30872 / 496125 : ℝ) * d) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s
  · linear_combination (((-8704 / 1225 : ℝ) * b * d + (-1226752 / 33075 : ℝ) * d ^ (2 : ℕ) +
      (-290816 / 496125 : ℝ) * d) * (Real.cos s ^ (9 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((13056 / 1225 :
      ℝ) * b * d + (613376 / 11025 : ℝ) * d ^ (2 : ℕ) + (145408 / 165375 : ℝ) * d) * (Real.cos s ^
      (7 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((9536 / 1225 : ℝ) * b ^ (2 : ℕ) + (85632 / 1225 : ℝ) * b *
      d + (27136 / 175 : ℝ) * d ^ (2 : ℕ) + (2564224 / 1157625 : ℝ) * b + (131189504 / 10418625 : ℝ)
      * d + (625664 / 31255875 : ℝ)) * (Real.cos s ^ (8 : ℕ)) + ((2944 / 3675 : ℝ) * b * d + (77312
      / 33075 : ℝ) * d ^ (2 : ℕ) + (256 / 75 : ℝ) * b + (13505536 / 496125 : ℝ) * d) * (Real.cos s ^
      (5 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((-14304 / 1225 : ℝ) * b ^ (2 : ℕ) + (-123776 / 1225 : ℝ) *
      b * d + (-53248 / 245 : ℝ) * d ^ (2 : ℕ) + (-1282112 / 385875 : ℝ) * b + (-62135296 / 3472875
      : ℝ) * d + (-312832 / 10418625 : ℝ)) * (Real.cos s ^ (6 : ℕ)) + ((-320 / 147 : ℝ) * b * d +
      (-345344 / 33075 : ℝ) * d ^ (2 : ℕ) + (-128 / 75 : ℝ) * b + (-6825472 / 496125 : ℝ) * d) *
      (Real.cos s ^ (3 : ℕ) * Real.sin s ^ (1 : ℕ)) + ((20976 / 1225 : ℝ) * b ^ (2 : ℕ) + (59232 /
      1225 : ℝ) * b * d + (58112 / 1225 : ℝ) * d ^ (2 : ℕ) + (-34769696 / 1157625 : ℝ) * b +
      (-572333632 / 10418625 : ℝ) * d + (-267253376 / 156279375 : ℝ)) * (Real.cos s ^ (4 : ℕ)) +
      ((-8104 / 1225 : ℝ) * b ^ (2 : ℕ) + (-4768 / 1225 : ℝ) * b * d + (18176 / 3675 : ℝ) * d ^ (2 :
      ℕ) + (18025904 / 1157625 : ℝ) * b + (213158464 / 10418625 : ℝ) * d + (134408768 / 156279375 :
      ℝ)) * (Real.cos s ^ (2 : ℕ))) * Real.sin_sq_add_cos_sq s
/-- The first four steps of the recursion `CriticalBranch.kappaCoeff`. -/
@[tmio T, powerlib_foundation] theorem kappa_low (τ δ : ℕ → ℝ) :
    kappaCoeff τ δ 1 = δ 1 / τ 0 ∧
    kappaCoeff τ δ 2 = (δ 2 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 1 -
      τ 1 * kappaCoeff τ δ 1)) / τ 0 ∧
    kappaCoeff τ δ 3 = (δ 3 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 2))) / τ 0 ∧
    kappaCoeff τ δ 4 = (δ 4 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 3 - τ 3 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 2) +
      (kappaCoeff τ δ 3 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 3))) / τ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kappaCoeff] <;> simp [Fin.sum_univ_succ, add_assoc] <;> ring

/-- The frame coefficients of the family on `[0, π]`: `Fₖ = cexFrk`, `k ≤ 4`, on the critical
block, once `R₀, …, R₃` are known (`cexS`). -/
@[tmio T, powerlib_foundation] theorem cex_frame_low (b d : ℝ) {R : ℕ → ℝ → Matrix X₂ X₂ ℝ}
    (hR : ∀ n ≤ 3, R n = cexS b d n) {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (i j : Fin 2) :
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 0 s (Sum.inl i)
        (Sum.inl j) = cexFr0 s i j ∧
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 1 s (Sum.inl i)
        (Sum.inl j) = cexFr1 b d s i j ∧
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 2 s (Sum.inl i)
        (Sum.inl j) = cexFr2 b d s i j ∧
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 3 s (Sum.inl i)
        (Sum.inl j) = cexFr3 b d s i j ∧
    physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R 4 s (Sum.inl i)
        (Sum.inl j) = cexFr4 b d s i j :=
  ⟨fr0_eq R hs i j, fr1_eq b d (hR 0 (by norm_num)) hs i j, fr2_eq b d (hR 1 (by norm_num)) hs i j,
    fr3_eq b d (hR 2 (by norm_num)) hs i j, fr4_eq b d (hR 3 (by norm_num)) hs i j⟩

set_option maxHeartbeats 8000000 in
/-- The Picard coefficients of the family on `[0, π]`: `Zₙ = cexWn`, `n ≤ 5`, on the critical
block, once `R₀, …, R₃` are known (`cexS`). -/
@[tmio T, powerlib_foundation] theorem picard_all (b d : ℝ)
    {R : ℕ → ℝ → Matrix X₂ X₂ ℝ} (hRc : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) (hR : ∀ n ≤ 3, R n = cexS b d n) {t : ℝ}
    (ht : t ∈ Icc 0 Real.pi) (i j : Fin 2) :
    seriesCoeff (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) 1
        t (Sum.inl i) (Sum.inl j) = cexW1 t i j ∧
    seriesCoeff (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) 2
        t (Sum.inl i) (Sum.inl j) = cexW2 b d t i j ∧
    seriesCoeff (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) 3
        t (Sum.inl i) (Sum.inl j) = cexW3 b d t i j ∧
    seriesCoeff (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) 4
        t (Sum.inl i) (Sum.inl j) = cexW4 b d t i j ∧
    seriesCoeff (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) 5
        t (Sum.inl i) (Sum.inl j) = cexW5 b d t i j := by
  set F := physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R
    with hFdef
  have hF : ∀ n, Continuous (F n) := (SeriesAllOrders.physSeries_regular (by norm_num) 1 1
    (0 : Matrix Empty Empty ℝ) cexA0' cexA1c hRc hr hRb).1
  have hF0 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2, F 0 s (Sum.inl i) (Sum.inl j) = cexFr0 s i j :=
    fun s hs i j => fr0_eq R hs i j
  have hF1 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      F 1 s (Sum.inl i) (Sum.inl j) = cexFr1 b d s i j :=
    fun s hs i j => fr1_eq b d (hR 0 (by norm_num)) hs i j
  have hF2 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      F 2 s (Sum.inl i) (Sum.inl j) = cexFr2 b d s i j :=
    fun s hs i j => fr2_eq b d (hR 1 (by norm_num)) hs i j
  have hF3 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      F 3 s (Sum.inl i) (Sum.inl j) = cexFr3 b d s i j :=
    fun s hs i j => fr3_eq b d (hR 2 (by norm_num)) hs i j
  have hF4 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      F 4 s (Sum.inl i) (Sum.inl j) = cexFr4 b d s i j :=
    fun s hs i j => fr4_eq b d (hR 3 (by norm_num)) hs i j
  have hD : ∀ n s (i j : Fin 2), seriesDeriv F (n + 1) s (Sum.inl i) (Sum.inl j) =
      ∑ k : Fin (n + 1), ∑ l : Fin 2,
        F k s (Sum.inl i) (Sum.inl l) * seriesCoeff F (n - k) s (Sum.inl l) (Sum.inl j) :=
    fun n s i j => by
      simp [SeriesAllOrders.seriesDeriv, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  have hz := cex_picard_zero b d
  have z1 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      seriesCoeff F 1 s (Sum.inl i) (Sum.inl j) = cexW1 s i j := fun s hs i j =>
    picard_entry hF 0 (Sum.inl i) (Sum.inl j) (g := fun t => cexW1 t i j)
      (fun s => (cex_picard_deriv b d i j s).1) (by simp [hz.1]) (fun s hs => by
        rw [hD]
        fin_cases i <;> fin_cases j <;>
          simp [hF0 s hs, SeriesAllOrders.seriesCoeff_zero, Matrix.one_apply]) s hs
  have z2 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      seriesCoeff F 2 s (Sum.inl i) (Sum.inl j) = cexW2 b d s i j := fun s hs i j =>
    picard_entry hF 1 (Sum.inl i) (Sum.inl j) (g := fun t => cexW2 b d t i j)
      (fun s => (cex_picard_deriv b d i j s).2.1) (by simp [hz.2.1]) (fun s hs => by
        rw [hD]
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_succ, hF0 s hs, hF1 s hs, z1 s hs, SeriesAllOrders.seriesCoeff_zero,
            Matrix.mul_apply]) s hs
  have z3 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      seriesCoeff F 3 s (Sum.inl i) (Sum.inl j) = cexW3 b d s i j := fun s hs i j =>
    picard_entry hF 2 (Sum.inl i) (Sum.inl j) (g := fun t => cexW3 b d t i j)
      (fun s => (cex_picard_deriv b d i j s).2.2.1) (by simp [hz.2.2.1]) (fun s hs => by
        rw [hD]
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_succ, hF0 s hs, hF1 s hs, hF2 s hs, z1 s hs, z2 s hs,
            SeriesAllOrders.seriesCoeff_zero, Matrix.mul_apply] <;> ring) s hs
  have z4 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      seriesCoeff F 4 s (Sum.inl i) (Sum.inl j) = cexW4 b d s i j := fun s hs i j =>
    picard_entry hF 3 (Sum.inl i) (Sum.inl j) (g := fun t => cexW4 b d t i j)
      (fun s => (cex_picard_deriv b d i j s).2.2.2.1) (by simp [hz.2.2.2.1]) (fun s hs => by
        rw [hD]
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_succ, hF0 s hs, hF1 s hs, hF2 s hs, hF3 s hs, z1 s hs, z2 s hs,
            z3 s hs, SeriesAllOrders.seriesCoeff_zero, Matrix.mul_apply] <;>
          ring) s hs
  have z5 : ∀ s ∈ Icc 0 Real.pi, ∀ i j : Fin 2,
      seriesCoeff F 5 s (Sum.inl i) (Sum.inl j) = cexW5 b d s i j := fun s hs i j =>
    picard_entry hF 4 (Sum.inl i) (Sum.inl j) (g := fun t => cexW5 b d t i j)
      (fun s => (cex_picard_deriv b d i j s).2.2.2.2) (by simp [hz.2.2.2.2]) (fun s hs => by
        rw [hD]
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_succ, hF0 s hs, hF1 s hs, hF2 s hs, hF3 s hs, hF4 s hs, z1 s hs,
            z2 s hs, z3 s hs, z4 s hs, SeriesAllOrders.seriesCoeff_zero, Matrix.mul_apply] <;>
          ring) s hs
  exact ⟨z1 t ht i j, z2 t ht i j, z3 t ht i j, z4 t ht i j, z5 t ht i j⟩

set_option maxHeartbeats 8000000 in
/-- **`κ₄` of the two-state family in closed form.** For every `(b, d)` and every geometrically
bounded continuous coefficient series `R` of the variational matrix along the small forced orbits
(as in `TwoStateConicAllOrders.two_state_family_all_orders`),
`κ₄ = π Q(b, d)/4644864000` (`Q = cexQ4 b d`): the coefficients `R₀, …, R₃` are
`TwoStateJacobianSixth.cexS` (`TwoStateJacobianSixth.two_state_jacobian_coeffs`), the Picard
coefficients `Z₁, …, Z₅` of the frame monodromy are `cexW1`, …, `cexW5` on `[0, π]`, and the
recursion of `CriticalBranch.kappaCoeff` on `Zₘ₊₁(π)` (`TwoStatePicardFifth.cex_picard_pi`) gives
`κ₄`. -/
@[tmio T, powerlib_foundation] theorem two_state_kappa_four_closed (b d : ℝ)
    {R : ℕ → ℝ → Matrix X₂ X₂ ℝ} (hRc : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
      (∀ t, ‖y t‖ ≤ c * |ε|) →
      (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
        ε • (cexA0' *ᵥ y t)) t) →
      ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
        physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c
          (fun ε t => ∑' n, ε ^ n • R n t) 2 ε t) :
    cexKappa R 4 = Real.pi * cexQ4 b d / 4644864000 := by
  have hR := two_state_jacobian_coeffs b d hr hRb hRJ
  have hπ : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hZ := fun i j => picard_all b d hRc hr hRb (fun n hn => hR n (by omega)) hπ i j
  obtain ⟨v1, v2, v3, v4, v5⟩ := cex_picard_pi b d
  set φ := seriesFrameCoeff
    (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) Real.pi
    (expS (0 : Matrix Empty Empty ℝ) Real.pi) with hφ
  have e : ∀ (m : ℕ) (W : Matrix (Fin 2) (Fin 2) ℝ), (∀ i j : Fin 2, seriesCoeff
      (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R) (m + 1)
        Real.pi (Sum.inl i) (Sum.inl j) = W i j) → effCoeff φ m = W := fun m W h => by
    rw [hφ, eff_empty]; ext i j; exact h i j
  have f0 := e 0 _ fun i j => (hZ i j).1
  have f1 := e 1 _ fun i j => (hZ i j).2.1
  have f2 := e 2 _ fun i j => (hZ i j).2.2.1
  have f3 := e 3 _ fun i j => (hZ i j).2.2.2.1
  have f4 := e 4 _ fun i j => (hZ i j).2.2.2.2
  rw [v1] at f0
  rw [v2] at f1
  rw [v3] at f2
  rw [v4] at f3
  rw [v5] at f4
  have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [cexKappa, seriesKappa, ← hφ]
  set τ : ℕ → ℝ := fun k => (effCoeff φ k).trace with hτ
  set δ := detCoeff (effCoeff φ) with hδ
  obtain ⟨k1, k2, k3, k4⟩ := kappa_low τ δ
  have hτ0 : τ 0 = -Real.pi := by
    simp [hτ, f0, Matrix.trace_fin_two]
    ring
  rw [k4, k3, k2, k1, hτ0]
  simp only [hτ, hδ, detCoeff, Finset.sum_range_succ, Finset.sum_range_zero, f1, f2, f3, f4, f0]
  simp [Matrix.trace_fin_two, cexQ4]
  field_simp
  ring

/-- **The conic `Δ₃ = 0` decided at fourth order.** On the conic `cexDelta3 b d = 0` the sign of
`Q(b, d) = cexQ4 b d` decides the small forced `π`-periodic orbits: `κ₀ = ⋯ = κ₃ = 0`
(`TwoStateConicAllOrders.two_state_conic_all_orders`, `TwoStateReversible.two_state_reversible`)
and `κ₄ = π Q/4644864000` (`two_state_kappa_four_closed`), so `Q < 0` gives locally exponentially
stable orbits and `Q > 0` unstable ones, for all sufficiently small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem two_state_conic_kappa_four_sign {b d : ℝ}
    (h : cexDelta3 b d = 0) :
    ∃ c, 0 ≤ c ∧
      (cexQ4 b d < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
            ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
          ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
            IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ v)) (Ici s) →
            ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
              ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
      (0 < cexQ4 b d →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
            ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
          ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
            IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ v)) (Icc s t) ∧
            ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, -, k1, -, c, hc, hverd, -⟩ :=
    two_state_conic_all_orders h
  have h3 := (TwoStateReversible.two_state_reversible b d hRc hr hRb hRJ).1
  have k3 : cexKappa R 3 = 0 := by rw [k1] at h3; linarith
  have k4 := two_state_kappa_four_closed b d hRc hr hRb hRJ
  obtain ⟨hs, hu⟩ := hverd 4 (by norm_num) fun j hj3 hj4 => by
    obtain rfl : j = 3 := by omega
    exact k3
  refine ⟨c, hc, fun hQ => hs ?_, fun hQ => hu ?_⟩
  · rw [k4]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hQ) (by norm_num)
  · rw [k4]
    exact div_pos (mul_pos Real.pi_pos hQ) (by norm_num)

/-- **The degenerate point is stable.** At `b = −5563/4752`, `d = −5563/6336`
(`TwoStateConicAllOrders.two_state_degenerate_all_orders`: `Δ = Δ₃ = 0`)
`Q = −1346088576661/726 < 0`, i.e. `κ₄ = −1346088576661π/3372171264000`
(`two_state_kappa_four_closed`): the small forced `π`-periodic orbits are locally exponentially
stable for all sufficiently small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem two_state_degenerate_stable :
    ∃ c, 0 ≤ c ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField (-5563 / 4752) (-5563 / 6336) (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
        ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
          IsIntegralCurveOn x (fun t v => cexField (-5563 / 4752) (-5563 / 6336)
            (v, ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ v)) (Ici s) →
          ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
            ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨c, hc, hs, -⟩ := two_state_conic_kappa_four_sign
    (two_state_degenerate_all_orders).1
  exact ⟨c, hc, hs (by rw [cexQ4]; norm_num)⟩

/-- `q < 0` on `u ≤ 6/5`: with `u = 6/5 − t`, `−q = t A(t) + 19900094417/5` and the quartic `A`
has no real root. -/
@[tmio T, powerlib_foundation] private theorem conicQ_neg {u : ℝ} (hu : u ≤ 6 / 5) :
    cexConicQ u < 0 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ u = 6 / 5 - t := ⟨6 / 5 - u, by linarith, by ring⟩
  have hA : 0 < 5443200000 * t ^ 4 - 45409248000 * t ^ 3 + 88721827200 * t ^ 2 -
      234519749280 * t + 1339268227140 := by
    nlinarith [sq_nonneg (t ^ 2 - 4 * t - 5), sq_nonneg (t - 5)]
  have := mul_nonneg ht hA.le
  unfold cexConicQ
  nlinarith

/-- `q` is strictly increasing on `u ≥ 6/5`: in `u = 6/5 + s` every non-constant coefficient of
`q` is positive. -/
@[tmio T, powerlib_foundation] private theorem conicQ_mono {x y : ℝ} (hx : 6 / 5 ≤ x)
    (hxy : x < y) : cexConicQ x < cexConicQ y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ x = 6 / 5 + s := ⟨x - 6 / 5, by linarith, by ring⟩
  obtain ⟨t, hst, rfl⟩ : ∃ t, s < t ∧ y = 6 / 5 + t := ⟨y - 6 / 5, by linarith, by ring⟩
  have h2 := pow_lt_pow_left₀ hst hs (two_ne_zero)
  have h3 := pow_lt_pow_left₀ hst hs (by norm_num : (3 : ℕ) ≠ 0)
  have h4 := pow_lt_pow_left₀ hst hs (by norm_num : (4 : ℕ) ≠ 0)
  have h5 := pow_lt_pow_left₀ hst hs (by norm_num : (5 : ℕ) ≠ 0)
  have key : cexConicQ (6 / 5 + t) - cexConicQ (6 / 5 + s) = 5443200000 * (t ^ 5 - s ^ 5) +
      45409248000 * (t ^ 4 - s ^ 4) + 88721827200 * (t ^ 3 - s ^ 3) +
      234519749280 * (t ^ 2 - s ^ 2) + 1339268227140 * (t - s) := by
    unfold cexConicQ; ring
  linarith

/-- **The sign of `κ₄` on the conic.** On the conic `cexDelta3 b d = 0`, with `u = 3b − 4d`,
`726 Q(b, d) = q(u)` for the quintic `q = cexConicQ`, and `q` has exactly one real root
`u₀ ∈ (6/5, 121/100)` (`q(6/5) = −19900094417/5`, `q(121/100) = 1179525567424/125`; `q < 0` on
`u ≤ 6/5`, `q` strictly increasing on `u ≥ 6/5`): `Q < 0` (`κ₄ < 0`, stable by
`two_state_conic_kappa_four_sign`) exactly for `u < u₀`, `Q = 0` exactly at `u = u₀`, and
`Q > 0` (`κ₄ > 0`, unstable) exactly for `u > u₀` (`u₀ ≈ 1.20297`). -/
@[tmio T, powerlib_foundation] theorem two_state_conic_kappa_four_region :
    ∃ u₀ : ℝ, 6 / 5 < u₀ ∧ u₀ < 121 / 100 ∧ cexConicQ u₀ = 0 ∧
      ∀ b d : ℝ, cexDelta3 b d = 0 →
        726 * cexQ4 b d = cexConicQ (3 * b - 4 * d) ∧
        (cexQ4 b d < 0 ↔ 3 * b - 4 * d < u₀) ∧ (cexQ4 b d = 0 ↔ 3 * b - 4 * d = u₀) ∧
        (0 < cexQ4 b d ↔ u₀ < 3 * b - 4 * d) := by
  have hlo : cexConicQ (6 / 5) < 0 := by unfold cexConicQ; norm_num
  have hhi : 0 < cexConicQ (121 / 100) := by unfold cexConicQ; norm_num
  have hc : Continuous cexConicQ := by unfold cexConicQ; fun_prop
  obtain ⟨u₀, ⟨h1, h2⟩, h0⟩ := intermediate_value_Icc (by norm_num : (6 / 5 : ℝ) ≤ 121 / 100)
    hc.continuousOn ⟨hlo.le, hhi.le⟩
  have l1 : 6 / 5 < u₀ := lt_of_le_of_ne h1 fun h => by rw [← h] at h0; linarith
  have l2 : u₀ < 121 / 100 := lt_of_le_of_ne h2 fun h => by rw [h] at h0; linarith
  have sneg : ∀ u, cexConicQ u < 0 ↔ u < u₀ := fun u => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc'
      rcases (not_lt.1 hc').eq_or_lt with e | e
      · rw [← e, h0] at h; exact lt_irrefl _ h
      · linarith [conicQ_mono l1.le e]
    · rcases le_or_gt u (6 / 5) with hu | hu
      · exact conicQ_neg hu
      · linarith [conicQ_mono hu.le h]
  have spos : ∀ u, 0 < cexConicQ u ↔ u₀ < u := fun u => by
    refine ⟨fun h => ?_, fun h => by linarith [conicQ_mono l1.le h]⟩
    by_contra hc'
    rcases (not_lt.1 hc').eq_or_lt with e | e
    · rw [e, h0] at h; exact lt_irrefl _ h
    · linarith [(sneg u).2 e]
  refine ⟨u₀, l1, l2, h0, fun b d hd => ?_⟩
  have hP : 5563 - 1728 * b + 8640 * d + 6480 * b ^ 2 - 17280 * b * d + 11520 * d ^ 2 = 0 := by
    have := Real.pi_ne_zero
    simp only [cexDelta3, div_eq_zero_iff, mul_eq_zero] at hd
    rcases hd with (h | h) | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) this
    · exact h
    · norm_num at h
  have hq : 726 * cexQ4 b d = cexConicQ (3 * b - 4 * d) := by
    unfold cexQ4 cexConicQ
    linear_combination (-204120000 * b ^ 3 + 816480000 * b ^ 2 * d - 378464400 * b ^ 2 -
      1088640000 * b * d ^ 2 + 1208822400 * b * d + 264275100 * b + 483840000 * d ^ 3 -
      938937600 * d ^ 2 - 251085840 * d + 343866001) * hP
  refine ⟨hq, ?_, ?_, ?_⟩
  · rw [← sneg]; constructor <;> intro h <;> linarith
  · constructor
    · intro h
      rcases lt_trichotomy (3 * b - 4 * d) u₀ with e | e | e
      · linarith [(sneg _).2 e]
      · exact e
      · linarith [(spos _).2 e]
    · intro h; rw [h, h0] at hq; linarith
  · rw [← spos]; constructor <;> intro h <;> linarith

/-- **The root `u₀` of the conic: `κ₄ = κ₅ = 0`.** On the conic `cexDelta3 b d = 0` at a zero of
`Q` (`3b − 4d = u₀`, `two_state_conic_kappa_four_region`) the critical exponent vanishes to order
five: `κ₀ = ⋯ = κ₃ = 0` (`TwoStateReversible.two_state_conic_kappa_four`), `κ₄ = πQ/4644864000 = 0`
(`two_state_kappa_four_closed`) and `κ₅ = 0` (`TwoStateReversible.two_state_reversible`:
`2κ₅ + 2κ₁κ₃ − κ₂² = 0`); the first nonvanishing `κₖ`, `k ≥ 6`, decides the forced orbit for all
small `ε > 0` (`κₖ < 0` locally exponentially stable, `κₖ > 0` unstable from every initial
time). -/
@[tmio T, powerlib_foundation] theorem two_state_conic_kappa_four_zero {b d : ℝ}
    (h : cexDelta3 b d = 0) (hQ : cexQ4 b d = 0) :
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ,
      cexKappa R 0 = 0 ∧ cexKappa R 1 = 0 ∧ cexKappa R 2 = 0 ∧ cexKappa R 3 = 0 ∧
      cexKappa R 4 = 0 ∧ cexKappa R 5 = 0 ∧ ∃ c, 0 ≤ c ∧
        ∀ k, 6 ≤ k → (∀ j, 6 ≤ j → j < k → cexKappa R j = 0) →
          (cexKappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < cexKappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Icc s t) ∧
                ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, k0, k1, k2, c, hc, hverd, -⟩ :=
    two_state_conic_all_orders h
  obtain ⟨h3, h5⟩ := TwoStateReversible.two_state_reversible b d hRc hr hRb hRJ
  rw [k1] at h3 h5
  rw [k2] at h5
  have k3 : cexKappa R 3 = 0 := by linear_combination h3 / 2
  have k5 : cexKappa R 5 = 0 := by linear_combination h5 / 2
  have k4 : cexKappa R 4 = 0 := by
    rw [two_state_kappa_four_closed b d hRc hr hRb hRJ, hQ, mul_zero, zero_div]
  refine ⟨R, k0, k1, k2, k3, k4, k5, c, hc, fun k hk6 hk => hverd k (by omega) fun j hj3 hj => ?_⟩
  rcases (show j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j by omega) with rfl | rfl | rfl | hj6
  · exact k3
  · exact k4
  · exact k5
  · exact hk j hj6 hj

end powerlib.ParametricResonance.TwoStateKappaFour
