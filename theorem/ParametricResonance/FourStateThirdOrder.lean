import theorem.ParametricResonance.ModalThirdOrder
import theorem.ParametricResonance.ThreeStateThirdOrderGeneral

/-! # Block cores with two stable modes at third order

`ModalThirdOrder` gives the coefficients `a₁ … b₃`, `secondM` and `thirdK` of the harmonic
recursion of every block core `BlockAveraging.fullN s d ω A_s A B 0 ε` in resolvent form and, for a
diagonalizable stable block, as sums over its modes. This file evaluates them for the two real
instances with two stable modes (`Y = Fin 2`, four-state cores) and states the verdicts.

* Two real modes (`realBlock l₁ l₂ = diag(l₁, l₂)`, `realBlock_diag`). The resolvents are
  `diag(ρ₁, ρ₂)`, `ρᵢ = rs ν lᵢ m = (jmν − lᵢ)⁻¹`, and every path is explicit: `path1_two`
  (`ρ₁u₀w₀ + ρ₂u₁w₁`), `pathSq_two`, `path2_two` (evaluation lemmas; the four terms
  `ρᵢ(m) uᵢ Kᵢₖ wₖ ρₖ(n)`; the cross terms `K₀₁`, `K₁₀` couple the two modes at third order).
  So `secondM`, `thirdK` are
  rational in `l₁`, `l₂`, `ν = ω/2`, `s`, `d` and the entries of `A`, `B` (`two_real_core`, with
  the modal entries `ModalThirdOrder.coreC`, `ModalThirdOrder.coreP`). Verdict
  `two_real_third_order`: on the first-order boundary with `blockMixed = 0` the sign of `thirdK`
  decides (`l₁, l₂ < 0`); one order lower `two_real_block_boundary` (`blockMixed = 2 secondM`
  and the first-order boundary test).
* The second mode decoupled (`two_real_decoupled`). If `A` and `B` do not couple `y₂` to the
  pair (`A_{c,y₂} = A_{y₂,c} = B_{c,y₂} = B_{y₂,c} = 0` for `c = 0, 1`), `secondM` and `thirdK`
  are the three-state closed forms `ThreeStateThirdOrderGeneral.closedSecondM`, `closedThirdK`
  of the restriction to the pair and `y₁` (`firstMode`), for every `l₂ ≠ 0` and whatever the
  stable–stable entries `A_{y₁y₂}`, `B_{y₁y₂}`, `A_{y₂y₂}`, `B_{y₂y₂}`; the verdict is the
  three-state one (`two_real_decoupled_third_order`).
* One complex stable pair `−σ ± jβ` in real form (`Transform.complexSymm (−σ) β = [[−σ, −β], [β,
−σ]]`).
  In real form the resolvents are `pairRes ν σ β m = ((σ + jmν)I + βJ)/((σ + jmν)² + β²)`
  (`resolvents_pair`, `path1_pair`); in modal form `complexSymm (−σ) β = V diag(−σ ± jβ) W`
  (`pairV`,
  `pairW`, `pairLam`, `base_diag`, `pairW_mul_pairV`) with the eigenbasis couplings
  `X_{a,y₁} ∓ jX_{a,y₂}` and `(X_{y₁,a} ± jX_{y₂,a})/2` (`rowS_pair`, `colS_pair`). Closed forms
  in both forms `pair_core`; verdict `pair_third_order` (`σ > 0`); one order lower
  `pair_block_boundary`.

Scope.
* Generic mathematics: block cores on `Fin 2 ⊕ Fin 2` with the stable block in real modal form
  (`diag(l₁, l₂)` or `complexSymm (−σ) β`); in physical coordinates
  `ModalThirdOrder.physical_modal_third_order` applies with `V = W = 1`, resp. `pairV`, `pairW`.
  Closed forms for `l₁, l₂ ≠ 0`, resp. `σ ≠ 0`; verdicts for `l₁, l₂ < 0`, resp. `σ > 0`, `ω > 0`
  and all sufficiently small `ε > 0`.
* The two modes of a complex pair carry conjugate couplings (`rowS_pair`, `colS_pair`), so one of
  them cannot decouple alone; the reduction to the three-state formulas is for two real modes.
* Generic mathematics; no model family.

Source: the wave-11 question of this library (the third-order criteria in closed form for stable
blocks with two modes, left open in `theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`,
Scope); `ModalThirdOrder.core_modal`, `ModalThirdOrder.core_resolvent_form`,
`ModalThirdOrder.modal_third_order`, `ModalThirdOrder.resolvent_third_order`,
`ModalThirdOrder.spectralRadius_expS_modal`, `ThreeStateThirdOrderGeneral.core_secondM`,
`ThreeStateThirdOrderGeneral.core_thirdK` (`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`).

Results.
* `realBlock`, `realBlock_diag`, `path1_two`, `pathSq_two`, `path2_two`, `two_real_core`,
  `two_real_third_order`, `two_real_block_boundary` — two real stable modes.
* `firstMode`, `two_real_decoupled`, `two_real_decoupled_third_order` — the second mode
  decoupled.
* `pairV`, `pairW`, `pairLam`, `pairW_mul_pairV`, `base_diag`, `pairRes`, `resolvents_pair`,
  `path1_pair`, `rowS_pair`, `colS_pair`, `pair_core`, `pair_third_order`,
  `pair_block_boundary` — one complex stable pair.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.FourStateThirdOrder

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm (coreData secondM thirdK)
open ModalThirdOrder
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

@[tmio T, powerlib_foundation] private theorem stab_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : stab 1 1 X = X := by
  simp [stab, fromBlocks_one]

/-! ## Two real stable modes -/

section TwoReal

/-- The stable block of two real modes `l₁`, `l₂` in modal coordinates: `diag(l₁, l₂)`. -/
def realBlock (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l₁, 0; 0, l₂]

/-- The two real modes as eigenvalues: `diag(l₁, l₂) = 1 · diag(l₁, l₂) · 1` over `ℂ`. -/
@[tmio T, powerlib_foundation] theorem realBlock_diag (l₁ l₂ : ℝ) :
    (realBlock l₁ l₂).map (algebraMap ℝ ℂ) = 1 * diagonal ![(l₁ : ℂ), (l₂ : ℂ)] * 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realBlock]

@[tmio T, powerlib_foundation] private theorem real_re {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    ∀ i, (![(l₁ : ℂ), (l₂ : ℂ)] i).re ≠ 0 := by
  intro i; fin_cases i <;> simpa

/-- **Paths through two real modes**: `u R(m) w = ρ₁ u₀w₀ + ρ₂ u₁w₁`,
`ρᵢ = rs ν lᵢ m = (jmν − lᵢ)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem path1_two (ν l₁ l₂ : ℝ) (m : ℤ) (u w : Fin 2 → ℂ) :
    path1 (modalRes ν ![(l₁ : ℂ), (l₂ : ℂ)]) m u w =
      ThreeStateThirdOrderGeneral.rs ν l₁ m * u 0 * w 0 +
        ThreeStateThirdOrderGeneral.rs ν l₂ m * u 1 * w 1 := by
  rw [path1_modalRes, Fin.sum_univ_two]
  simp [ThreeStateThirdOrderGeneral.rs, div_eq_mul_inv]
  ring

/-- `u R(m)² w = ρ₁² u₀w₀ + ρ₂² u₁w₁` for two real modes. -/
@[tmio T, powerlib_foundation] theorem pathSq_two (ν l₁ l₂ : ℝ) (m : ℤ) (u w : Fin 2 → ℂ) :
    pathSq (modalRes ν ![(l₁ : ℂ), (l₂ : ℂ)]) m u w =
      ThreeStateThirdOrderGeneral.rs ν l₁ m ^ 2 * u 0 * w 0 +
        ThreeStateThirdOrderGeneral.rs ν l₂ m ^ 2 * u 1 * w 1 := by
  rw [pathSq_modalRes, Fin.sum_univ_two]
  simp [ThreeStateThirdOrderGeneral.rs, div_eq_mul_inv]
  ring

/-- `u R(m) K R(n) w = ∑ᵢₖ ρᵢ(m) uᵢ Kᵢₖ wₖ ρₖ(n)` for two real modes: the diagonal terms
`K₀₀`, `K₁₁` and the couplings `K₀₁`, `K₁₀` between the two modes. -/
@[tmio T, powerlib_foundation] theorem path2_two (ν l₁ l₂ : ℝ) (m n : ℤ) (u : Fin 2 → ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    path2 (modalRes ν ![(l₁ : ℂ), (l₂ : ℂ)]) m n u K w =
      ThreeStateThirdOrderGeneral.rs ν l₁ m * ThreeStateThirdOrderGeneral.rs ν l₁ n *
          u 0 * K 0 0 * w 0 +
        ThreeStateThirdOrderGeneral.rs ν l₁ m * ThreeStateThirdOrderGeneral.rs ν l₂ n *
          u 0 * K 0 1 * w 1 +
        ThreeStateThirdOrderGeneral.rs ν l₂ m * ThreeStateThirdOrderGeneral.rs ν l₁ n *
          u 1 * K 1 0 * w 0 +
        ThreeStateThirdOrderGeneral.rs ν l₂ m * ThreeStateThirdOrderGeneral.rs ν l₂ n *
          u 1 * K 1 1 * w 1 := by
  rw [path2_modalRes, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [ThreeStateThirdOrderGeneral.rs, div_eq_mul_inv, mul_inv]
  ring

/-- **The second- and third-order quantities of a core with two real stable modes** `l₁`, `l₂`
(`l₁, l₂ ≠ 0`): for `BlockAveraging.fullN s d ω diag(l₁, l₂) A B 0 ε`, `secondM` and `thirdK` are
`resSecondM`, `resThirdK` of `ν = ω/2`, the resolvents `diag(rs ν l₁ m, rs ν l₂ m)` and the modal
matrices `coreC s d B`, `coreP A`, `coreP Ā`. The right-hand sides are explicit in `l₁`, `l₂`,
`ω`, `s`, `d` and the entries of `A`, `B`: their paths are rewritten into sums over the two modes
by `path1_two`, `pathSq_two`, `path2_two` (evaluation lemmas, not used in this proof). -/
@[tmio T, powerlib_foundation] theorem two_real_core (s d ω : ℝ) {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0)
    (h₂ : l₂ ≠ 0) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    secondM (coreData ω (realBlock l₁ l₂) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
          (coreP (A.map star)) ∧
      thirdK (coreData ω (realBlock l₁ l₂) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
          (coreP (A.map star)) := by
  have h := core_modal s d ω (mul_one 1) (realBlock_diag l₁ l₂) (real_re h₁ h₂) A B
  simpa only [stab_one] using h

/-- **A core with two real stable modes on its degenerate first-order boundary, decided at
third order in closed form.** For `BlockAveraging.fullN s d ω diag(l₁, l₂) A B 0 ε` (`l₁, l₂ < 0`,
an arbitrary complex modulation `ε Re{A e^{jωt}}` and real constant part `εB` on all four blocks)
on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`,
with `BlockCoreClosedForm.blockMixed s d ω diag(l₁, l₂) A B = 0`: the sign of
`resThirdK (ω/2) (modalRes (ω/2) (l₁, l₂)) (coreC s d B) (coreP A) (coreP Ā)` decides — positive
puts every Floquet multiplier inside the unit circle, negative gives Floquet instability, for
all small `ε > 0` (`ModalThirdOrder.modal_third_order`). -/
@[tmio T, powerlib_foundation] theorem two_real_third_order {s d ω l₁ l₂ : ℝ} (hω : 0 < ω)
    (hl₁ : l₁ < 0) (hl₂ : l₂ < 0) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω (realBlock l₁ l₂) A B = 0) :
    (0 < resThirdK (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 2 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
          (coreP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε) (2 * Real.pi / ω)) := by
  have hlam : ∀ i, (![(l₁ : ℂ), (l₂ : ℂ)] i).re < 0 := by
    intro i; fin_cases i <;> simpa
  have h := modal_third_order hω (mul_one 1) (realBlock_diag l₁ l₂) hlam A B hs hb hm
  simpa only [stab_one] using h

/-- **The first-order boundary test for two real stable modes**: `blockMixed = 2 resSecondM` of
the two-mode closed form, and on the first-order boundary its sign decides
(`ModalThirdOrder.modal_blockMixed`, `ModalThirdOrder.modal_block_boundary`). -/
@[tmio T, powerlib_foundation] theorem two_real_block_boundary {s d ω l₁ l₂ : ℝ} (hω : 0 < ω)
    (hl₁ : l₁ < 0) (hl₂ : l₂ < 0) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    BlockCoreClosedForm.blockMixed s d ω (realBlock l₁ l₂) A B =
        2 * resSecondM (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B)
          (coreP A) (coreP (A.map star)) ∧
      (0 < s - shiftRe B → (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
          ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2 →
        (0 < resSecondM (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
            (coreP (A.map star)) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 2 → ℂ), v ≠ 0 →
            (Periodic.monodromy (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε)
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
          (resSecondM (ω / 2) (modalRes (ω / 2) ![(l₁ : ℂ), (l₂ : ℂ)]) (coreC s d B) (coreP A)
              (coreP (A.map star)) < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
              (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε) (2 * Real.pi / ω))) := by
  have hlam : ∀ i, (![(l₁ : ℂ), (l₂ : ℂ)] i).re < 0 := by
    intro i; fin_cases i <;> simpa
  refine ⟨?_, fun hs hb => ?_⟩
  · simpa only [stab_one] using modal_blockMixed hω (mul_one 1) (realBlock_diag l₁ l₂) hlam A B
  · simpa only [stab_one] using
      modal_block_boundary hω (mul_one 1) (realBlock_diag l₁ l₂) hlam A B hs hb

end TwoReal

/-! ## The second real mode decoupled: the three-state formulas -/

section Decoupled

/-- The indices of the three-state restriction: the critical pair and the first stable mode. -/
def firstMode : Fin 2 ⊕ Fin 1 → Fin 2 ⊕ Fin 2 := Sum.map id fun _ => 0

@[tmio T, powerlib_foundation] private theorem one_diag (l : ℝ) :
    (!![l] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ) = 1 * diagonal ![(l : ℂ)] * 1 := by
  ext i j; fin_cases i; fin_cases j; simp

@[tmio T, powerlib_foundation] private theorem coreC_restrict (s d : ℝ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    coreC s d (B.submatrix firstMode firstMode) = (coreC s d B).submatrix firstMode firstMode := by
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [coreC, firstMode, Matrix.toBlocks₂₂]

@[tmio T, powerlib_foundation] private theorem coreP_restrict
    (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    coreP (A.submatrix firstMode firstMode) = (coreP A).submatrix firstMode firstMode := by
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [coreP, firstMode, Matrix.toBlocks₂₂]

set_option maxHeartbeats 4000000 in
/-- **The second real mode decoupled: the three-state formulas.** If the second stable mode `l₂`
is coupled to the critical pair neither by the modulation nor by the constant part
(`A_{c,y₂} = A_{y₂,c} = 0`, `B_{c,y₂} = B_{y₂,c} = 0` for both critical indices `c`; the
couplings `A_{y₁y₂}`, `B_{y₁y₂}` between the two stable modes and `A_{y₂y₂}`, `B_{y₂y₂}` are
arbitrary), then `secondM` and `thirdK` of the four-state core are the three-state closed forms
`ThreeStateThirdOrderGeneral.closedSecondM`, `closedThirdK` of the core restricted to the pair
and the first mode (`A₃ = A|_{pair, y₁}`, `B₃ = B|_{pair, y₁}`), for every `l₂ ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem two_real_decoupled {ω : ℝ} (hω : 0 < ω) (s d : ℝ)
    {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hA : ∀ a : Fin 2, A (Sum.inl a) (Sum.inr 1) = 0 ∧ A (Sum.inr 1) (Sum.inl a) = 0)
    (hB : ∀ a : Fin 2, B (Sum.inl a) (Sum.inr 1) = 0 ∧ B (Sum.inr 1) (Sum.inl a) = 0) :
    secondM (coreData ω (realBlock l₁ l₂) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        ThreeStateThirdOrderGeneral.closedSecondM (ω / 2) l₁
          (ThreeStateThirdOrderGeneral.modalC s d (B.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP (A.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP ((A.submatrix firstMode firstMode).map star)) ∧
      thirdK (coreData ω (realBlock l₁ l₂) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        ThreeStateThirdOrderGeneral.closedThirdK (ω / 2) l₁
          (ThreeStateThirdOrderGeneral.modalC s d (B.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP (A.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP ((A.submatrix firstMode firstMode).map star)) := by
  have e3 := core_modal (Y := Fin 1) s d ω (mul_one 1) (one_diag l₁)
    (by intro i; fin_cases i; simpa using h₁) (A.submatrix firstMode firstMode)
    (B.submatrix firstMode firstMode)
  simp only [stab_one] at e3
  have hAs : (A.submatrix firstMode firstMode).map star = (A.map star).submatrix firstMode
      firstMode := rfl
  rw [← ThreeStateThirdOrderGeneral.core_secondM hω, ← ThreeStateThirdOrderGeneral.core_thirdK hω,
    e3.1, e3.2, (two_real_core s d ω h₁ h₂ A B).1, (two_real_core s d ω h₁ h₂ A B).2, hAs,
    coreC_restrict, coreP_restrict, coreP_restrict]
  have zC : ∀ a : Fin 2, coreC s d B (Sum.inl a) (Sum.inr 1) = 0 ∧
      coreC s d B (Sum.inr 1) (Sum.inl a) = 0 := by
    intro a; fin_cases a <;> simp [coreC, (hB 0).1, (hB 0).2, (hB 1).1, (hB 1).2, Complex.ext_iff]
  have zP : ∀ a : Fin 2, coreP A (Sum.inl a) (Sum.inr 1) = 0 ∧
      coreP A (Sum.inr 1) (Sum.inl a) = 0 := by
    intro a; fin_cases a <;> simp [coreP, (hA 0).1, (hA 0).2, (hA 1).1, (hA 1).2]
  have zM : ∀ a : Fin 2, coreP (A.map star) (Sum.inl a) (Sum.inr 1) = 0 ∧
      coreP (A.map star) (Sum.inr 1) (Sum.inl a) = 0 := by
    intro a; fin_cases a <;> simp [coreP, (hA 0).1, (hA 0).2, (hA 1).1, (hA 1).2]
  constructor <;>
    simp only [resSecondM, resThirdK, resA2, resB2, resA3, resB3, path1_modalRes,
      pathSq_modalRes, path2_modalRes, Fin.sum_univ_two, Fin.sum_univ_one, rowS, colS,
      Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, firstMode, Sum.map_inl,
      Sum.map_inr, id, ip, iq, Matrix.cons_val_zero, Matrix.cons_val_one, (zC 0).1, (zC 0).2,
      (zC 1).1, (zC 1).2, (zP 0).1, (zP 0).2, (zP 1).1, (zP 1).2, (zM 0).1, (zM 0).2, (zM 1).1,
      (zM 1).2, zero_mul, mul_zero, zero_div, add_zero, zero_add]

/-- **The four-state core with a decoupled second mode is decided by the three-state formula**:
under the hypotheses of `two_real_decoupled` with `l₁, l₂ < 0`, on the degenerate first-order
boundary the sign of the three-state `closedThirdK (ω/2) l₁ C₃ P₃ M₃` of the restricted core
decides the four-state core (`two_real_third_order`, `two_real_decoupled`). -/
@[tmio T, powerlib_foundation] theorem two_real_decoupled_third_order {s d ω l₁ l₂ : ℝ}
    (hω : 0 < ω) (hl₁ : l₁ < 0) (hl₂ : l₂ < 0) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hA : ∀ a : Fin 2, A (Sum.inl a) (Sum.inr 1) = 0 ∧ A (Sum.inr 1) (Sum.inl a) = 0)
    (hB : ∀ a : Fin 2, B (Sum.inl a) (Sum.inr 1) = 0 ∧ B (Sum.inr 1) (Sum.inl a) = 0)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω (realBlock l₁ l₂) A B = 0) :
    (0 < ThreeStateThirdOrderGeneral.closedThirdK (ω / 2) l₁
        (ThreeStateThirdOrderGeneral.modalC s d (B.submatrix firstMode firstMode))
        (ThreeStateThirdOrderGeneral.modalP (A.submatrix firstMode firstMode))
        (ThreeStateThirdOrderGeneral.modalP ((A.submatrix firstMode firstMode).map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 2 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (ThreeStateThirdOrderGeneral.closedThirdK (ω / 2) l₁
          (ThreeStateThirdOrderGeneral.modalC s d (B.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP (A.submatrix firstMode firstMode))
          (ThreeStateThirdOrderGeneral.modalP ((A.submatrix firstMode firstMode).map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (BlockAveraging.fullN s d ω (realBlock l₁ l₂) A B 0 ε) (2 * Real.pi / ω)) := by
  have h := two_real_third_order hω hl₁ hl₂ A B hs hb hm
  rwa [← (two_real_core s d ω hl₁.ne hl₂.ne A B).2,
    (two_real_decoupled hω s d hl₁.ne hl₂.ne A B hA hB).2] at h

end Decoupled

/-! ## One complex stable pair in real form -/

section Pair

/-- The eigenvectors `(1, −j)`, `(1, j)` of the real-form pair `complexSymm (−σ) β` as columns
(the same matrix as the pair block of `BlockThirdOrderClosedForm.modV`, there for the critical
pair). -/
def pairV : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -I, I]

/-- The inverse of `pairV`: the rows `(1, j)/2`, `(1, −j)/2` (the pair block of
`BlockThirdOrderClosedForm.modU`). -/
def pairW : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, I / 2; 1 / 2, -(I / 2)]

/-- The eigenvalues `−σ + jβ`, `−σ − jβ` of `Transform.complexSymm (−σ) β`. -/
def pairLam (σ β : ℝ) : Fin 2 → ℂ := ![-(σ : ℂ) + β * I, -(σ : ℂ) - β * I]

/-- `pairW pairV = 1`. -/
@[tmio T, powerlib_foundation] theorem pairW_mul_pairV : pairW * pairV = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pairW, pairV, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;>
    ring_nf

/-- **The complex pair in real form is diagonalizable**:
`complexSymm (−σ) β = [[−σ, −β], [β, −σ]] = V diag(−σ + jβ, −σ − jβ) W` (`V = pairV`, `W = pairW`).
-/
@[tmio T, powerlib_foundation] theorem base_diag (σ β : ℝ) :
    (complexSymm (-σ) β).map (algebraMap ℝ ℂ) = pairV * diagonal (pairLam σ β) * pairW := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Transform.complexSymm, pairV, pairW, pairLam, Matrix.mul_apply, Matrix.mul_diagonal,
      Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-- **The resolvents of the complex pair in real form**:
`(jmν − complexSymm (−σ) β)⁻¹ = ((σ + jmν) I + β J)/((σ + jmν)² + β²)` (`J` the Transform.J turn).
-/
def pairRes (ν σ β : ℝ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((σ : ℂ) + I * (m : ℂ) * (ν : ℂ)) ^ 2 + (β : ℂ) ^ 2)⁻¹ •
    !![(σ : ℂ) + I * (m : ℂ) * (ν : ℂ), -(β : ℂ); (β : ℂ), (σ : ℂ) + I * (m : ℂ) * (ν : ℂ)]

@[tmio T, powerlib_foundation] private theorem pair_den {σ : ℝ} (hσ : σ ≠ 0) (ν β : ℝ) (m : ℤ) :
    ((σ : ℂ) + I * (m : ℂ) * (ν : ℂ)) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  have hmν : (m : ℝ) * ν = 0 := by
    have : σ * ((m : ℝ) * ν) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hσ
    · exact h0
  have : σ ^ 2 + β ^ 2 = 0 := by nlinarith
  have : 0 < σ ^ 2 := by positivity
  nlinarith [sq_nonneg β]

/-- The matrix resolvents of the pair are `pairRes` (`σ ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem resolvents_pair {σ : ℝ} (hσ : σ ≠ 0) (ν β : ℝ) :
    resolvents ν (complexSymm (-σ) β) = pairRes ν σ β := by
  funext m
  have hd := pair_den hσ ν β m
  rw [resolvents]
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pairRes, Transform.complexSymm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

/-- **The path through one resolvent of the pair in real form**:
`u R(m) w = ((σ + jmν)(u₀w₀ + u₁w₁) + β(u₁w₀ − u₀w₁))/((σ + jmν)² + β²)`. -/
@[tmio T, powerlib_foundation] theorem path1_pair (ν σ β : ℝ) (m : ℤ) (u w : Fin 2 → ℂ) :
    path1 (pairRes ν σ β) m u w =
      (((σ : ℂ) + I * (m : ℂ) * (ν : ℂ)) * (u 0 * w 0 + u 1 * w 1) +
          (β : ℂ) * (u 1 * w 0 - u 0 * w 1)) /
        (((σ : ℂ) + I * (m : ℂ) * (ν : ℂ)) ^ 2 + (β : ℂ) ^ 2) := by
  simp [path1, pairRes, dotProduct, Matrix.mulVec, Fin.sum_univ_two, div_eq_mul_inv]
  ring

/-- The couplings into the pair's eigenbasis: `X_{a,·} V = (X_{a,y₁} − jX_{a,y₂},
X_{a,y₁} + jX_{a,y₂})`. -/
@[tmio T, powerlib_foundation] theorem rowS_pair (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (a : Fin 2) :
    rowS (stab pairW pairV X) a = ![X (Sum.inl a) (Sum.inr 0) - I * X (Sum.inl a) (Sum.inr 1),
      X (Sum.inl a) (Sum.inr 0) + I * X (Sum.inl a) (Sum.inr 1)] := by
  rw [rowS_stab]
  funext k; fin_cases k <;> simp [rowS, pairV, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The couplings out of the pair's eigenbasis: `W X_{·,a} = ((X_{y₁,a} + jX_{y₂,a})/2,
(X_{y₁,a} − jX_{y₂,a})/2)`. -/
@[tmio T, powerlib_foundation] theorem colS_pair (X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (a : Fin 2) :
    colS (stab pairW pairV X) a = ![(X (Sum.inr 0) (Sum.inl a) + I * X (Sum.inr 1) (Sum.inl a)) / 2,
      (X (Sum.inr 0) (Sum.inl a) - I * X (Sum.inr 1) (Sum.inl a)) / 2] := by
  rw [colS_stab]
  funext k; fin_cases k <;> simp [colS, pairW, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

@[tmio T, powerlib_foundation] private theorem pair_re {σ : ℝ} (hσ : 0 < σ) (β : ℝ) :
    ∀ i, (pairLam σ β i).re < 0 := by
  intro i; fin_cases i <;> simp [pairLam] <;> linarith

/-- **The second- and third-order quantities of a core with one complex stable pair**, in real
form and in modal form. For `BlockAveraging.fullN s d ω (complexSymm (−σ) β) A B 0 ε` (`σ ≠ 0`; the
pair
`−σ ± jβ` in real form): `secondM`, `thirdK` are `resSecondM`, `resThirdK` of the real-form
resolvents `pairRes (ω/2) σ β` and the modal matrices `coreC s d B`, `coreP A`, `coreP Ā`; and
equally of the diagonal resolvents `modalRes (ω/2) (−σ ± jβ)` and the modal matrices in the
eigenbasis `stab pairW pairV (…)` (`rowS_pair`, `colS_pair`). -/
@[tmio T, powerlib_foundation] theorem pair_core (s d ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (β : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    (secondM (coreData ω (complexSymm (-σ) β) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A) (coreP (A.map star)) ∧
      thirdK (coreData ω (complexSymm (-σ) β) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A) (coreP (A.map star))) ∧
    (secondM (coreData ω (complexSymm (-σ) β) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (modalRes (ω / 2) (pairLam σ β)) (stab pairW pairV (coreC s d B))
          (stab pairW pairV (coreP A)) (stab pairW pairV (coreP (A.map star))) ∧
      thirdK (coreData ω (complexSymm (-σ) β) A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (modalRes (ω / 2) (pairLam σ β)) (stab pairW pairV (coreC s d B))
          (stab pairW pairV (coreP A)) (stab pairW pairV (coreP (A.map star)))) := by
  refine ⟨?_, core_modal s d ω pairW_mul_pairV (base_diag σ β)
    (fun i => by fin_cases i <;> simpa [pairLam] using hσ) A B⟩
  rw [← resolvents_pair hσ]
  exact core_resolvent_form s d ω _ A B

/-- **A core with one complex stable pair on its degenerate first-order boundary, decided at
third order in closed form.** For `BlockAveraging.fullN s d ω (complexSymm (−σ) β) A B 0 ε` (`σ >
0`: the
stable pair `−σ ± jβ` in real form, an arbitrary complex modulation `ε Re{A e^{jωt}}` and real
constant part `εB` on all four blocks) on the first-order boundary
`(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω (complexSymm (−σ) β) A B = 0`: the sign of
`resThirdK (ω/2) (pairRes (ω/2) σ β) (coreC s d B) (coreP A) (coreP Ā)` decides — positive puts
every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all
small `ε > 0` (`ModalThirdOrder.resolvent_third_order`; `ρ(e^{T complexSymm (−σ) β}) = e^{−σT} < 1`
by
`ModalThirdOrder.spectralRadius_expS_modal`). -/
@[tmio T, powerlib_foundation] theorem pair_third_order {s d ω σ β : ℝ} (hω : 0 < ω)
    (hσ : 0 < σ) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω (complexSymm (-σ) β) A B = 0) :
    (0 < resThirdK (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A) (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 2 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω (complexSymm (-σ) β) A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A) (coreP (A.map star)) <
          0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
          (BlockAveraging.fullN s d ω (complexSymm (-σ) β) A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_modal pairW_mul_pairV (base_diag σ β) (pair_re hσ β)
    (T := 2 * Real.pi / ω) (by positivity)
  have h := resolvent_third_order hω _ A B hρ hs hb hm
  rwa [resolvents_pair hσ.ne'] at h

/-- **The first-order boundary test for one complex stable pair**: `blockMixed = 2 resSecondM`
of the real-form closed form, and on the first-order boundary its sign decides
(`ModalThirdOrder.resolvent_blockMixed`, `BlockCoreClosedForm.block_boundary`). -/
@[tmio T, powerlib_foundation] theorem pair_block_boundary {s d ω σ β : ℝ} (hω : 0 < ω)
    (hσ : 0 < σ) (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    BlockCoreClosedForm.blockMixed s d ω (complexSymm (-σ) β) A B =
        2 * resSecondM (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A)
          (coreP (A.map star)) ∧
      (0 < s - shiftRe B → (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
          ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2 →
        (0 < resSecondM (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A)
            (coreP (A.map star)) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 2 → ℂ), v ≠ 0 →
            (Periodic.monodromy (BlockAveraging.fullN s d ω (complexSymm (-σ) β) A B 0 ε)
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
          (resSecondM (ω / 2) (pairRes (ω / 2) σ β) (coreC s d B) (coreP A)
              (coreP (A.map star)) < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
              (BlockAveraging.fullN s d ω (complexSymm (-σ) β) A B 0 ε) (2 * Real.pi / ω))) := by
  have hρ := spectralRadius_expS_modal pairW_mul_pairV (base_diag σ β) (pair_re hσ β)
    (T := 2 * Real.pi / ω) (by positivity)
  have hbm := resolvent_blockMixed (s := s) (d := d) hω _ A B hρ
  rw [resolvents_pair hσ.ne'] at hbm
  refine ⟨hbm, fun hs hb => ?_⟩
  have h := BlockCoreClosedForm.block_boundary hω _ A B hs hb hρ
  rw [hbm] at h
  exact ⟨fun hp => h.1 (by linarith), fun hn => h.2 (by linarith)⟩

end Pair

end powerlib.ParametricResonance.FourStateThirdOrder
