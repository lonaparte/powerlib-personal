import theorem.ParametricResonance.ModalSixthOrder
import theorem.ParametricResonance.JordanFifthOrder

/-! # Block cores at sixth order: diagonalizable and Jordan stable blocks

`ModalSixthOrder` writes the sixth-order quantity `harmK 5` of a block core through the
resolvents `R(m) = (jmν − A_s)⁻¹` of its stable block. This file gives it in the eigenbasis of a
diagonalizable `A_s = V diag(λ) W` and in a Jordan basis `A_s = V (diag(λ) + N) W` (`W V = 1`),
with the diagonal resolvents `modalRes ν λ` or the Jordan resolvents
`JordanStableBlock.jordanRes ν λ N q`, as `ModalFifthModes` and `JordanFifthOrder` do at fifth
order. At sixth order the harmonics `c₅(m)` contain the conjugates `conj c_k(−m)` (`k ≤ 4`) of
lower harmonics; in the new stable coordinates `y' = W y` the conjugation `y ↦ ȳ` reads
`y' ↦ W V̄ ȳ'`. The modal form therefore carries `Γ = W V̄` (`ModalSixthOrder.cjS`). For a real
eigenbasis `Γ = 1`; for an eigenbasis closed under conjugation, `V̄ = V Π`, `Γ = Π` is the
permutation pairing each mode with its conjugate (`conj_pairing`), so every term stays a finite
sum over the modes.

* Change of stable coordinates (`stabV`, `stabV_eq`, `stabV_add`, `stabV_sub`, `stabV_smul`,
  `stabV_mulVec`, `stabV_solveR`, `stabV_cjS`, `stabV_c0`, `stabV_cj`): a harmonic coefficient in
  the coordinates `y' = W y`, and how the operations of the recursion act on it.
* The harmonics in the new coordinates (`resC_low_stab`, `resC4_far_stab`, `resC5_stab`): `c₁`,
  `c₂`, `c₃`, `c₄(∓5)` and `c₅(m)` of `(W R V, W Γ V̄, stab W V C, …)` are those of
  `(R, Γ, C, …)` in the new coordinates.
* The invariance (`res_stab6`, `sixthK_stab`): `a₆`, `b₆` and `resSixthK` of
  `(W R V, W Γ V̄, stab W V C, stab W V A₊, stab W V A₋)` equal those of `(R, Γ, C, A₊, A₋)`.
* Diagonalizable stable blocks (`coeffs6_modal`, `sixthK_modal`, `core_sixth_modal`): `a₆`, `b₆`
  and `harmK 5` with `modalRes ν λ`, `Γ = W V̄` and the modal matrices `stab W V C`, ….
* Jordan stable blocks (`coeffs6_jordan`, `sixthK_jordan`, `core_sixth_jordan`): the same with
  `jordanRes ν λ N q`.
* Verdicts (`modal_sixth_order`, `jordan_sixth_order`; in physical coordinates
  `physical_modal_sixth_order`, `physical_jordan_sixth_order`): on the first-order boundary with
  `blockMixed = 0` and the modal (Jordan-form) `resThirdK = resFourthK = resFifthK = 0`, the sign
  of the modal (Jordan-form) `resSixthK` decides (inside the unit circle / Floquet unstable, all
  small `ε > 0`); the same sum gives `κ₅ = T resSixthK/(2(shiftRe B − s))` and the critical
  multiplier `−1 − (T resSixthK/(2(shiftRe B − s))) ε⁶ + O(ε⁷)`, in physical coordinates
  `−1 − (T resSixthK/(2 shiftRe B)) ε⁶ + O(ε⁷)` (`T = 2π/ω`).

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with a stable block
  `V diag(λ) W` or `V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
  `Re λᵢ ≠ 0`; the verdicts: `Re λᵢ < 0`, `ω > 0`, all small `ε > 0`), real harmonic data.
* The modal form is `resSixthK` evaluated at diagonal (Jordan) resolvents; `ModalSixthOrder`
  keeps the last solve and the products undistributed. The words of every length as explicit
  sums over the modes (the five-resolvent words of the sixth order included) and the solve at
  diagonal and Jordan resolvents are in `ModalWordSums` (`ModalWordSums.pathW_modalRes_runWord`,
  `ModalWordSums.pathW_jordanRes_runWord`, `ModalWordSums.solveR_modalRes`,
  `ModalWordSums.solveR_jordanRes`), so `a₆`, `b₆` are nested finite sums over the modes.
  Written out monomial by monomial (for real data) in
  `ModalSixthExpanded.resA6_expanded`, `ModalSixthExpanded.resB6_expanded`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the modal and Jordan sums at sixth order, left open
in `theorem/ParametricResonance/ModalSixthOrder.lean`, Scope);
`ModalSixthOrder.sixthK_resolvent_form`,
`ModalSixthOrder.coeffs6_resolvent_form`, `ModalSixthOrder.resolvent_sixth_order`,
`ModalSixthOrder.resolvent_sixth_kappa`, `ModalSixthOrder.resolvent_sixth_multiplier`,
`ModalSixthOrder.physical_resolvent_sixth_order`, `ModalFifthModes.resC4m3_stab`,
`ModalFifthModes.res_stab5`, `ModalFifthModes.core_fifth_modal`,
`JordanFifthOrder.core_fifth_jordan`, `ModalThirdOrder.res_conj_modal`,
`JordanStableBlock.res_conj_jordan` (`theorem/ParametricResonance/ModalSixthOrder.lean`,
`theorem/ParametricResonance/ModalFifthModes.lean`,
`theorem/ParametricResonance/JordanFifthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/JordanStableBlock.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `stabV` — a harmonic coefficient in the new stable coordinates (definition).
* `stabV_eq`, `stabV_add`, `stabV_sub`, `stabV_smul`, `stabV_mulVec`, `stabV_solveR`,
  `stabV_cjS`, `stabV_c0`, `stabV_cj`, `conj_pairing` — the change of coordinates.
* `resC_low_stab`, `resC4_far_stab`, `resC5_stab` — the harmonics in the new coordinates.
* `res_stab6`, `sixthK_stab` — the invariance of `a₆`, `b₆`, `resSixthK`.
* `coeffs6_modal`, `sixthK_modal`, `core_sixth_modal` — diagonalizable stable blocks.
* `coeffs6_jordan`, `sixthK_jordan`, `core_sixth_jordan` — Jordan stable blocks.
* `modal_sixth_order`, `jordan_sixth_order`, `physical_modal_sixth_order`,
  `physical_jordan_sixth_order` — the verdicts, `κ₅` and the critical multiplier.

Corrections.
None: an extension (the modal and Jordan forms of `ModalSixthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalSixthModes

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm ModalThirdOrder ModalFourthOrder ModalSixthOrder
open BlockAllOrdersHarmonic (aS bS)
open AllOrdersIdentification (harmK)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalSixthHarmonics (resC4m5 resC4p5)
open ModalFifthOrder (resA5 resB5 resFifthK core_fifth_resolvent_form)
open ModalFifthModes (res_stab5 resC4m3_stab resC4m1_stab resC4p1_stab resC4p3_stab
  core_fifth_modal)
open JordanFifthOrder (core_fifth_jordan)
open JordanStableBlock (jordanRes res_conj_jordan core_jordan spectralRadius_expS_jordan)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Change of stable coordinates -/

section Stab

/-- **A harmonic coefficient in the stable coordinates `y' = W y`**: the critical part of `v` and
the stable part `W v_y`. -/
def stabV (W : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim (fun a => v (Sum.inl a)) (W *ᵥ fun y => v (Sum.inr y))

omit [DecidableEq Y] in
/-- `stabV W v = diag(1, W) v`. -/
@[tmio T, powerlib_foundation] theorem stabV_eq (W : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W v = fromBlocks 1 0 0 W *ᵥ v := by
  rw [← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec]
  simp [stabV]
  rfl

omit [DecidableEq Y] in
/-- `stabV W` is additive. -/
@[tmio T, powerlib_foundation] theorem stabV_add (W : Matrix Y Y ℂ) (u v : Fin 2 ⊕ Y → ℂ) :
    stabV W (u + v) = stabV W u + stabV W v := by
  rw [stabV_eq, stabV_eq, stabV_eq, Matrix.mulVec_add]

omit [DecidableEq Y] in
/-- `stabV W` commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem stabV_sub (W : Matrix Y Y ℂ) (u v : Fin 2 ⊕ Y → ℂ) :
    stabV W (u - v) = stabV W u - stabV W v := by
  rw [stabV_eq, stabV_eq, stabV_eq, Matrix.mulVec_sub]

omit [DecidableEq Y] in
/-- `stabV W` commutes with scalars. -/
@[tmio T, powerlib_foundation] theorem stabV_smul (W : Matrix Y Y ℂ) (c : ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : stabV W (c • v) = c • stabV W v := by
  rw [stabV_eq, stabV_eq, Matrix.mulVec_smul]

/-- **A modal matrix acting in the new coordinates** (`V W = 1`):
`stabV W (X v) = stab W V X (stabV W v)`. -/
@[tmio T, powerlib_foundation] theorem stabV_mulVec {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (X : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W (X *ᵥ v) = stab W V X *ᵥ stabV W v := by
  have h : fromBlocks 1 0 0 V * fromBlocks 1 0 0 W = (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) := by
    rw [Matrix.fromBlocks_multiply, hVW]; simp
  rw [stabV_eq, stabV_eq, stab, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, h, Matrix.mul_one]

/-- **The harmonic solve in the new coordinates** (`V W = 1`): `solveR` with the resolvents
`W R V`. -/
@[tmio T, powerlib_foundation] theorem stabV_solveR {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W (solveR ν R m v) = solveR ν (fun m => W * R m * V) m (stabV W v) := by
  funext i; rcases i with a | y
  · rfl
  · simp only [stabV, solveR, Sum.elim_inr, mulVec_stab hVW]

/-- **The conjugation in the new coordinates** (`V W = 1`): `cjS Γ` becomes `cjS (W Γ V̄)`. -/
@[tmio T, powerlib_foundation] theorem stabV_cjS {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (Γ : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    stabV W (cjS Γ v) = cjS (W * Γ * V.map star) (stabV W v) := by
  have hs : (fun y => star ((W *ᵥ fun y => v (Sum.inr y)) y)) =
      W.map star *ᵥ fun y => star (v (Sum.inr y)) := by
    funext y; simp [Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm]
  have h1 : V.map star * W.map star = 1 := by
    ext i j
    have h := congrFun (congrFun hVW i) j
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, ← star_mul', ← star_sum, h, Matrix.one_apply]
    split_ifs <;> simp
  funext i; rcases i with a | y
  · rfl
  · simp only [stabV, cjS, Sum.elim_inr, Sum.elim_inl]
    rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h1,
      Matrix.mul_one]

/-- The leading coefficient has no stable part: `stabV W (c₀ m) = c₀ m`. -/
@[tmio T, powerlib_foundation] theorem stabV_c0 (W : Matrix Y Y ℂ) (m : ℤ) :
    stabV W (c0 m) = c0 m := by
  funext i; rcases i with a | y
  · rfl
  · have h : (fun y => c0 m (Sum.inr y)) = (0 : Y → ℂ) := by
      funext y; unfold c0; split_ifs <;> simp
    simp only [stabV, Sum.elim_inr, h, Matrix.mulVec_zero]
    unfold c0; split_ifs <;> simp

omit [DecidableEq Y] in
/-- A vector with no stable part, conjugated, has no stable part: `stabV W (cj v) = cj v` when
`stabV W v = v` comes from `v_y = 0`. -/
@[tmio T, powerlib_foundation] theorem stabV_cj (W : Matrix Y Y ℂ) (v : Fin 2 ⊕ Y → ℂ)
    (hv : ∀ y, v (Sum.inr y) = 0) : stabV W (cj v) = cj v := by
  have h : (fun y => cj v (Sum.inr y)) = (0 : Y → ℂ) := by
    funext y; simp [cj, hv]
  funext i; rcases i with a | y
  · rfl
  · simp only [stabV, Sum.elim_inr, h, Matrix.mulVec_zero]
    simp [cj, hv]

/-- **The conjugation of a basis closed under conjugation is a pairing**: if `V̄ = V Π`
(`W V = 1`), then `Γ = W V̄ = Π`; for a real eigenbasis `Γ = 1`. -/
@[tmio T, powerlib_foundation] theorem conj_pairing {V W Pm : Matrix Y Y ℂ} (hWV : W * V = 1)
    (hV : V.map star = V * Pm) : W * V.map star = Pm := by
  rw [hV, ← Matrix.mul_assoc, hWV, Matrix.one_mul]

end Stab

/-! ## The harmonics in the new coordinates -/

section Harmonics

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The harmonics `c₁`, `c₂`, `c₃` in the new coordinates** (`V W = 1`): `resC1m1`, …,
`resC3p3` of `(W R V, stab W V C, stab W V P, stab W V M)` are `stabV W` of those of
`(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC_low_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC1m1 ν R C P M) =
        resC1m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC1p1 ν R C P M) =
        resC1p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC1p3 ν R C P M) =
        resC1p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC2m3 ν R C P M) =
        resC2m3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC2m1 ν R C P M) =
        resC2m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC2p1 ν R C P M) =
        resC2p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC2p3 ν R C P M) =
        resC2p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC3m3 ν R C P M) =
        resC3m3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC3m1 ν R C P M) =
        resC3m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC3p1 ν R C P M) =
        resC3p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC3p3 ν R C P M) =
        resC3p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [resC1m1, resC1p1, resC1p3, resC2m3, resC2m1, resC2p1, resC2p3, resC3m3, resC3m1,
    resC3p1, resC3p3, stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab,
    toBlocks₂₂_stab, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
    mulVec_stab hVW, dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_neg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The harmonics `c₄(∓5)` in the new coordinates** (`V W = 1`): `resC4m5`, `resC4p5` of
`(W R V, stab W V C, stab W V P, stab W V M)` are `stabV W` of those of `(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC4_far_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC4m5 ν R C P M) =
        resC4m5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC4p5 ν R C P M) =
        resC4p5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  refine ⟨?_, ?_⟩ <;>
  simp only [resC4m5, resC4p5, stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab,
    colS_stab, toBlocks₂₂_stab, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil,
    mulVec_stab hVW, dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_neg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fifth-order harmonics in the new coordinates** (`V W = 1`): `resC5m3`, …, `resC5p3` of
`(W R V, W Γ V̄, stab W V C, stab W V P, stab W V M)` are `stabV W` of those of
`(R, Γ, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC5_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC5m3 ν R Γ C P M) = resC5m3 ν (fun m => W * R m * V) (W * Γ * V.map star)
        (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC5m1 ν R Γ C P M) = resC5m1 ν (fun m => W * R m * V) (W * Γ * V.map star)
        (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC5p1 ν R Γ C P M) = resC5p1 ν (fun m => W * R m * V) (W * Γ * V.map star)
        (stab W V C) (stab W V P) (stab W V M) ∧
      stabV W (resC5p3 ν R Γ C P M) = resC5p3 ν (fun m => W * R m * V) (W * Γ * V.map star)
        (stab W V C) (stab W V P) (stab W V M) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := resC_low_stab hVW ν R C P M
  obtain ⟨f1, f2⟩ := resC4_far_stab hVW ν R C P M
  have g1 : stabV W (resC4m3 ν R C P M) =
      resC4m3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) :=
    (resC4m3_stab hVW ν R C P M).symm
  have g2 : stabV W (resC4m1 ν R C P M) =
      resC4m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) :=
    (resC4m1_stab hVW ν R C P M).symm
  have g3 : stabV W (resC4p1 ν R C P M) =
      resC4p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) :=
    (resC4p1_stab hVW ν R C P M).symm
  have g4 : stabV W (resC4p3 ν R C P M) =
      resC4p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) :=
    (resC4p3_stab hVW ν R C P M).symm
  obtain ⟨a2, b2, a3, b3⟩ := res_stab hVW ν R C P M
  obtain ⟨a4, b4⟩ := res_stab4 hVW ν R C P M
  obtain ⟨a5, b5⟩ := res_stab5 hVW ν R C P M
  have z0 : stabV W (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
    rw [stabV_eq, Matrix.mulVec_zero]
  have zc : ∀ m : ℤ, stabV W (cj (c0 m)) = cj (c0 m) := fun m =>
    stabV_cj W _ fun y => by unfold c0; split_ifs <;> simp
  have zc' : stabV W (cj (0 : Fin 2 ⊕ Y → ℂ)) = cj 0 := stabV_cj W _ fun y => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [resC5m3, resC5m1, resC5p1, resC5p3, stabV_solveR hVW, stabV_sub, stabV_add,
    stabV_smul, stabV_mulVec hVW, stabV_cjS hVW, stabV_c0, zc, zc', z0, l1, l2, l3, l4, l5, l6,
    l7, l8, l9, l10, l11, f1, f2, g1, g2, g3, g4, a2, b2, a3, b3, a4, b4, a5, b5, stab_crit]

/-- **The sixth-order coefficients are invariant under a change of stable coordinates**: for
`V W = 1`, `resA6`, `resB6` of `(R, Γ, C, P, M)` and of
`(W R V, W Γ V̄, stab W V C, stab W V P, stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem res_stab6 {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA6 ν (fun m => W * R m * V) (W * Γ * V.map star) (stab W V C) (stab W V P)
        (stab W V M) = resA6 ν R Γ C P M ∧
      resB6 ν (fun m => W * R m * V) (W * Γ * V.map star) (stab W V C) (stab W V P)
        (stab W V M) = resB6 ν R Γ C P M := by
  obtain ⟨e1, e2, e3, e4⟩ := resC5_stab hVW ν R Γ C P M
  refine ⟨?_, ?_⟩
  · rw [resA6, resA6, ← e2, ← e3, ← e4, ← stabV_mulVec hVW, ← stabV_mulVec hVW,
      ← stabV_mulVec hVW, ← stabV_add, ← stabV_add]
    rfl
  · rw [resB6, resB6, ← e1, ← e2, ← e3, ← stabV_mulVec hVW, ← stabV_mulVec hVW,
      ← stabV_mulVec hVW, ← stabV_add, ← stabV_add]
    rfl

/-- **The sixth-order quantity is invariant under a change of stable coordinates**: for
`V W = 1`, `resSixthK` of `(R, Γ, C, P, M)` and of
`(W R V, W Γ V̄, stab W V C, stab W V P, stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem sixthK_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (Γ : Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resSixthK ν (fun m => W * R m * V) (W * Γ * V.map star) (stab W V C) (stab W V P)
        (stab W V M) = resSixthK ν R Γ C P M := by
  obtain ⟨e1, e2⟩ := res_stab6 hVW ν R Γ C P M
  obtain ⟨a2, b2, a3, b3⟩ := res_stab hVW ν R C P M
  obtain ⟨a4, b4⟩ := res_stab4 hVW ν R C P M
  obtain ⟨a5, b5⟩ := res_stab5 hVW ν R C P M
  rw [resSixthK, resSixthK, e1, e2, a2, b2, a3, b3, a4, b4, a5, b5, stab_crit, stab_crit]

end Harmonics

/-! ## Diagonalizable stable blocks -/

section Modal

/-- **The sixth-order coefficients for a diagonalizable stable block.** For real harmonic data
`D` with `A_s = V diag(λ) W` (`W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0`): `a₆ = aS D 6`,
`b₆ = bS D 6` are `resA6`, `resB6` with the diagonal resolvents `modalRes ν λ`, the conjugation
`Γ = W V̄` and the modal matrices in the eigenbasis `stab W V C`, …. -/
@[tmio T, powerlib_foundation] theorem coeffs6_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 6 = resA6 D.ν (modalRes D.ν lam) (W * V.map star) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) ∧
      bS D 6 = resB6 D.ν (modalRes D.ν lam) (W * V.map star) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨h1, h2⟩ := coeffs6_resolvent_form D hC hP
  obtain ⟨e1, e2⟩ := res_stab6 (mul_eq_one_comm.mp hWV) D.ν D.res 1 D.C D.Ap D.Am
  rw [res_conj_modal D hWV hAs hlam, Matrix.mul_one] at e1 e2
  exact ⟨h1.trans e1.symm, h2.trans e2.symm⟩

/-- **The sixth-order quantity for a diagonalizable stable block** (hypotheses of
`coeffs6_modal`): `harmK D 5` is `resSixthK` of the diagonal resolvents, `Γ = W V̄` and the modal
matrices in the eigenbasis. -/
@[tmio T, powerlib_foundation] theorem sixthK_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 5 = resSixthK D.ν (modalRes D.ν lam) (W * V.map star) (stab W V D.C)
      (stab W V D.Ap) (stab W V D.Am) := by
  have e := sixthK_stab (mul_eq_one_comm.mp hWV) D.ν D.res 1 D.C D.Ap D.Am
  rw [res_conj_modal D hWV hAs hlam, Matrix.mul_one] at e
  rw [sixthK_resolvent_form D hC hP, e]

/-- **The sixth-order quantity of a block core with a diagonalizable stable block.** With
`A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ ≠ 0`): `harmK 5` of the core is `resSixthK` of
`modalRes (ω/2) λ`, `Γ = W V̄` and `stab W V (coreC s d B)`, `stab W V (coreP A)`,
`stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_sixth_modal (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 5 =
      resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact sixthK_modal _ hWV hAs hlam (coreC_star s d B) (coreP_star A)

/-- **A block core with a diagonalizable stable block on its fifth-order boundary, decided by the
modal form.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V diag(λ) W` (`W V = 1`,
`Re λᵢ < 0`), on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the modal
`resThirdK = resFourthK = resFifthK = 0` at `(ω/2, modalRes (ω/2) λ, stab W V (coreC s d B),
stab W V (coreP A), stab W V (coreP Ā))`: the sign of the modal `resSixthK` (with `Γ = W V̄`)
decides — positive puts every Floquet multiplier inside the unit circle, negative gives Floquet
instability, for all small `ε > 0`. The size of the effect is the same modal form: `κ_j = 0` for
`j < 5`, `κ₅ = T resSixthK/(2(shiftRe B − s))` (`T = 2π/ω`), and there is `K ≥ 0` such that for
all small `ε > 0` the monodromy has a real eigenvalue within `K ε⁷` of
`−1 − (T resSixthK/(2(shiftRe B − s))) ε⁶` (`ModalSixthOrder.resolvent_sixth_order`,
`ModalSixthOrder.resolvent_sixth_kappa`, `ModalSixthOrder.resolvent_sixth_multiplier`,
`core_sixth_modal`). -/
@[tmio T, powerlib_foundation] theorem modal_sixth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk5 : resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0) :
    (0 < resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) ∧
      (∀ j < 5, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
      BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 5 =
        2 * Real.pi / ω * resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star)
          (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * (shiftRe B - s)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
        (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
          Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
            0 ∧
        |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star)
            (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
            (2 * (shiftRe B - s)) * ε ^ 6)| ≤ K * ε ^ 7 := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2, (core_modal s d ω hWV hAs hl A B).2]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form s d ω As A B, core_fourth_modal s d ω hWV hAs hl A B]
    exact hk4
  have hk5' : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fifth_resolvent_form s d ω As A B, core_fifth_modal s d ω hWV hAs hl A B]
    exact hk5
  have h := resolvent_sixth_order hω As A B hρ hs hb hm hk' hk4' hk5'
  have hκ := resolvent_sixth_kappa hω As A B hρ hs hb hm hk' hk4' hk5'
  have hμ := resolvent_sixth_multiplier hω As A B hρ hs hb hm hk' hk4' hk5'
  rw [← core_sixth_resolvent_form s d ω As A B, core_sixth_modal s d ω hWV hAs hl A B] at h hκ hμ
  exact ⟨h.1, h.2, hκ.1, hκ.2, hμ⟩

end Modal

/-! ## Stable blocks in Jordan form -/

section Jordan

/-- **The sixth-order coefficients for a stable block in Jordan form.** For real harmonic data
`D` with `A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
`Re λᵢ ≠ 0`): `a₆ = aS D 6`, `b₆ = bS D 6` are `resA6`, `resB6` with the Jordan resolvents
`jordanRes ν λ N q`, the conjugation `Γ = W V̄` and the modal matrices in the Jordan basis
`stab W V C`, …. -/
@[tmio T, powerlib_foundation] theorem coeffs6_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 6 = resA6 D.ν (jordanRes D.ν lam N q) (W * V.map star) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) ∧
      bS D 6 = resB6 D.ν (jordanRes D.ν lam N q) (W * V.map star) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨h1, h2⟩ := coeffs6_resolvent_form D hC hP
  obtain ⟨e1, e2⟩ := res_stab6 (mul_eq_one_comm.mp hWV) D.ν D.res 1 D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN, Matrix.mul_one] at e1 e2
  exact ⟨h1.trans e1.symm, h2.trans e2.symm⟩

/-- **The sixth-order quantity for a stable block in Jordan form** (hypotheses of
`coeffs6_jordan`): `harmK D 5` is `resSixthK` of the Jordan resolvents, `Γ = W V̄` and the modal
matrices in the Jordan basis. -/
@[tmio T, powerlib_foundation] theorem sixthK_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 5 = resSixthK D.ν (jordanRes D.ν lam N q) (W * V.map star) (stab W V D.C)
      (stab W V D.Ap) (stab W V D.Am) := by
  have e := sixthK_stab (mul_eq_one_comm.mp hWV) D.ν D.res 1 D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN, Matrix.mul_one] at e
  rw [sixthK_resolvent_form D hC hP, e]

/-- **The sixth-order quantity of a block core with a stable block in Jordan form.** With
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ ≠ 0`):
`harmK 5` of the core is `resSixthK` of `jordanRes (ω/2) λ N q`, `Γ = W V̄` and
`stab W V (coreC s d B)`, `stab W V (coreP A)`, `stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_sixth_jordan (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 5 =
      resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact sixthK_jordan _ hWV hAs hlam hc hN (coreC_star s d B) (coreP_star A)

/-- **A block core with a stable block in Jordan form on its fifth-order boundary, decided by the
Jordan form.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`), on the first-order boundary
`(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the Jordan-form
`resThirdK = resFourthK = resFifthK = 0` at `(ω/2, jordanRes (ω/2) λ N q, stab W V (coreC s d B),
stab W V (coreP A), stab W V (coreP Ā))`: the sign of the Jordan-form `resSixthK` (with `Γ = W V̄`)
decides — positive puts every Floquet multiplier inside the unit circle, negative gives Floquet
instability, for all small `ε > 0`. The size of the effect is the same Jordan form: `κ_j = 0` for
`j < 5`, `κ₅ = T resSixthK/(2(shiftRe B − s))` (`T = 2π/ω`), and there is `K ≥ 0` such that for
all small `ε > 0` the monodromy has a real eigenvalue within `K ε⁷` of
`−1 − (T resSixthK/(2(shiftRe B − s))) ε⁶` (`ModalSixthOrder.resolvent_sixth_order`,
`ModalSixthOrder.resolvent_sixth_kappa`, `ModalSixthOrder.resolvent_sixth_multiplier`,
`core_sixth_jordan`). -/
@[tmio T, powerlib_foundation] theorem jordan_sixth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ}
    (hWV : W * V = 1) (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk5 : resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) ∧
      (∀ j < 5, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
      BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 5 =
        2 * Real.pi / ω * resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star)
          (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * (shiftRe B - s)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
        (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
          Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
            0 ∧
        |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star)
            (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
            (2 * (shiftRe B - s)) * ε ^ 6)| ≤ K * ε ^ 7 := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω)
    (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2, (core_jordan s d ω hWV hAs hl hc hN A B).2.1]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form s d ω As A B, (core_jordan s d ω hWV hAs hl hc hN A B).2.2]
    exact hk4
  have hk5' : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fifth_resolvent_form s d ω As A B, core_fifth_jordan s d ω hWV hAs hl hc hN A B]
    exact hk5
  have h := resolvent_sixth_order hω As A B hρ hs hb hm hk' hk4' hk5'
  have hκ := resolvent_sixth_kappa hω As A B hρ hs hb hm hk' hk4' hk5'
  have hμ := resolvent_sixth_multiplier hω As A B hρ hs hb hm hk' hk4' hk5'
  rw [← core_sixth_resolvent_form s d ω As A B,
    core_sixth_jordan s d ω hWV hAs hl hc hN A B] at h hκ hμ
  exact ⟨h.1, h.2, hκ.1, hκ.2, hμ⟩

end Jordan

/-! ## Physical coordinates -/

section Physical

/-- **The sixth-order verdict and critical multiplier in physical coordinates for a diagonalizable
stable block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`),
`A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P`, on the first-order
boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`, with `blockMixed 0 0 ω A_s A B = 0`
and the modal `resThirdK = resFourthK = resFifthK = 0` at `(ω/2, modalRes (ω/2) λ,
stab W V (coreC 0 0 B), stab W V (coreP A), stab W V (coreP Ā))`. Then, for all small `ε > 0`,
for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: the modal `resSixthK > 0` (with `Γ = W V̄`) puts every
Floquet multiplier inside the unit circle, `resSixthK < 0` gives Floquet instability, and there
is a real multiplier `μ_c = −1 − (T resSixthK/(2 shiftRe B)) ε⁶ + O(ε⁷)` (`T = 2π/ω`;
`ModalSixthOrder.physical_resolvent_sixth_order`, `core_sixth_modal`). -/
@[tmio T, powerlib_foundation] theorem physical_modal_sixth_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk5 : resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (modalRes (ω / 2) lam) (W * V.map star)
          (stab W V (coreC 0 0 B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * shiftRe B) * ε ^ 6)| ≤ K * ε ^ 7 := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2, (core_modal 0 0 ω hWV hAs hl A B).2]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form 0 0 ω As A B, core_fourth_modal 0 0 ω hWV hAs hl A B]
    exact hk4
  have hk5' : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fifth_resolvent_form 0 0 ω As A B, core_fifth_modal 0 0 ω hWV hAs hl A B]
    exact hk5
  have h := physical_resolvent_sixth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk' hk4'
    hk5'
  rwa [← core_sixth_resolvent_form 0 0 ω As A B, core_sixth_modal 0 0 ω hWV hAs hl A B] at h

/-- **The sixth-order verdict and critical multiplier in physical coordinates for a stable block
in Jordan form.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`),
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`),
`A = Q A₁ P`, `B = Q A₀' P`, on the first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`,
`shiftRe B < 0`, with `blockMixed 0 0 ω A_s A B = 0` and the Jordan-form
`resThirdK = resFourthK = resFifthK = 0` at `(ω/2, jordanRes (ω/2) λ N q, stab W V (coreC 0 0 B),
stab W V (coreP A), stab W V (coreP Ā))`. Then, for all small `ε > 0`, for
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: the Jordan-form `resSixthK > 0` (with `Γ = W V̄`) puts every
Floquet multiplier inside the unit circle, `resSixthK < 0` gives Floquet instability, and there
is a real multiplier `μ_c = −1 − (T resSixthK/(2 shiftRe B)) ε⁶ + O(ε⁷)` (`T = 2π/ω`;
`ModalSixthOrder.physical_resolvent_sixth_order`, `core_sixth_jordan`). -/
@[tmio T, powerlib_foundation] theorem physical_jordan_sixth_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ}
    (hWV : W * V = 1) (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk5 : resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resSixthK (ω / 2) (jordanRes (ω / 2) lam N q) (W * V.map star)
          (stab W V (coreC 0 0 B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * shiftRe B) * ε ^ 6)| ≤ K * ε ^ 7 := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω)
    (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2, (core_jordan 0 0 ω hWV hAs hl hc hN A B).2.1]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form 0 0 ω As A B, (core_jordan 0 0 ω hWV hAs hl hc hN A B).2.2]
    exact hk4
  have hk5' : resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fifth_resolvent_form 0 0 ω As A B, core_fifth_jordan 0 0 ω hWV hAs hl hc hN A B]
    exact hk5
  have h := physical_resolvent_sixth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk' hk4'
    hk5'
  rwa [← core_sixth_resolvent_form 0 0 ω As A B, core_sixth_jordan 0 0 ω hWV hAs hl hc hN A B] at h

end Physical

end powerlib.ParametricResonance.ModalSixthModes
