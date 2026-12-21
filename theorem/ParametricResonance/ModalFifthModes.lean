import theorem.ParametricResonance.ModalFifthOrder

/-! # Block cores at fifth order: Jordan and diagonalizable stable blocks, sums over the modes

`ModalFifthOrder` writes the fifth-order coefficients `a₅`, `b₅` and the fifth-order quantity
`harmK 4` of a block core through the resolvents `R(m) = (jmν − A_s)⁻¹` of its stable block
(`ModalFifthOrder.resA5`, `resB5`, `resFifthK`), for every real `A_s`. This file gives the forms
for a stable block in Jordan form `A_s = V (diag(λ) + N) W` and, as their case `N = 0`, `q = 1`,
for a diagonalizable `A_s = V diag(λ) W`, as `ModalFourthOrder` does at fourth order.

* Change of stable coordinates (`resC4m3_stab`, `resC4m1_stab`, `resC4p1_stab`, `resC4p3_stab`,
  `res_stab5`). For `V W = 1` the fourth-order harmonics of
  `(W R V, stab W V C, stab W V P, stab W V M)` are `ModalThirdOrder.stabV W` (the stable part
  `y ↦ W y`) of those of `(R, C, P, M)`, and `resA5`, `resB5` are invariant.
* The coefficients for a stable block in Jordan form (`coeffs5_jordan`, `fifthK_jordan`,
  `core_fifth_jordan`) and for a diagonalizable block (`coeffs5_modal`, `fifthK_modal`,
  `core_fifth_modal`): `a₅`, `b₅` and `harmK 4` are `resA5`, `resB5`, `resFifthK` of the Jordan
  resolvents `ModalThirdOrder.jordanRes ν λ N q`, resp. the diagonal resolvents
  `ModalThirdOrder.modalRes ν λ`, and the modal matrices `ModalThirdOrder.stab W V C`, …; the
  words of `resA5`, `resB5` through diagonal resolvents are finite sums over the modes
  (`ModalFourthOrder.pathW_modalRes_runWord`).
* Verdicts (`modal_fifth_order`, in physical coordinates `physical_modal_fifth_order`): for
  `A_s = V diag(λ) W`, `Re λᵢ < 0`, on the first-order boundary with
  `BlockCoreClosedForm.blockMixed = 0` and the modal `ModalThirdOrder.resThirdK = 0`,
  `ModalFourthOrder.resFourthK = 0`, the sign of the modal sum `resFifthK` decides (inside the
  unit circle / Floquet unstable, all small `ε > 0`); the same modal sum gives the frame exponent
  `κ₄ = T resFifthK/(2(shiftRe B − s))` and the critical multiplier
  `−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵ + O(ε⁶)`, in physical coordinates
  `−1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with real harmonic data;
  `A_s = V (diag(λ) + N) W` with `W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, complex `λᵢ`,
  `Re λᵢ ≠ 0`, in particular `A_s = V diag(λ) W` (the verdicts: `Re λᵢ < 0`, `ω > 0`,
  `T = 2π/ω`, all sufficiently small `ε > 0`).
* The verdicts for stable blocks in Jordan form and the combined Jordan word sums at fifth order:
  `JordanFifthOrder`.
* Sixth order: `ModalSixthModes` (diagonalizable and Jordan stable blocks, the verdict, `κ₅` and
  the critical multiplier); path words of every length as sums over the modes:
  `ModalFourthOrder.pathW_modalRes_runWord`, `ModalFourthOrder.pathW_jordanRes_runWord`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the explicit mode sums at fifth order, left open in
`theorem/ParametricResonance/ModalFifthOrder.lean`, Scope);
`ModalFifthOrder.coeffs5_resolvent_form`, `ModalFifthOrder.fifthK_resolvent_form`,
`ModalFifthOrder.core_fifth_resolvent_form`, `ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`,
`ModalFifthOrder.resolvent_fifth_order`, `ModalFifthOrder.physical_resolvent_fifth_order`,
`ModalFourthOrder.res_stab4`, `ModalThirdOrder.mulVec_stab`, `ModalThirdOrder.dot_stab`,
`ModalThirdOrder.stabV_mulVec`, `ModalThirdOrder.res_conj_jordan`,
`ModalThirdOrder.jordanRes_zero_one`, `ModalThirdOrder.spectralRadius_expS_modal`
(`theorem/ParametricResonance/ModalFifthOrder.lean`,
`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `resC4m3_stab`, `resC4m1_stab`, `resC4p1_stab`, `resC4p3_stab`, `res_stab5` — the change of
  stable coordinates.
* `coeffs5_jordan`, `fifthK_jordan`, `core_fifth_jordan` — stable blocks in Jordan form.
* `coeffs5_modal`, `fifthK_modal`, `core_fifth_modal` — diagonalizable stable blocks.
* `modal_fifth_order`, `physical_modal_fifth_order` — the verdicts, `κ₄` and the critical
  multiplier.

Corrections.
None: an extension (the modal sums of `ModalFifthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthModes

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open BlockAllOrdersHarmonic (aS bS)
open AllOrdersIdentification (harmK)
open ModalThirdOrder
open ModalFourthOrder (pathW resFourthK res_stab4 core_fourth_resolvent_form core_fourth_modal)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3)
open ModalFifthOrder (resA5 resB5 resFifthK coeffs5_resolvent_form fifthK_resolvent_form
  core_fifth_resolvent_form resolvent_fifth_order resolvent_fifth_kappa resolvent_fifth_multiplier
  physical_resolvent_fifth_order)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Change of stable coordinates -/

section Stab

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-3)` in the eigenbasis** (`V W = 1`): `resC4m3` of
`(W R V, stab W V C, stab W V P, stab W V M)` is `stabV W` of `resC4m3` of `(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC4m3_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC4m3 ν R C P M) =
      resC4m3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  rw [resC4m3, resC4m3]
  simp only [stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(-1)` in the eigenbasis** (`V W = 1`): `resC4m1` of
`(W R V, stab W V C, stab W V P, stab W V M)` is `stabV W` of `resC4m1` of `(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC4m1_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC4m1 ν R C P M) =
      resC4m1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  rw [resC4m1, resC4m1]
  simp only [stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(1)` in the eigenbasis** (`V W = 1`): `resC4p1` of
`(W R V, stab W V C, stab W V P, stab W V M)` is `stabV W` of `resC4p1` of `(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC4p1_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC4p1 ν R C P M) =
      resC4p1 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  rw [resC4p1, resC4p1]
  simp only [stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The fourth-order harmonic `c₄(3)` in the eigenbasis** (`V W = 1`): `resC4p3` of
`(W R V, stab W V C, stab W V P, stab W V M)` is `stabV W` of `resC4p3` of `(R, C, P, M)`. -/
@[tmio T, powerlib_foundation] theorem resC4p3_stab {V W : Matrix Y Y ℂ} (hVW : V * W = 1)
    (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    stabV W (resC4p3 ν R C P M) =
      resC4p3 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) := by
  rw [resC4p3, resC4p3]
  simp only [stabV, Sum.elim_inl, Sum.elim_inr, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab,
    path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW,
    dot_stab hVW, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **The fifth-order coefficients are invariant under a change of stable coordinates**: for
`V W = 1`, `resA5`, `resB5` of `(R, C, P, M)` and of `(W R V, stab W V C, stab W V P,
stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem res_stab5 {V W : Matrix Y Y ℂ} (hVW : V * W = 1) (ν : ℝ)
    (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resA5 ν R C P M ∧
      resB5 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resB5 ν R C P M := by
  refine ⟨?_, ?_⟩
  · rw [resA5, resA5, ← resC4p1_stab hVW, ← resC4m1_stab hVW, ← resC4p3_stab hVW,
      ← stabV_mulVec hVW, ← stabV_mulVec hVW, ← stabV_mulVec hVW, ← stabV_add, ← stabV_add]
    rfl
  · rw [resB5, resB5, ← resC4m1_stab hVW, ← resC4m3_stab hVW, ← resC4p1_stab hVW,
      ← stabV_mulVec hVW, ← stabV_mulVec hVW, ← stabV_mulVec hVW, ← stabV_add, ← stabV_add]
    rfl

end Stab

/-! ## Jordan and diagonalizable stable blocks -/

section Modal

/-- **The fifth-order coefficients for a stable block in Jordan form** (hypotheses of
`ModalThirdOrder.coeffs_jordan`): `a₅ = aS D 5`, `b₅ = bS D 5` are `ModalFifthOrder.resA5`,
`resB5` with the Jordan resolvents `jordanRes ν λ N q` and the modal matrices `stab W V C`, …;
every path word is then a finite sum over the modes with poles of order up to the chain lengths
(`ModalFourthOrder.pathW_jordanRes_runWord`; with `N` commuting with `diag(λ)` the combined powers
of `JordanFifthOrder.pathW_jordanRes_RKRKRKR`, … and of the words through at most three
resolvents of `JordanStableBlock`). -/
@[tmio T, powerlib_foundation] theorem coeffs5_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 5 = resA5 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      bS D 5 = resB5 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨h1, h2⟩ := coeffs5_resolvent_form D hC hP
  obtain ⟨e1, e2⟩ := res_stab5 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e1 e2
  exact ⟨h1.trans e1.symm, h2.trans e2.symm⟩

/-- **The fifth-order quantity for a stable block in Jordan form** (hypotheses of
`coeffs5_jordan`): `harmK D 4` is `resFifthK` of the Jordan resolvents and the modal matrices in
the Jordan basis. -/
@[tmio T, powerlib_foundation] theorem fifthK_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 4 = resFifthK D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
      (stab W V D.Am) := by
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  obtain ⟨e6, e7⟩ := res_stab4 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  obtain ⟨e8, e9⟩ := res_stab5 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5 e6 e7 e8 e9
  rw [fifthK_resolvent_form D hC hP, resFifthK, resFifthK, e2, e3, e4, e5, e6, e7, e8, e9,
    stab_crit, stab_crit]

/-- **The fifth-order quantity of a block core with a stable block in Jordan form.** With
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ ≠ 0`):
`harmK 4` of the core is `resFifthK` of `jordanRes (ω/2) λ N q` and `stab W V (coreC s d B)`,
`stab W V (coreP A)`, `stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_fifth_jordan (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 4 =
      resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact fifthK_jordan _ hWV hAs hlam hc hN (coreC_star s d B) (coreP_star A)

/-- **The fifth-order coefficients for a diagonalizable stable block, as sums over its modes.**
For real harmonic data `D` with `A_s = V diag(λ) W` (`W V = 1`, complex `λᵢ`, `Re λᵢ ≠ 0`):
`a₅ = aS D 5`, `b₅ = bS D 5` are `resA5`, `resB5` with the diagonal resolvents `modalRes ν λ` and
the modal matrices in the eigenbasis `stab W V C`, … (every path word is then a finite sum over
the modes, `ModalFourthOrder.pathW_modalRes_runWord`); `coeffs5_jordan` with `N = 0`,
`q = 1`. -/
@[tmio T, powerlib_foundation] theorem coeffs5_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 5 = resA5 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      bS D 5 = resB5 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact coeffs5_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP

/-- **The fifth-order quantity for a diagonalizable stable block** (hypotheses of
`coeffs5_modal`): `harmK D 4` is `resFifthK` of the diagonal resolvents and the modal matrices in
the eigenbasis. -/
@[tmio T, powerlib_foundation] theorem fifthK_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 4 = resFifthK D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap)
      (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact fifthK_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP

/-- **The fifth-order quantity of a block core with a diagonalizable stable block, as a sum over
its modes.** With `A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ ≠ 0`): `harmK 4` of the core is
`resFifthK` of `modalRes (ω/2) λ` and `stab W V (coreC s d B)`, `stab W V (coreP A)`,
`stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_fifth_modal (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 4 =
      resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) := by
  rw [← jordanRes_zero_one]
  exact core_fifth_jordan s d ω hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) A B

/-- **A block core with a diagonalizable stable block on its fourth-order boundary, decided by
sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V diag(λ) W`
(`W V = 1`, `Re λᵢ < 0`), on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² =
|g/2|²`, `s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the modal
`ModalThirdOrder.resThirdK = 0`, `ModalFourthOrder.resFourthK = 0` at
`(ω/2, modalRes (ω/2) λ, stab W V (coreC s d B), stab W V (coreP A), stab W V (coreP Ā))`: the
sign of the modal sum `resFifthK` at the same data decides — positive puts every Floquet
multiplier inside the unit circle, negative gives Floquet instability, for all small `ε > 0`.
The size of the effect is the same modal sum: the frame exponents `κ_j` vanish for `j < 4`,
`κ₄ = T resFifthK/(2(shiftRe B − s))` (`T = 2π/ω`), and there is `K ≥ 0` such that for all small
`ε > 0` the monodromy has a real eigenvalue within `K ε⁶` of
`−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵` (`ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`, `core_fifth_modal`). -/
@[tmio T, powerlib_foundation] theorem modal_fifth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) ∧
      (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
      BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 4 =
        2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) / (2 * (shiftRe B - s)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
        (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
          Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
            0 ∧
        |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam)
            (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
            (2 * (shiftRe B - s)) * ε ^ 5)| ≤ K * ε ^ 6 := by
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
  have h := resolvent_fifth_order hω As A B hρ hs hb hm hk' hk4'
  have hκ := resolvent_fifth_kappa hω As A B hρ hs hb hm hk' hk4'
  have hμ := resolvent_fifth_multiplier hω As A B hρ hs hb hm hk' hk4'
  rw [← core_fifth_resolvent_form s d ω As A B, core_fifth_modal s d ω hWV hAs hl A B] at h hκ hμ
  exact ⟨h.1, h.2, hκ.1, hκ.2, hμ⟩

end Modal

/-! ## Physical coordinates -/

section Physical

open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The fifth-order verdict and critical multiplier in physical coordinates for a
diagonalizable stable block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`),
`A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P`, on the first-order
boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`, with
`blockMixed 0 0 ω A_s A B = 0` and the modal `resThirdK = resFourthK = 0` at
`(ω/2, modalRes (ω/2) λ, stab W V (coreC 0 0 B), stab W V (coreP A), stab W V (coreP Ā))`. Then,
for all small `ε > 0`, for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: the modal sum `resFifthK > 0` at the
same data puts every Floquet multiplier inside the unit circle, `resFifthK < 0` gives Floquet
instability, and there is a real multiplier `μ_c = −1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`
(`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem physical_modal_fifth_order {ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resFifthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (modalRes (ω / 2) lam)
          (stab W V (coreC 0 0 B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * shiftRe B) * ε ^ 5)| ≤ K * ε ^ 6 := by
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
  have h := physical_resolvent_fifth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk' hk4'
  rwa [← core_fifth_resolvent_form 0 0 ω As A B, core_fifth_modal 0 0 ω hWV hAs hl A B] at h

end Physical

end powerlib.ParametricResonance.ModalFifthModes
