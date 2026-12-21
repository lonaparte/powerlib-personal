import theorem.ParametricResonance.ModalFifthHarmonicsNeg
import theorem.ParametricResonance.ModalFifthHarmonicsPos
import theorem.ParametricResonance.AllOrdersIdentification

/-! # Block cores at fifth order: the coefficients in resolvent form for every stable block

`AllOrdersIdentification.core_all_orders_harmonic` decides a block core
`BlockAveraging.fullN s d ω A_s A B 0 ε` on its fourth-order boundary (`|a₁| = |b₁|`,
`Re a₁ < 0`, `harmK 1 = harmK 2 = harmK 3 = 0`) by the sign of
`harmK 4 = 2 Re(ā₁a₅ − b̄₁b₅) + 2 Re(ā₂a₄ − b̄₂b₄) + |a₃|² − |b₃|²`, through the coefficients
`a₅ = (lin c₄)(1)_p`, `b₅ = (lin c₄)(−1)_q` of the harmonic recursion
(`BlockAllOrdersHarmonic.aS D 5`, `bS D 5`). `ThreeStateFifthOrderGeneral` evaluates them for one
real stable mode. This file evaluates them for every stable block, where the scalar resolvents
`(jmν − l)⁻¹` become the matrices `R(m) = (jmν − A_s)⁻¹` (`HData.res`), as `ModalFourthOrder`
does at fourth order.

* The coefficients (`resA5`, `resB5`, `coeffs5_resolvent_form`): `a₅` and `b₅` are the pair
  projections at `±1` of `lin c₄`, with the fourth-order harmonics `c₄(m)` in resolvent form
  (`ModalFifthHarmonicsNeg.resC4m3`, `resC4m1`, `ModalFifthHarmonicsPos.resC4p1`, `resC4p3`):
  `a₅ = (C c₄(1) + A₊ c₄(−1) + A₋ c₄(3))_p` and `b₅ = (C c₄(−1) + A₊ c₄(−3) + A₋ c₄(1))_q`, a
  polynomial in the critical entries, `(jν)⁻¹` and path words through at most four resolvents
  at `m = −5, …, 5`; each monomial carries four inverse frequencies.
* The fifth-order quantity (`resFifthK`, `fifthK_resolvent_form`, `core_fifth_resolvent_form`):
  `harmK D 4 = resFifthK D.ν D.res D.C D.Ap D.Am`, and for the block core with the resolvents of
  `A_s` and the modal matrices `ModalThirdOrder.coreC s d B`, `coreP A`, `coreP Ā`.
* The verdict (`resolvent_fifth_order`): for every stable block with `ρ(e^{TA_s}) < 1`, on the
  first-order boundary of `BlockCoreClosedForm.block_boundary` with
  `BlockCoreClosedForm.blockMixed = 0`, `ModalThirdOrder.resThirdK = 0` and
  `ModalFourthOrder.resFourthK = 0`, `resFifthK > 0` gives every Floquet multiplier inside the
  unit circle and `resFifthK < 0` Floquet instability, for all small `ε > 0`.
* The size of the effect (`resolvent_fifth_kappa`, `resolvent_fifth_multiplier`): on the same
  boundary the Taylor coefficients `κⱼ` of the critical exponent vanish for `j < 4`,
  `κ₄ = T resFifthK/(2(shiftRe B − s))`, and the critical multiplier is
  `−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵ + O(ε⁶)` (`T = 2π/ω`).
* Physical coordinates (`physical_resolvent_fifth_order`): for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
  with `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `A = Q A₁ P`, `B = Q A₀' P` (`s = d = 0`), the
  same sign decides and the critical multiplier is `−1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with real harmonic data; any
  real `A_s` and any `ν` (Lean's matrix inverse, as in `ModalThirdOrder`); the verdicts for
  `ω > 0`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, and all sufficiently small `ε > 0`; physical systems with
  real modal coordinates `P Q = Q P = 1` on any finite state space `X`.
* `resA5`, `resB5` are stated as pair projections of the fourth-order harmonics; as one expanded
  sum of path words: `ModalFifthExpandedA.resA5_expanded`, `ModalFifthExpandedB.resB5_expanded`
  (three parts), with like terms combined: `ModalFifthMergedA.resA5_merged`,
  `ModalFifthMergedB.resB5_merged`.
* At one real stable mode `resFifthK` is `ThreeStateFifthOrderGeneral.closedFifthK`:
  `ModalFifthOneMode.resFifthK_one_mode`.
* Explicit sums over the modes at fifth order: `ModalFifthModes` (diagonalizable blocks,
  `ModalFifthModes.modal_fifth_order`) and `JordanFifthOrder` (Jordan blocks,
  `JordanFifthOrder.jordan_fifth_order`).
* Sixth order in resolvent form: `ModalSixthOrder` (`ModalSixthOrder.resolvent_sixth_order`).
* Not covered: seventh and higher orders in resolvent form (every order is decided through
  `AllOrdersIdentification.harmK` with `a_k`, `b_k` from the recursion
  `BlockAllOrdersHarmonic.cS`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fifth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ModalFourthOrder.lean`, Scope);
`AllOrdersIdentification.core_all_orders_harmonic`, `AllOrdersIdentification.frameKappa_harmonic`,
`AllOrdersIdentification.core_critical_multiplier_harmonic`,
`AllOrdersIdentification.physical_all_orders_harmonic`, `BlockAllOrdersHarmonic.cS_low`,
`ModalFourthOrder.core_fourth_resolvent_form`, `ModalThirdOrder.core_resolvent_form`
(`theorem/ParametricResonance/AllOrdersIdentification.lean`,
`theorem/ParametricResonance/ModalFourthOrder.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `resA5`, `resB5`, `coeffs5_resolvent_form` — the fifth-order coefficients in resolvent form.
* `resFifthK`, `fifthK_resolvent_form`, `core_fifth_resolvent_form` — the fifth-order quantity.
* `resolvent_fifth_order` — the verdict.
* `resolvent_fifth_kappa`, `resolvent_fifth_multiplier` — the critical exponent and multiplier.
* `physical_resolvent_fifth_order` — the verdict and the multiplier in physical coordinates.

Corrections.
None: an extension (the fifth order of `ModalFourthOrder`, the larger stable blocks of
`ThreeStateFifthOrderGeneral`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFifthOrder

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (a4 b4 c4)
open BlockAllOrdersHarmonic (aS bS cS cS_low)
open AllOrdersIdentification (harmK harmK_low harmK_eq)
open ModalThirdOrder
open ModalFourthOrder (resA4 resB4 resFourthK coeffs4_resolvent_form core_fourth_resolvent_form)
open ModalFifthHarmonicsNeg (resC4m3 resC4m1 c4_m3 c4_m1)
open ModalFifthHarmonicsPos (resC4p1 resC4p3 c4_p1 c4_p3)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The fifth-order coefficients in resolvent form -/

/-- **The fifth-order shift `a₅` in resolvent form**: the pair projection
`(C c₄(1) + A₊ c₄(−1) + A₋ c₄(3))_p` of `lin c₄` at `1`, with the fourth-order harmonics
`resC4p1`, `resC4m1`, `resC4p3`; a polynomial in the critical entries, `(jν)⁻¹` and path words
through at most four resolvents. -/
def resA5 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (C *ᵥ resC4p1 ν R C P M + P *ᵥ resC4m1 ν R C P M + M *ᵥ resC4p3 ν R C P M) ip

/-- **The fifth-order pump `b₅` in resolvent form**: the pair projection
`(C c₄(−1) + A₊ c₄(−3) + A₋ c₄(1))_q` of `lin c₄` at `−1`, with the fourth-order harmonics
`resC4m1`, `resC4m3`, `resC4p1`. -/
def resB5 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℂ :=
  (C *ᵥ resC4m1 ν R C P M + P *ᵥ resC4m3 ν R C P M + M *ᵥ resC4p1 ν R C P M) iq

/-- **The fifth-order harmonic coefficients in resolvent form, for every stable block.** For
harmonic data `D` on `Fin 2 ⊕ Y` (any finite `Y`, any real `A_s`) whose modal matrices come from
a real system (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`): `a₅ = aS D 5`
and `b₅ = bS D 5` are `resA5`, `resB5` of `(ν, R, C, P, M) = (D.ν, D.res, D.C, D.Ap, D.Am)`, with
the matrix resolvents `R(m) = (jmν − A_s)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem coeffs5_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    aS D 5 = resA5 D.ν D.res D.C D.Ap D.Am ∧ bS D 5 = resB5 D.ν D.res D.C D.Ap D.Am := by
  have e4 := (cS_low D).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [show aS D 5 = D.lin (cS D 4) 1 (Sum.inl 0) from rfl, e4, HData.lin]
    simp only [Int.reduceSub, Int.reduceAdd]
    rw [c4_p1 D hC hP, c4_m1 D hC hP, c4_p3 D hC hP, resA5]
  · rw [show bS D 5 = D.lin (cS D 4) (-1) (Sum.inl 1) from rfl, e4, HData.lin]
    simp only [Int.reduceSub, Int.reduceAdd]
    rw [c4_m1 D hC hP, c4_m3 D hC hP, c4_p1 D hC hP, resB5]

/-- **The fifth-order quantity in resolvent form**:
`2 Re(ā₁a₅ − b̄₁b₅) + 2 Re(ā₂a₄ − b̄₂b₄) + |a₃|² − |b₃|²` with `a₁ = C_pp`, `b₁ = M_qp`, `a₂ … b₃`
of `ModalThirdOrder`, `a₄`, `b₄` of `ModalFourthOrder` and `a₅`, `b₅` of `resA5`, `resB5`. -/
def resFifthK (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℝ :=
  2 * (star (C ip ip) * resA5 ν R C P M - star (M iq ip) * resB5 ν R C P M).re +
    2 * (star (resA2 ν R C P M) * resA4 ν R C P M - star (resB2 ν R C P M) * resB4 ν R C P M).re +
    (‖resA3 ν R C P M‖ ^ 2 - ‖resB3 ν R C P M‖ ^ 2)

/-- **The fifth-order quantity of the harmonic recursion in resolvent form**:
`AllOrdersIdentification.harmK D 4 = resFifthK D.ν D.res D.C D.Ap D.Am` (hypotheses of
`coeffs5_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem fifthK_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    harmK D 4 = resFifthK D.ν D.res D.C D.Ap D.Am := by
  obtain ⟨-, -, -, e1, e2, e3, e4, f1, f2, f3, f4, -⟩ := cS_low D
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨g7, g8⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨g9, g10⟩ := coeffs5_resolvent_form D hC hP
  rw [harmK_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.reduceAdd]
  rw [e1, e2, e3, e4, f1, f2, f3, f4, g9, g10, g1, g2, g3, g4, g5, g6, g7, g8, resFifthK,
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- **The fifth-order quantity of a block core in resolvent form, for every stable block.** For
`BlockAveraging.fullN s d ω A_s A B 0 ε` (any real `A_s`, any complex `A`, any real `B`) the
quantity `harmK 4` of `AllOrdersIdentification.core_all_orders_harmonic` is `resFifthK` of the
resolvents of `A_s` and the modal matrices `ModalThirdOrder.coreC s d B`, `coreP A`,
`coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem core_fifth_resolvent_form (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) 4 =
      resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) := by
  rw [coreData_eq]
  exact fifthK_resolvent_form _ (coreC_star s d B) (coreP_star A)

/-! ## The verdict on the fourth-order boundary -/

/-- The fourth-order boundary of a block core in harmonic form, from its resolvent form:
`Re a₁ < 0` and `harmK D i = 0` for `i < 4`. -/
@[tmio T, powerlib_foundation] private theorem fourth_boundary {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ∀ i < 4, harmK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  obtain ⟨ha, hb'⟩ := first_order_hyps hω As A B hρ hs hb
  obtain ⟨h0, h1, h2, h3⟩ :=
    harmK_low (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  refine ⟨ha, fun i hi => ?_⟩
  interval_cases i
  · rw [h0, hb', sub_self]
  · rw [h1]
    have := ThirdOrderIdentification.blockMixed_eq_secondM (s := s) (d := d) hω As A B hρ
    linarith
  · rw [h2, (core_resolvent_form s d ω As A B).2]; exact hk
  · rw [h3, core_fourth_resolvent_form s d ω As A B]; exact hk4

/-- **A block core on its fourth-order boundary, decided in resolvent form for every stable
block.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), an
arbitrary complex modulation `ε Re{A e^{jωt}}` and real constant part `εB`, on the first-order
boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0`,
`ModalThirdOrder.resThirdK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0` and
`ModalFourthOrder.resFourthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0` (`R` the resolvents
of `A_s`): the sign of `resFifthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā)` decides — positive
puts every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all
small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem resolvent_fifth_order {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (0 < resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
          (coreP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  obtain ⟨ha, hK⟩ := fourth_boundary hω As A B hρ hs hb hm hk hk4
  have h := AllOrdersIdentification.core_all_orders_harmonic hω As A B hρ ha (k := 4)
    (by norm_num) hK
  rwa [core_fifth_resolvent_form s d ω As A B] at h

/-- **The critical exponent of a block core on its fourth-order boundary, in resolvent form.**
Under the hypotheses of `resolvent_fifth_order`, the Taylor coefficients `κⱼ` of the critical
exponent of the frame family `BlockAveraging.Fzc s d ω T A_s A B` (`T = 2π/ω`) vanish for
`j < 4` and `κ₄ = T resFifthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā)/(2(shiftRe B − s))`. -/
@[tmio T, powerlib_foundation] theorem resolvent_fifth_kappa {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
    BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 4 =
      2 * Real.pi / ω * resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
        (coreP (A.map star)) / (2 * (shiftRe B - s)) := by
  obtain ⟨ha, hK⟩ := fourth_boundary hω As A B hρ hs hb hm hk hk4
  have h := AllOrdersIdentification.frameKappa_harmonic hω As A B hρ ha.ne (k := 4)
    (by norm_num) hK
  rw [core_fifth_resolvent_form s d ω As A B,
    (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ).1, neg_sub] at h
  exact h

/-- **The critical Floquet multiplier of a block core on its fourth-order boundary, in resolvent
form.** Under the hypotheses of `resolvent_fifth_order` there is `K ≥ 0` such that for all small
`ε > 0` the monodromy of `BlockAveraging.fullN s d ω A_s A B 0 ε` has a real eigenvalue
`μ_c = −1 − (T resFifthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā)/(2(shiftRe B − s))) ε⁵` up to
`K ε⁶` (`T = 2π/ω`, `R` the resolvents of `A_s`). -/
@[tmio T, powerlib_foundation] theorem resolvent_fifth_multiplier {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
        Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
          0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B)
          (coreP A) (coreP (A.map star)) / (2 * (shiftRe B - s)) * ε ^ 5)| ≤ K * ε ^ 6 := by
  obtain ⟨ha, hK⟩ := fourth_boundary hω As A B hρ hs hb hm hk hk4
  have h := AllOrdersIdentification.core_critical_multiplier_harmonic hω As A B hρ ha (k := 4)
    (by norm_num) hK
  rw [core_fifth_resolvent_form s d ω As A B,
    (ThirdOrderIdentification.first_order_data (s := s) (d := d) hω As A B hρ).1, neg_sub] at h
  exact h

/-! ## Physical coordinates -/

section Physical

open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The fifth-order verdict and critical multiplier in physical coordinates, in resolvent form
for every stable block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`,
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`), `A = Q A₁ P`, `B = Q A₀' P` (the modal modulation and constant
part), on the first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`
(`g = u A₁₁ r̄`), with `BlockCoreClosedForm.blockMixed 0 0 ω A_s A B = 0` and
`ModalThirdOrder.resThirdK = ModalFourthOrder.resFourthK = 0` at
`(ω/2, R, coreC 0 0 B, coreP A, coreP Ā)` (`R` the resolvents of `A_s`). Then, for all small
`ε > 0`, for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: `resFifthK > 0` at the same data puts every Floquet
multiplier inside the unit circle, `resFifthK < 0` gives Floquet instability, and there is a real
multiplier `μ_c = −1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`. -/
@[tmio T, powerlib_foundation] theorem physical_resolvent_fifth_order {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) = A) (hB : Q * A0' * P = B)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : shiftRe B < 0)
    (hb : shiftRe B ^ 2 + shiftIm B ^ 2 = ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed 0 0 ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0)
    (hk4 : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0) :
    (0 < resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
        (coreP (A.map star)) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B)
          (coreP A) (coreP (A.map star)) / (2 * shiftRe B) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have h0 : B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;> simp [slowFlowMatrix]
  obtain ⟨ha, hK⟩ := fourth_boundary (s := 0) (d := 0) hω As A B hρ (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb) hm hk hk4
  have h5 := core_fifth_resolvent_form 0 0 ω As A B
  have h1 := (ThirdOrderIdentification.first_order_data (s := 0) (d := 0) hω As A B hρ).1
  rw [h0] at ha hK h5 h1
  rw [zero_sub, neg_neg] at h1
  subst hA hB
  have h := AllOrdersIdentification.physical_all_orders_harmonic hω hPQ hQP As hA0 A0' A1 hρ ha
    (k := 4) (by norm_num) hK
  rw [h5, h1] at h
  exact h

end Physical

end powerlib.ParametricResonance.ModalFifthOrder
