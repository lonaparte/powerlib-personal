import theorem.Dynamics.QPolyIdentity
import theorem.ParametricResonance.ModalThirdOrder
import theorem.ParametricResonance.FourthOrderIdentification
import theorem.ParametricResonance.AllOrdersIdentification

/-! # Block cores at fourth order: the coefficients in resolvent form for every stable block

`AllOrdersIdentification.core_all_orders_harmonic` at `k = 3` decides a block core
`BlockAveraging.fullN s d ω A_s A B 0 ε` on its fourth-order boundary (`|a₁| = |b₁|`,
`Re a₁ < 0`, `secondM = thirdK = 0`) by the sign of
`fourthK = 2 Re(ā₂a₃ − b̄₂b₃) + 2 Re(ā₁a₄ − b̄₁b₄)`, through the coefficients `a₄`, `b₄` of the
harmonic recursion (`BlockFourthOrderClosedForm.a4`, `b4`). `ThreeStateFourthOrder` evaluates
them for one real stable mode. This file evaluates them for every stable block, where the scalar
resolvents `(jmν − l)⁻¹` become the matrices `R(m) = (jmν − A_s)⁻¹` (`HData.res`), as
`ModalThirdOrder` does at third order.

* Path words (`pathW`). At fourth order the stable block is crossed up to three times between
  the couplings `rowS X a = X_{a,·}` and `colS X a = X_{·,a}`: `pathW u [L₁, …, L_k] w =
  u L₁ ⋯ L_k w`, with `Lᵢ` a resolvent `R(m)` or a stable–stable block `C₂₂`, `P₂₂`, `M₂₂`. The
  words with at most two resolvents are `ModalThirdOrder.path1`, `pathSq`, `path2`; the new words
  are `u R K R K' R w`, `u R R K R w`, `u R K R R w` and `u R R R w`. Every word of runs
  `R(m)^r` separated by blocks (`runWord`) through diagonal resolvents
  `ModalThirdOrder.modalRes ν λ`, of any length, is a finite sum over the modes
  (`pathW_modalRes_runWord`: `∑ uᵢ₀ Kᵢ₀ᵢ₁ ⋯ wᵢₖ/∏ₗ (jmₗν − λᵢₗ)^{rₗ}`), and every word of single
  Jordan resolvents `ModalThirdOrder.jordanRes ν λ N q` a sum over the modes and the nilpotent
  powers (`foldr_jordanRes_runWord`, `pathW_jordanRes_runWord`).
* Conjugates of the second-order harmonics (`cj_resC2m3`, …, `cj_resC2p3` for any family `R(m)`
  with `conj R(m) = R(−m)`; `cj_c2_m3`, `cj_c2_m1`, `cj_c2_p1`, `cj_c2_p3` for `D.res`), for
  real harmonic data (`conj C_ij = C_{σi σj}`, `conj P_ij = M_{σi σj}`, `σ = swapS`): `cj c₂(m)`
  has `y`-part `R(−m)` applied to the conjugated `y`-part of `c₂(m)`
  (`ModalThirdOrder.c2_m3` … `c2_p3`): `C₂₂` stays, `P₂₂ ↔ M₂₂`, `colS X a ↦ colS X' ā`.
* The third-order harmonics (`resC3m3`, `resC3m1`, `resC3p1`, `resC3p3`, `c3_m3`, `c3_m1`,
  `c3_p1`, `c3_p3`): `c₃(m)` for `m = −3, −1, 1, 3` in resolvent form, `p`, `q` polynomials in
  the critical entries, `(jν)⁻¹` and the path words, `y = R(m) v` with `v` a combination of the
  vectors `colS X a`, `K R(n) colS X a`, `R(n) colS X a`, `K R(n) K' R(n') colS X a`,
  `K R(n) R(n) colS X a`, `R(n) K R(n') colS X a`, `R(n) R(n) colS X a`. `c₃(1)` has no
  `p`-part.
* The coefficients (`resA4`, `resB4`, `coeffs4_resolvent_form`): `a₄ = (lin c₃)(1)_p` and
  `b₄ = (lin c₃)(−1)_q` are polynomials in the critical entries, `(jν)⁻¹` and the path words
  through at most three resolvents at `m = −3, −1, 1, 3, 5`; each monomial carries three inverse
  frequencies (`(jν)⁻¹` or a resolvent). Hence `fourthK` in resolvent form (`resFourthK`,
  `fourthK_resolvent_form`), for the block core (`core_fourth_resolvent_form`).
* Jordan and diagonalizable blocks (`res_stab4`, `coeffs4_jordan`, `fourthK_jordan`,
  `coeffs4_modal`, `fourthK_modal`, `core_fourth_modal`). The forms are invariant under a change
  of stable coordinates (`ModalThirdOrder.stab`); for `A_s = V (diag(λ) + N) W` they are taken at
  the Jordan resolvents, for `A_s = V diag(λ₁ … λ_m) W` (`N = 0`, `q = 1`) at the diagonal
  resolvents `ModalThirdOrder.modalRes`, every word then a finite sum over the modes
  (`pathW_modalRes_runWord`).
* Verdicts (`third_boundary`, `resolvent_fourth_order`, `modal_fourth_order`, and in physical
  coordinates
  `physical_resolvent_fourth_order`, `physical_modal_fourth_order`): for every stable block with
  `ρ(e^{TA_s}) < 1`, on the first-order boundary of `BlockCoreClosedForm.block_boundary` with
  `BlockCoreClosedForm.blockMixed = 0` and `ModalThirdOrder.resThirdK = 0`, `resFourthK > 0`
  gives every Floquet multiplier inside the unit circle and `resFourthK < 0` Floquet
  instability, for all small `ε > 0`; for `A_s = V diag(λ) W`, `Re λᵢ < 0`, with the modal sums.
  In physical coordinates (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `A = Q A₁ P`,
  `B = Q A₀' P`, `s = d = 0`) the same signs decide for `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with real harmonic data; any
  real `A_s` and any `ν` (Lean's matrix inverse, as in `ModalThirdOrder`); the verdict for
  `ω > 0`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, and all sufficiently small `ε > 0`.
* Defective (Jordan) stable blocks: `JordanStableBlock` (`JordanStableBlock.pathW_jordanRes`, …,
  `JordanStableBlock.jordan_fourth_order`, `JordanStableBlock.physical_jordan_fourth_order`).
* Fifth order in resolvent form: `ModalFifthOrder` (`resA5`, `resB5`, `resFifthK`,
  `resolvent_fifth_order`, `physical_resolvent_fifth_order`). Its sums over the modes:
  `ModalFifthModes`, `JordanFifthOrder`.
* Not covered here: the coefficients beyond fifth order in resolvent form
  (every order is decided through `AllOrdersIdentification.harmK` with `a_k`, `b_k` from the
  recursion `BlockAllOrdersHarmonic.cS`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the fourth order of block cores with larger stable
blocks, left open in `theorem/ParametricResonance/ThreeStateFourthOrder.lean`, Scope); symbolic
evaluation of the harmonic recursion with non-commuting path words (checked numerically outside
the library, proved here by `ring` and `module`); `ModalThirdOrder.coeffs_resolvent_form`,
`ModalThirdOrder.c2_m3`, `ModalThirdOrder.core_resolvent_form`,
`AllOrdersIdentification.core_all_orders_harmonic`, `AllOrdersIdentification.harmK_low`
(`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/FourthOrderIdentification.lean`); Yakubovich–Starzhinskii,
*Linear Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `pathW` — path words through the stable block.
* `runWord`, `pathW_modalRes_runWord`, `foldr_jordanRes_runWord`, `pathW_jordanRes_runWord` —
  words of every length through diagonal and Jordan resolvents as sums over the modes.
* `cj_resC2m3`, `cj_resC2m1`, `cj_resC2p1`, `cj_resC2p3`, `cj_c2_m3`, `cj_c2_m1`, `cj_c2_p1`,
  `cj_c2_p3` — conjugates of the second-order harmonics.
* `resC3m3`, `resC3m1`, `resC3p1`, `resC3p3` — the third-order harmonics as functions of
  `(ν, R, C, A₊, A₋)` (definitions).
* `c3_m3`, `c3_m1`, `c3_p1`, `c3_p3` — the third-order harmonics in resolvent form.
* `resA4`, `resB4`, `resFourthK`, `coeffs4_resolvent_form`, `fourthK_resolvent_form`,
  `core_fourth_resolvent_form` — the coefficients in resolvent form.
* `res_stab4`, `coeffs4_jordan`, `fourthK_jordan` — stable blocks in Jordan form.
* `coeffs4_modal`, `fourthK_modal`, `core_fourth_modal` — diagonalizable stable blocks.
* `third_boundary`, `resolvent_fourth_order`, `modal_fourth_order` — the third-order boundary
  and the verdicts.
* `physical_resolvent_fourth_order`, `physical_modal_fourth_order` — the verdicts in physical
  coordinates.

Corrections.
None: an extension (the fourth order of `ModalThirdOrder`, the larger stable blocks of
`ThreeStateFourthOrder`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalFourthOrder

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm
open BlockFourthOrderClosedForm (a4 b4 fourthK)
open ModalThirdOrder
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A path word through the stable block**: `u L₁ L₂ ⋯ L_k w` for a list `L` of stable
matrices (resolvents `R(m)` and stable–stable blocks); `path1`, `pathSq` and `path2` are the
words `[R(m)]`, `[R(m), R(m)]` and `[R(m), K, R(n)]`. -/
def pathW (u : Y → ℂ) (L : List (Matrix Y Y ℂ)) (w : Y → ℂ) : ℂ := u ⬝ᵥ L.foldr (· *ᵥ ·) w

/-! ## Words of every length through diagonal and Jordan resolvents -/

/-- **A word of runs of equal resolvents**: `R(m₀)^{r₀} K₀ R(m₁)^{r₁} K₁ ⋯ K_{k−1} R(m_k)^{r_k}`
for `k + 1` modes `mₗ`, run lengths `rₗ` and `k` stable–stable blocks `Kₗ`. -/
def runWord (Rf : ℤ → Matrix Y Y ℂ) :
    (k : ℕ) → (Fin (k + 1) → ℤ) → (Fin (k + 1) → ℕ) → (Fin k → Matrix Y Y ℂ) →
      List (Matrix Y Y ℂ)
  | 0, m, r, _ => List.replicate (r 0) (Rf (m 0))
  | k + 1, m, r, K =>
      List.replicate (r 0) (Rf (m 0)) ++ K 0 :: runWord Rf k (Fin.tail m) (Fin.tail r) (Fin.tail K)

/-- A run of a matrix acting on a vector is its power. -/
@[tmio T, powerlib_foundation] private theorem foldr_replicate (M : Matrix Y Y ℂ) (r : ℕ)
    (v : Y → ℂ) : (List.replicate r M).foldr (· *ᵥ ·) v = (M ^ r) *ᵥ v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, pow_succ', Matrix.mulVec_mulVec]

/-- **Every word through diagonal resolvents as a sum over the modes.** For `k + 1` runs
`R(mₗ)^{rₗ}` of `modalRes ν λ` separated by blocks `Kₗ` (`runWord`):
`u R(m₀)^{r₀} K₀ ⋯ K_{k−1} R(m_k)^{r_k} w = ∑_{i₀ … i_k} u_{i₀} (∏ₗ (Kₗ)_{iₗ i_{l+1}}) w_{i_k} /
∏ₗ (jmₗν − λ_{iₗ})^{rₗ}` (`rₗ = 0` allowed). The words of `resA4`, `resB4` are the cases
`∑ rₗ ≤ 3`, those of the fifth order `∑ rₗ ≤ 4`, those of the sixth order `∑ rₗ ≤ 5`. -/
@[tmio T, powerlib_foundation] theorem pathW_modalRes_runWord (ν : ℝ) (lam : Y → ℂ) (k : ℕ)
    (m : Fin (k + 1) → ℤ) (r : Fin (k + 1) → ℕ) (K : Fin k → Matrix Y Y ℂ) (u w : Y → ℂ) :
    pathW u (runWord (modalRes ν lam) k m r K) w =
      ∑ i : Fin (k + 1) → Y, u (i 0) * (∏ l : Fin k, K l (i l.castSucc) (i l.succ)) *
        w (i (Fin.last k)) / ∏ l, (I * (m l : ℂ) * (ν : ℂ) - lam (i l)) ^ r l := by
  have hD : ∀ (m : ℤ) (r : ℕ) (v : Y → ℂ), modalRes ν lam m ^ r *ᵥ v =
      fun i => v i / (I * (m : ℂ) * (ν : ℂ) - lam i) ^ r := by
    intro m r v
    funext i
    rw [modalRes, diagonal_pow, mulVec_diagonal, Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_comm]
  induction k generalizing u with
  | zero =>
    simp only [pathW, runWord, foldr_replicate, hD, dotProduct]
    rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_div_assoc]
  | succ k ih =>
    have hstep : pathW u (runWord (modalRes ν lam) (k + 1) m r K) w =
        ∑ i₀, u i₀ / (I * (m 0 : ℂ) * (ν : ℂ) - lam i₀) ^ r 0 *
          pathW (fun j => K 0 i₀ j) (runWord (modalRes ν lam) k (Fin.tail m) (Fin.tail r)
            (Fin.tail K)) w := by
      simp only [pathW, runWord, List.foldr_append, List.foldr_cons, foldr_replicate, hD,
        dotProduct]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      simp only [Matrix.mulVec, dotProduct]
      ring
    rw [hstep]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ : Fin (k + 2) => Y).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
      Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.tail]
    have e2 : (Fin.cons i₀ i : Fin (k + 2) → Y) (Fin.last (k + 1)) = i (Fin.last k) := rfl
    have e3 : ∀ l : Fin k, (Fin.cons i₀ i : Fin (k + 2) → Y) l.succ.castSucc = i l.castSucc :=
      fun l => rfl
    simp only [e2, e3]
    field_simp

/-- **Every word of single Jordan resolvents, vector form.** For `runWord` of
`jordanRes ν λ N q` with runs of length one, the word acting on `w` is
`∑_{a₀ … a_k < q} N^{a₀} R_D(m₀)^{a₀+1} (K₀N^{a₁}) R_D(m₁)^{a₁+1} ⋯ w` with the diagonal
resolvents `R_D = modalRes ν λ`. -/
@[tmio T, powerlib_foundation] theorem foldr_jordanRes_runWord (ν : ℝ) (lam : Y → ℂ)
    (N : Matrix Y Y ℂ) (q k : ℕ) (m : Fin (k + 1) → ℤ) (K : Fin k → Matrix Y Y ℂ) (w : Y → ℂ) :
    (runWord (jordanRes ν lam N q) k m (fun _ => 1) K).foldr (· *ᵥ ·) w =
      ∑ a : Fin (k + 1) → Fin q, N ^ (a 0 : ℕ) *ᵥ
        (runWord (modalRes ν lam) k m (fun l => a l + 1) (fun l => K l * N ^ (a l.succ : ℕ))).foldr
          (· *ᵥ ·) w := by
  have hJ : ∀ (m : ℤ) (v : Y → ℂ), jordanRes ν lam N q m *ᵥ v =
      ∑ a : Fin q, N ^ (a : ℕ) *ᵥ (modalRes ν lam m ^ ((a : ℕ) + 1) *ᵥ v) := by
    intro m v
    rw [jordanRes, Matrix.sum_mulVec,
      Finset.sum_range (fun a => (N ^ a * modalRes ν lam m ^ (a + 1)) *ᵥ v)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_mulVec]
  induction k with
  | zero =>
    simp only [runWord, List.replicate_one, List.foldr_cons, List.foldr_nil, foldr_replicate, hJ]
    rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
    rfl
  | succ k ih =>
    simp only [runWord, List.replicate_one, List.singleton_append, List.foldr_cons]
    have ih' := ih (Fin.tail m) (Fin.tail K)
    have hr : (Fin.tail (fun _ : Fin (k + 2) => 1) : Fin (k + 1) → ℕ) = fun _ => 1 := rfl
    rw [hr, ih', hJ, ← (Fin.consEquiv fun _ : Fin (k + 2) => Fin q).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail, Fin.cons_succ,
      Fin.succ_zero_eq_one]
    simp only [List.foldr_append, List.foldr_cons, foldr_replicate, ← Matrix.mulVec_mulVec]
    rfl

/-- **Every word of Jordan resolvents as a sum over the modes and the nilpotent powers.** With
runs of length one (`runWord` of `jordanRes ν λ N q`; equal neighbouring resolvents are joined
by `K = 1`): `u R(m₀) K₀ ⋯ K_{k−1} R(m_k) w = ∑_{a₀ … a_k < q} ∑_{i₀ … i_k} (u N^{a₀})_{i₀}
(∏ₗ (KₗN^{a_{l+1}})_{iₗ i_{l+1}}) w_{i_k} / ∏ₗ (jmₗν − λ_{iₗ})^{aₗ+1}` (for `N = 0`, `q = 1` the
sums of `pathW_modalRes_runWord`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_runWord (ν : ℝ) (lam : Y → ℂ)
    (N : Matrix Y Y ℂ) (q k : ℕ) (m : Fin (k + 1) → ℤ) (K : Fin k → Matrix Y Y ℂ)
    (u w : Y → ℂ) :
    pathW u (runWord (jordanRes ν lam N q) k m (fun _ => 1) K) w =
      ∑ a : Fin (k + 1) → Fin q, ∑ i : Fin (k + 1) → Y, (u ᵥ* N ^ (a 0 : ℕ)) (i 0) *
        (∏ l : Fin k, (K l * N ^ (a l.succ : ℕ)) (i l.castSucc) (i l.succ)) *
        w (i (Fin.last k)) / ∏ l, (I * (m l : ℂ) * (ν : ℂ) - lam (i l)) ^ ((a l : ℕ) + 1) := by
  rw [pathW, foldr_jordanRes_runWord, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dotProduct_mulVec, ← pathW, pathW_modalRes_runWord]

/-! ## The fourth-order coefficients in resolvent form -/

section ResolventForm

set_option maxHeartbeats 1000000 in
/-- **The fourth-order shift `a₄` in resolvent form**: `(lin c₃)(1)_p`, grouped by the power
of the critical unit `(jν)⁻¹`; the paths cross the stable block at most three times
(resolvents `R(m)`, `m = −3, −1, 1, 3, 5`). -/
def resA4 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    ℂ :=
  ci ν ^ 3 * (-C ip iq ^ 2 * C iq ip ^ 2 / 8 - P iq ip ^ 2 * M ip iq ^ 2 / 64 + C ip ip ^ 2 *
      C ip iq * C iq ip / 8 + C ip ip ^ 2 * P iq ip * M ip iq / 64 + C ip iq * C iq ip *
      C iq iq ^ 2 / 8 + C ip iq ^ 2 * P iq ip * M iq ip / 16 + C iq ip ^ 2 * P ip iq *
      M ip iq / 16 + C iq iq ^ 2 * P iq ip * M ip iq / 64 - 3 * P ip iq * P iq ip *
      M ip ip ^ 2 / 32 - 3 * P iq iq ^ 2 * M ip iq * M iq ip / 32 - C ip ip * C ip iq * C iq ip *
      C iq iq / 4 + 3 * C ip ip * C ip iq * P iq ip * M ip ip / 32 - 3 * C ip ip * C ip iq *
      P iq ip * M iq iq / 32 + C ip ip * C ip iq * P iq iq * M iq ip / 8 + 3 * C ip ip * C iq ip *
      P ip ip * M ip iq / 32 - C ip ip * C iq ip * P ip iq * M ip ip / 8 - 3 * C ip ip * C iq ip *
      P iq iq * M ip iq / 32 - C ip ip * C iq iq * P iq ip * M ip iq / 32 - C ip iq * C iq ip *
      P ip ip * M ip ip / 16 - C ip iq * C iq ip * P ip ip * M iq iq / 16 + C ip iq * C iq ip *
      P ip iq * M iq ip / 4 - 3 * C ip iq * C iq ip * P iq ip * M ip iq / 16 + 3 * C ip iq *
      C iq ip * P iq iq * M ip ip / 16 - C ip iq * C iq ip * P iq iq * M iq iq / 16 - 3 * C ip iq *
      C iq iq * P iq ip * M ip ip / 32 + 3 * C ip iq * C iq iq * P iq ip * M iq iq / 32 - C ip iq *
      C iq iq * P iq iq * M iq ip / 8 - 3 * C iq ip * C iq iq * P ip ip * M ip iq / 32 + C iq ip *
      C iq iq * P ip iq * M ip ip / 8 + 3 * C iq ip * C iq iq * P iq iq * M ip iq / 32 + P ip ip *
      P ip iq * M iq ip * M iq iq / 4 + P ip ip * P iq ip * M ip ip * M ip iq / 24 - P ip ip *
      P iq ip * M ip iq * M iq iq / 24 + P ip ip * P iq iq * M ip iq * M iq ip / 16 + P ip iq *
      P iq ip * M ip ip * M iq iq / 16 + P ip iq * P iq ip * M ip iq * M iq ip / 32 - P ip iq *
      P iq iq * M ip ip * M iq ip / 4 - P iq ip * P iq iq * M ip ip * M ip iq / 24 + P iq ip *
      P iq iq * M ip iq * M iq iq / 24) +
  ci ν ^ 2 * (-P ip ip ^ 2 * path1 R 1 (rowS M 0) (colS M 0) / 4 + P ip ip ^ 2 *
      path1 R 3 (rowS M 0) (colS M 0) / 8 + P ip ip ^ 2 * path1 R (-1) (rowS M 0) (colS M 0) / 8 -
      M ip ip ^ 2 * path1 R 1 (rowS P 0) (colS P 0) / 4 + M ip ip ^ 2 *
      path1 R 3 (rowS P 0) (colS P 0) / 8 + M ip ip ^ 2 * path1 R (-1) (rowS P 0) (colS P 0) / 8 -
      C ip ip * C ip iq * path1 R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * C ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * C ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip ip * C iq ip *
      path1 R 1 (rowS C 0) (colS C 1) / 4 - C ip ip * C iq ip *
      path1 R 3 (rowS M 0) (colS P 1) / 4 - C ip ip * C iq ip *
      path1 R (-1) (rowS P 0) (colS M 1) / 4 - C ip ip * P iq ip *
      path1 R 1 (rowS C 0) (colS M 1) / 16 - C ip ip * P iq ip *
      path1 R 3 (rowS M 0) (colS C 1) / 16 - C ip ip * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 - C ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 - C ip iq * C iq ip *
      path1 R 1 (rowS C 0) (colS C 0) / 4 + C ip iq * C iq ip *
      path1 R 1 (rowS C 1) (colS C 1) / 4 - C ip iq * C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) / 4 + C ip iq * C iq ip *
      path1 R 3 (rowS M 1) (colS P 1) / 4 - C ip iq * C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C ip iq * C iq ip *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 + C ip iq * C iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 + C ip iq * C iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 + C ip iq * C iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + C ip iq * P ip ip *
      path1 R 1 (rowS C 1) (colS M 0) / 4 - C ip iq * P ip ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * P ip ip *
      path1 R 1 (rowS M 1) (colS C 0) / 4 + C ip iq * P ip ip *
      path1 R 3 (rowS M 1) (colS C 0) / 4 + C ip iq * P iq ip *
      path1 R 1 (rowS C 0) (colS M 0) / 8 - C ip iq * P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 + C ip iq * P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) / 8 - C ip iq * P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 4 + C ip iq * P iq ip *
      path1 R 3 (rowS M 0) (colS C 0) / 8 + C ip iq * P iq ip *
      path1 R 3 (rowS M 1) (colS C 1) / 8 - C ip iq * P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 4 - C ip iq * M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) / 4 + C ip iq * M ip ip *
      path1 R 3 (rowS C 1) (colS P 0) / 8 + C ip iq * M ip ip *
      path1 R 1 (rowS P 1) (colS C 0) / 8 - C ip iq * M ip ip *
      path1 R (-1) (rowS P 1) (colS C 0) / 4 - C ip iq * M iq ip *
      path1 R 1 (rowS C 0) (colS P 0) / 4 + C ip iq * M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) / 4 - C ip iq * M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) / 4 + C ip iq * M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) / 4 - C ip iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS C 0) / 4 - C ip iq * M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) / 4 + C ip iq * M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) / 8 + C ip iq * M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) / 8 + C iq ip * C iq iq *
      path1 R 1 (rowS C 0) (colS C 1) / 4 + C iq ip * C iq iq *
      path1 R 3 (rowS M 0) (colS P 1) / 4 + C iq ip * C iq iq *
      path1 R (-1) (rowS P 0) (colS M 1) / 4 + C iq ip * P ip ip *
      path1 R 1 (rowS C 0) (colS M 1) / 8 - C iq ip * P ip ip *
      path1 R (-1) (rowS C 0) (colS M 1) / 4 - C iq ip * P ip ip *
      path1 R 1 (rowS M 0) (colS C 1) / 4 + C iq ip * P ip ip *
      path1 R 3 (rowS M 0) (colS C 1) / 8 + C iq ip * P ip iq *
      path1 R 1 (rowS C 0) (colS M 0) / 4 + C iq ip * P ip iq *
      path1 R 3 (rowS M 0) (colS C 0) / 4 + C iq ip * P iq iq *
      path1 R 1 (rowS C 0) (colS M 1) / 8 + C iq ip * P iq iq *
      path1 R 3 (rowS M 0) (colS C 1) / 8 + C iq ip * M ip ip *
      path1 R 3 (rowS C 0) (colS P 1) / 4 + C iq ip * M ip ip *
      path1 R 1 (rowS P 0) (colS C 1) / 4 - C iq ip * M ip iq *
      path1 R 1 (rowS C 0) (colS P 0) / 4 + C iq ip * M ip iq *
      path1 R 3 (rowS C 0) (colS P 0) / 8 + C iq ip * M ip iq *
      path1 R 3 (rowS C 1) (colS P 1) / 8 + C iq ip * M ip iq *
      path1 R 1 (rowS P 0) (colS C 0) / 8 - C iq ip * M ip iq *
      path1 R (-1) (rowS P 0) (colS C 0) / 4 + C iq ip * M ip iq *
      path1 R 1 (rowS P 1) (colS C 1) / 8 + C iq iq * P iq ip *
      path1 R 1 (rowS C 0) (colS M 1) / 16 + C iq iq * P iq ip *
      path1 R 3 (rowS M 0) (colS C 1) / 16 + C iq iq * M ip iq *
      path1 R 3 (rowS C 1) (colS P 0) / 16 + C iq iq * M ip iq *
      path1 R 1 (rowS P 1) (colS C 0) / 16 + P ip ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 - P ip ip * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) / 8 + P ip ip * P iq ip *
      path1 R 3 (rowS M 0) (colS M 1) / 12 - P ip ip * M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) / 2 + P ip ip * M ip ip *
      path1 R 3 (rowS C 0) (colS C 0) / 4 + P ip ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) / 4 + P ip ip * M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) / 4 - P ip ip * M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) / 2 + P ip ip * M ip ip *
      path1 R 5 (rowS M 0) (colS P 0) / 4 + P ip ip * M ip ip *
      path1 R 1 (rowS P 0) (colS M 0) / 4 - P ip ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 2 + P ip ip * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) / 4 - P ip ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 + P ip ip * M ip iq *
      path1 R 3 (rowS C 1) (colS C 0) / 8 - P ip ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 + P ip ip * M ip iq *
      path1 R 5 (rowS M 1) (colS P 0) / 8 + P ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS M 0) / 8 - P ip ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip * M iq ip *
      path1 R 1 (rowS C 0) (colS C 1) / 4 - P ip ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 4 - P ip ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) / 4 + P ip ip * M iq ip *
      path1 R 3 (rowS M 0) (colS P 1) / 4 + P ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 1) / 4 - P ip ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 4 + P ip iq * P iq ip *
      path1 R 3 (rowS M 0) (colS M 0) / 16 + P ip iq * M ip ip *
      path1 R 1 (rowS C 1) (colS C 0) / 4 + P ip iq * M ip ip *
      path1 R 3 (rowS M 1) (colS P 0) / 4 + P ip iq * M ip ip *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + P iq ip * P iq iq *
      path1 R 3 (rowS M 0) (colS M 1) / 24 - P iq ip * M ip ip *
      path1 R 1 (rowS C 0) (colS C 1) / 4 + P iq ip * M ip ip *
      path1 R 3 (rowS C 0) (colS C 1) / 8 - P iq ip * M ip ip *
      path1 R 3 (rowS M 0) (colS P 1) / 4 + P iq ip * M ip ip *
      path1 R 5 (rowS M 0) (colS P 1) / 8 + P iq ip * M ip ip *
      path1 R 1 (rowS P 0) (colS M 1) / 8 - P iq ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 1) / 4 - P iq ip * M ip iq *
      path1 R 1 (rowS C 0) (colS C 0) / 16 + P iq ip * M ip iq *
      path1 R 3 (rowS C 1) (colS C 1) / 16 - P iq ip * M ip iq *
      path1 R 3 (rowS M 0) (colS P 0) / 16 + P iq ip * M ip iq *
      path1 R 5 (rowS M 1) (colS P 1) / 16 - P iq ip * M ip iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 16 + P iq ip * M ip iq *
      path1 R 1 (rowS P 1) (colS M 1) / 16 + P iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 1) / 8 + P iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 1) / 8 + P iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 1) / 8 + P iq iq * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 8 + P iq iq * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 8 + P iq iq * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 8 - P iq iq * M iq ip *
      path1 R 1 (rowS C 0) (colS C 1) / 4 - P iq iq * M iq ip *
      path1 R 3 (rowS M 0) (colS P 1) / 4 - P iq iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS M 1) / 4 - M ip ip * M ip iq *
      path1 R 1 (rowS P 1) (colS P 0) / 8 + M ip ip * M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) / 12 - M ip ip * M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) / 4 + M ip ip * M iq ip *
      path1 R (-1) (rowS P 0) (colS P 1) / 4 + M ip iq * M iq ip *
      path1 R 3 (rowS P 0) (colS P 0) / 16 - M ip iq * M iq ip *
      path1 R (-1) (rowS P 0) (colS P 0) / 16 - M ip iq * M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) / 16 + M ip iq * M iq iq *
      path1 R 3 (rowS P 1) (colS P 0) / 24 - M iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS P 1) / 4) +
  ci ν * (C ip iq * path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 + C ip iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + C ip iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + C ip iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + C ip iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + C ip iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 + C ip iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + C iq ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS C 1) / 2 + C iq ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS P 1) / 2 + C iq ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS M 1) / 2 + C iq ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS P 1) / 2 + C iq ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS C 1) / 2 + C iq ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS M 1) / 2 + C iq ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS C 1) / 2 + P ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 - P ip ip *
      path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 - P ip ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 - P ip ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 - P ip ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 - P ip ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 + P ip ip *
      path2 R 3 5 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 + P ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 - P ip ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + P iq ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS M 1) / 4 + P iq ip *
      path2 R 1 3 (rowS C 0) M.toBlocks₂₂ (colS C 1) / 4 + P iq ip *
      path2 R 3 3 (rowS M 0) C.toBlocks₂₂ (colS C 1) / 4 + P iq ip *
      path2 R 3 5 (rowS M 0) M.toBlocks₂₂ (colS P 1) / 4 + P iq ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS M 1) / 4 + P iq ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS M 1) / 4 - M ip ip *
      path2 R 1 1 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 - M ip ip *
      path2 R 1 (-1) (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 + M ip ip *
      path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) / 2 + M ip ip *
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) / 2 - M ip ip *
      path2 R 3 1 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + M ip ip *
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) / 2 + M ip ip *
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) / 2 + M ip ip *
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 + M ip ip *
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 - M ip ip *
      path2 R (-1) (-1) (rowS P 0) C.toBlocks₂₂ (colS C 0) / 2 - M ip ip *
      path2 R (-1) 1 (rowS P 0) M.toBlocks₂₂ (colS P 0) / 2 - M ip ip *
      path2 R (-1) (-3) (rowS P 0) P.toBlocks₂₂ (colS M 0) / 2 + M ip iq *
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) / 4 + M ip iq *
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) / 4 + M ip iq *
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) / 4 + M ip iq *
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) / 4 + M ip iq *
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) / 4 + M ip iq *
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) / 4 + path1 R 1 (rowS C 0) (colS C 1) *
      path1 R 1 (rowS C 1) (colS C 0) / 2 + path1 R 1 (rowS C 0) (colS C 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 2 + path1 R 1 (rowS C 0) (colS C 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 2 + path1 R 1 (rowS C 0) (colS M 0) *
      path1 R 3 (rowS C 0) (colS P 0) / 2 + path1 R 1 (rowS C 0) (colS M 0) *
      path1 R 1 (rowS P 0) (colS C 0) / 2 + path1 R 1 (rowS C 0) (colS M 1) *
      path1 R 3 (rowS C 1) (colS P 0) / 4 + path1 R 1 (rowS C 0) (colS M 1) *
      path1 R 1 (rowS P 1) (colS C 0) / 4 - path1 R 1 (rowS C 0) (colS P 0) *
      path1 R (-1) (rowS C 0) (colS M 0) / 2 - path1 R 1 (rowS C 0) (colS P 0) *
      path1 R 1 (rowS M 0) (colS C 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 3 (rowS M 0) (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS C 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R 3 (rowS M 0) (colS P 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R (-1) (rowS P 0) (colS M 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 3 (rowS M 0) (colS C 1) / 4 - path1 R 1 (rowS M 0) (colS C 0) *
      path1 R (-1) (rowS P 0) (colS C 0) / 2 + path1 R 3 (rowS M 0) (colS C 0) *
      path1 R 1 (rowS P 0) (colS C 0) / 2 + path1 R 3 (rowS M 0) (colS C 1) *
      path1 R 1 (rowS P 1) (colS C 0) / 4 + path1 R 3 (rowS M 0) (colS M 0) *
      path1 R 3 (rowS P 0) (colS P 0) / 4 + path1 R 3 (rowS M 0) (colS M 1) *
      path1 R 3 (rowS P 1) (colS P 0) / 6 + path1 R 3 (rowS M 0) (colS P 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 2 + path1 R 3 (rowS M 0) (colS P 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS P 0) / 4 + path1 R 3 (rowS M 1) (colS P 0) *
      path1 R (-1) (rowS P 0) (colS M 1) / 2 - path1 R (-1) (rowS M 1) (colS M 0) *
      path1 R (-1) (rowS P 0) (colS P 1) / 2 + path1 R (-1) (rowS P 0) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 2 - C ip ip * C ip iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip * C ip iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * C ip iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - C ip ip * C iq ip *
      pathSq R 1 (rowS C 0) (colS C 1) / 2 - C ip ip * C iq ip *
      pathSq R 3 (rowS M 0) (colS P 1) / 2 - C ip ip * C iq ip *
      pathSq R (-1) (rowS P 0) (colS M 1) / 2 - C ip ip * P ip ip *
      pathSq R 1 (rowS C 0) (colS M 0) / 2 + C ip ip * P ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) / 2 + C ip ip * P ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * P ip ip *
      pathSq R 3 (rowS M 0) (colS C 0) / 2 - C ip ip * P iq ip *
      pathSq R 1 (rowS C 0) (colS M 1) / 4 - C ip ip * P iq ip *
      pathSq R 3 (rowS M 0) (colS C 1) / 4 + C ip ip * M ip ip *
      pathSq R 1 (rowS C 0) (colS P 0) / 2 - C ip ip * M ip ip *
      pathSq R 3 (rowS C 0) (colS P 0) / 2 - C ip ip * M ip ip *
      pathSq R 1 (rowS P 0) (colS C 0) / 2 + C ip ip * M ip ip *
      pathSq R (-1) (rowS P 0) (colS C 0) / 2 - C ip ip * M ip iq *
      pathSq R 3 (rowS C 1) (colS P 0) / 4 - C ip ip * M ip iq *
      pathSq R 1 (rowS P 1) (colS C 0) / 4 - C ip iq * C iq ip *
      pathSq R 1 (rowS C 0) (colS C 0) / 2 - C ip iq * C iq ip *
      pathSq R 3 (rowS M 0) (colS P 0) / 2 - C ip iq * C iq ip *
      pathSq R (-1) (rowS P 0) (colS M 0) / 2 + C ip iq * M iq ip *
      pathSq R 1 (rowS C 0) (colS P 0) / 2 - C ip iq * M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) / 2 + C ip iq * M iq ip *
      pathSq R (-1) (rowS P 0) (colS C 0) / 2 - C ip iq * M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) / 2 + C iq ip * M ip ip *
      pathSq R 1 (rowS C 0) (colS P 1) / 2 + C iq ip * M ip ip *
      pathSq R (-1) (rowS P 0) (colS C 1) / 2 - C iq ip * M iq iq *
      pathSq R 1 (rowS C 0) (colS P 1) / 2 - C iq ip * M iq iq *
      pathSq R (-1) (rowS P 0) (colS C 1) / 2 + P ip ip * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) / 2 + P ip ip * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) / 2 + P ip ip * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) / 2 - P iq ip * M ip iq *
      pathSq R 1 (rowS C 0) (colS C 0) / 4 - P iq ip * M ip iq *
      pathSq R 3 (rowS M 0) (colS P 0) / 4 - P iq ip * M ip iq *
      pathSq R (-1) (rowS P 0) (colS M 0) / 4 - P iq iq * M iq ip *
      pathSq R 1 (rowS C 0) (colS C 1) / 2 - P iq iq * M iq ip *
      pathSq R 3 (rowS M 0) (colS P 1) / 2 - P iq iq * M iq ip *
      pathSq R (-1) (rowS P 0) (colS M 1) / 2 - M ip ip * M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) / 2 + M ip iq * M iq ip *
      pathSq R (-1) (rowS P 0) (colS P 0) / 4 - M ip iq * M iq ip *
      pathSq R 1 (rowS P 1) (colS P 1) / 4 + M iq ip * M iq iq *
      pathSq R (-1) (rowS P 0) (colS P 1) / 2) +
  (pathW (rowS C 0) [R 1, C.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS C 0) [R 1,
      C.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS C 0) [R 1, C.toBlocks₂₂, R 1,
      P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 0) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂,
      R 3] (colS P 0) + pathW (rowS C 0) [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
      pathW (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 0)
      [R 3, C.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 0) [R 3, C.toBlocks₂₂,
      R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 0) [R 3, M.toBlocks₂₂, R 5, P.toBlocks₂₂,
      R 3] (colS P 0) + pathW (rowS M 0) [R 3, P.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS M 0) [R 3, P.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 0)
      [R 3, P.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1),
      C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1),
      C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂,
      R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1,
      M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, P.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) + C ip ip ^ 2 * pathW (rowS C 0) [R 1, R 1, R 1] (colS C 0) + C ip ip ^ 2 *
      pathW (rowS M 0) [R 3, R 3, R 3] (colS P 0) + C ip ip ^ 2 * pathW (rowS P 0) [R (-1), R (-1),
      R (-1)] (colS M 0) - C ip ip * pathW (rowS C 0) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
      C ip ip * pathW (rowS C 0) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip *
      pathW (rowS C 0) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS C 0)
      [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS C 0) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) - C ip ip * pathW (rowS C 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
      C ip ip * pathW (rowS M 0) [R 3, C.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip *
      pathW (rowS M 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS M 0) [R 3,
      R 3, C.toBlocks₂₂, R 3] (colS P 0) - C ip ip * pathW (rowS M 0) [R 3, R 3, P.toBlocks₂₂,
      R 1] (colS C 0) - C ip ip * pathW (rowS P 0) [R (-1), C.toBlocks₂₂, R (-1),
      R (-1)] (colS M 0) - C ip ip * pathW (rowS P 0) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS C 0) -
      C ip ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) - C ip ip *
      pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂, R 1] (colS C 0) - M iq ip * pathW (rowS C 0)
      [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS C 0) [R 1, P.toBlocks₂₂,
      R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS C 0) [R 1, R 1, C.toBlocks₂₂,
      R 1] (colS P 1) - M iq ip * pathW (rowS C 0) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS C 1) -
      M iq ip * pathW (rowS M 0) [R 3, P.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip *
      pathW (rowS M 0) [R 3, R 3, P.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS P 0)
      [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), P.toBlocks₂₂, R (-3),
      R (-3)] (colS M 1) - M iq ip * pathW (rowS P 0) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1)] (colS C 1) - M iq ip * pathW (rowS P 0) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS P 1) - M iq ip * pathW (rowS P 0) [R (-1), R (-1), P.toBlocks₂₂,
      R (-3)] (colS M 1) - path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS C 0) (colS C 0) -
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R 3 (rowS M 0) (colS P 0) -
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS P 0) (colS M 0) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS C 0) (colS P 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS P 0) (colS C 1) -
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS C 0) (colS C 0) -
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R 3 (rowS M 0) (colS P 0) -
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS P 0) (colS M 0) -
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS C 0) (colS P 1) -
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS P 0) (colS C 1) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS C 0) (colS C 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 3 (rowS M 0) (colS P 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS P 0) (colS M 0) + C ip ip * M iq ip *
      pathW (rowS C 0) [R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 0) [R (-1),
      R (-1), R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS C 0) [R 1, R 1, R 1] (colS P 1) +
      C iq iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS C 1) + P ip iq * M iq ip *
      pathW (rowS C 0) [R 1, R 1, R 1] (colS C 0) + P ip iq * M iq ip * pathW (rowS M 0) [R 3, R 3,
      R 3] (colS P 0) + P ip iq * M iq ip * pathW (rowS P 0) [R (-1), R (-1), R (-1)] (colS M 0))

set_option maxHeartbeats 1000000 in
/-- **The fourth-order pump `b₄` in resolvent form**: `(lin c₃)(−1)_q`, grouped by the power
of the critical unit `(jν)⁻¹` (resolvents `R(m)`, `m = −3, −1, 1, 3`). -/
def resB4 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    ℂ :=
  ci ν ^ 3 * (C ip ip * C iq ip ^ 2 * M ip iq / 8 + C ip ip ^ 2 * C iq ip * M iq iq / 8 - 3 *
      C ip ip * P iq ip * M iq iq ^ 2 / 32 - C ip iq * C iq ip ^ 2 * M iq iq / 4 + C ip iq *
      P iq iq * M iq ip ^ 2 / 4 - C iq ip ^ 2 * C iq iq * M ip iq / 8 + C iq ip * C iq iq ^ 2 *
      M iq iq / 8 - C iq ip * P ip ip * M ip ip ^ 2 / 16 + C iq ip * P ip ip * M iq iq ^ 2 / 16 -
      C iq ip * P iq iq * M ip ip ^ 2 / 16 - 3 * C iq ip * P iq iq * M iq iq ^ 2 / 16 + 3 *
      C iq iq * P iq ip * M iq iq ^ 2 / 32 + C ip ip * C ip iq * C iq ip * M iq ip / 8 - C ip ip *
      C iq ip * C iq iq * M iq iq / 4 - C ip ip * P ip ip * M iq ip * M iq iq / 8 + C ip ip *
      P iq ip * M ip ip * M iq iq / 8 + C ip ip * P iq ip * M ip iq * M iq ip / 64 + C ip ip *
      P iq iq * M ip ip * M iq ip / 8 - C ip iq * C iq ip * C iq iq * M iq ip / 8 + C ip iq *
      P iq ip * M ip ip * M iq ip / 32 + 5 * C ip iq * P iq ip * M iq ip * M iq iq / 32 - C iq ip *
      P ip ip * M ip iq * M iq ip / 32 - C iq ip * P ip iq * M ip ip * M iq ip / 4 + C iq ip *
      P ip iq * M iq ip * M iq iq / 2 + 5 * C iq ip * P iq ip * M ip ip * M ip iq / 32 - 9 *
      C iq ip * P iq ip * M ip iq * M iq iq / 32 + C iq ip * P iq iq * M ip ip * M iq iq / 4 + 7 *
      C iq ip * P iq iq * M ip iq * M iq ip / 32 + C iq iq * P ip ip * M iq ip * M iq iq / 8 -
      C iq iq * P iq ip * M ip ip * M iq iq / 8 - C iq iq * P iq ip * M ip iq * M iq ip / 64 -
      C iq iq * P iq iq * M ip ip * M iq ip / 8) +
  ci ν ^ 2 * (-C iq ip ^ 2 * path1 R (-1) (rowS C 0) (colS M 1) / 4 - C iq ip ^ 2 *
      path1 R 1 (rowS M 0) (colS C 1) / 4 + M ip ip ^ 2 * path1 R (-1) (rowS C 1) (colS P 0) / 8 +
      M ip ip ^ 2 * path1 R (-3) (rowS P 1) (colS C 0) / 8 + M iq iq ^ 2 *
      path1 R 3 (rowS C 1) (colS P 0) / 8 + M iq iq ^ 2 * path1 R 1 (rowS P 1) (colS C 0) / 8 -
      C ip ip * C iq ip * path1 R (-1) (rowS C 1) (colS M 1) / 4 - C ip ip * C iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 4 - C ip ip * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 16 - C ip ip * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 - C ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 - C ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C ip iq * C iq ip *
      path1 R (-1) (rowS C 1) (colS M 0) / 4 - C ip iq * C iq ip *
      path1 R 1 (rowS M 1) (colS C 0) / 4 + C ip iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 0) / 8 + C ip iq * P iq ip *
      path1 R (-1) (rowS M 1) (colS M 0) / 8 - C ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS C 0) / 4 - C ip iq * M iq ip *
      path1 R 1 (rowS M 1) (colS P 0) / 4 - C ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 + C iq ip * C iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 + C iq ip * C iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 4 - C iq ip * P ip ip *
      path1 R 1 (rowS M 0) (colS M 0) / 4 + C iq ip * P ip ip *
      path1 R (-1) (rowS M 0) (colS M 0) / 8 + C iq ip * P ip ip *
      path1 R 1 (rowS M 1) (colS M 1) / 8 + C iq ip * P ip iq *
      path1 R 1 (rowS M 1) (colS M 0) / 4 + C iq ip * P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 - C iq ip * P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) / 8 - C iq ip * P iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) / 8 + C iq ip * P iq iq *
      path1 R (-1) (rowS M 0) (colS M 0) / 8 + C iq ip * P iq iq *
      path1 R 1 (rowS M 1) (colS M 1) / 8 - C iq ip * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 1) / 4 - C iq ip * M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) / 4 + C iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) / 4 + C iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) / 4 - C iq ip * M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) / 4 - C iq ip * M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) / 4 - C iq ip * M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 - C iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS C 0) / 4 - C iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS P 0) / 4 - C iq ip * M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 - C iq ip * M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 - C iq ip * M ip iq *
      path1 R (-3) (rowS P 1) (colS M 0) / 4 - C iq ip * M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) / 4 - C iq ip * M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) / 4 - C iq ip * M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) / 4 - C iq ip * M iq iq *
      path1 R 1 (rowS C 0) (colS C 0) / 4 + C iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS C 1) / 4 - C iq ip * M iq iq *
      path1 R 3 (rowS M 0) (colS P 0) / 4 + C iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS P 1) / 4 - C iq ip * M iq iq *
      path1 R (-1) (rowS P 0) (colS M 0) / 4 + C iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 1) / 4 + C iq iq * P iq ip *
      path1 R 1 (rowS M 1) (colS M 1) / 16 + C iq iq * P iq iq *
      path1 R (-1) (rowS M 1) (colS M 0) / 4 + C iq iq * M iq iq *
      path1 R 1 (rowS C 1) (colS C 0) / 4 + C iq iq * M iq iq *
      path1 R 3 (rowS M 1) (colS P 0) / 4 + C iq iq * M iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) / 4 + P ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 + P ip ip * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 4 + P ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 0) / 4 + P ip ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 0) / 4 + P iq ip * M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 8 + P iq ip * M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) / 8 - P iq ip * M ip ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 + P iq ip * M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) / 8 + P iq ip * M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) / 8 - P iq ip * M ip ip *
      path1 R 1 (rowS M 1) (colS C 1) / 4 - P iq ip * M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 16 - P iq ip * M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) / 16 - P iq ip * M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) / 16 - P iq ip * M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) / 16 - P iq ip * M iq iq *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 + P iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS M 1) / 8 + P iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 1) / 8 - P iq ip * M iq iq *
      path1 R 1 (rowS M 0) (colS C 0) / 4 + P iq ip * M iq iq *
      path1 R 1 (rowS M 1) (colS C 1) / 8 + P iq ip * M iq iq *
      path1 R 3 (rowS M 1) (colS C 1) / 8 + P iq iq * M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) / 4 + P iq iq * M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) / 4 + P iq iq * M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) / 4 - P iq iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS M 1) / 4 - P iq iq * M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) / 4 + P iq iq * M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) / 4 - P iq iq * M iq ip *
      path1 R 1 (rowS M 1) (colS C 1) / 4 - P iq iq * M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) / 4 - P iq iq * M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) / 2 - P iq iq * M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) / 2 + M ip ip * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 1) / 4 + M ip ip * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 1) / 4 - M ip ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 0) / 4 - M ip ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 0) / 4 - M ip iq * M iq ip *
      path1 R (-1) (rowS C 1) (colS P 0) / 16 - M ip iq * M iq ip *
      path1 R (-3) (rowS P 1) (colS C 0) / 16 + M iq ip * M iq iq *
      path1 R 3 (rowS C 0) (colS P 0) / 4 - M iq ip * M iq iq *
      path1 R 1 (rowS C 1) (colS P 1) / 4 - M iq ip * M iq iq *
      path1 R (-1) (rowS C 1) (colS P 1) / 4 + M iq ip * M iq iq *
      path1 R 1 (rowS P 0) (colS C 0) / 4 - M iq ip * M iq iq *
      path1 R (-1) (rowS P 1) (colS C 1) / 4 - M iq ip * M iq iq *
      path1 R (-3) (rowS P 1) (colS C 1) / 4) +
  ci ν * (-C iq ip * path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) / 2 - C iq ip *
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) / 2 + C iq ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS M 1) / 2 + C iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS C 1) / 2 - C iq ip *
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) / 2 - C iq ip *
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) / 2 - C iq ip *
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) / 2 + C iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS C 1) / 2 + C iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS P 1) / 2 + C iq ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS M 1) / 2 - C iq ip *
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) / 2 + C iq ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS M 1) / 2 + P ip ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 + P ip ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 - P iq ip *
      path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) / 4 + P iq ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS M 1) / 4 - P iq ip *
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) / 4 - P iq ip *
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) / 4 + P iq ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS M 1) / 4 + P iq ip *
      path2 R 1 3 (rowS M 1) M.toBlocks₂₂ (colS C 1) / 4 - P iq iq *
      path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) / 2 - P iq iq *
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) / 2 - P iq iq *
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) / 2 - M ip ip *
      path2 R (-1) (-1) (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 - M ip ip *
      path2 R (-1) 1 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 - M ip ip *
      path2 R (-1) (-3) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 - M ip ip *
      path2 R 1 1 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 - M ip ip *
      path2 R 1 (-1) (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 - M ip ip *
      path2 R (-3) (-3) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 - M ip ip *
      path2 R (-3) (-1) (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + M iq iq *
      path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) / 2 + M iq iq *
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) / 2 + M iq iq *
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) / 2 + M iq iq *
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) / 2 + M iq iq *
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) / 2 + M iq iq *
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) / 2 + M iq iq *
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) / 2 + path1 R 3 (rowS C 0) (colS P 0) *
      path1 R 1 (rowS M 1) (colS M 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R (-1) (rowS C 1) (colS C 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R 1 (rowS M 1) (colS P 0) / 2 - path1 R (-1) (rowS C 0) (colS M 0) *
      path1 R (-3) (rowS P 1) (colS M 0) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R (-1) (rowS C 1) (colS M 1) / 2 + path1 R 1 (rowS C 1) (colS C 0) *
      path1 R 1 (rowS M 1) (colS C 1) / 2 + path1 R 3 (rowS C 1) (colS P 0) *
      path1 R 1 (rowS M 1) (colS M 1) / 4 - path1 R (-1) (rowS C 1) (colS C 0) *
      path1 R 1 (rowS M 0) (colS C 0) / 2 + path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 2 + path1 R (-1) (rowS C 1) (colS M 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 2 - path1 R (-1) (rowS C 1) (colS P 0) *
      path1 R (-1) (rowS M 0) (colS M 0) / 4 - path1 R (-1) (rowS C 1) (colS P 1) *
      path1 R (-1) (rowS M 1) (colS M 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path1 R 1 (rowS M 1) (colS P 0) / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      path1 R (-3) (rowS P 1) (colS M 0) / 2 - path1 R (-1) (rowS M 0) (colS M 0) *
      path1 R (-3) (rowS P 1) (colS C 0) / 4 + path1 R 1 (rowS M 1) (colS C 1) *
      path1 R 3 (rowS M 1) (colS P 0) / 2 + path1 R 1 (rowS M 1) (colS C 1) *
      path1 R (-1) (rowS P 1) (colS M 0) / 2 + path1 R 1 (rowS M 1) (colS M 0) *
      path1 R 1 (rowS P 0) (colS C 0) / 2 + path1 R 1 (rowS M 1) (colS M 1) *
      path1 R 1 (rowS P 1) (colS C 0) / 4 - path1 R (-1) (rowS M 1) (colS M 0) *
      path1 R (-3) (rowS P 1) (colS C 1) / 2 + C ip ip * C iq ip *
      pathSq R (-1) (rowS C 0) (colS M 0) / 2 - C ip ip * C iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 2 + C ip ip * C iq ip *
      pathSq R 1 (rowS M 0) (colS C 0) / 2 - C ip ip * C iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 - C ip ip * P ip ip *
      pathSq R 1 (rowS M 1) (colS M 0) / 2 + C ip ip * P iq ip *
      pathSq R (-1) (rowS M 0) (colS M 0) / 4 - C ip ip * P iq ip *
      pathSq R 1 (rowS M 1) (colS M 1) / 4 + C ip ip * P iq iq *
      pathSq R (-1) (rowS M 1) (colS M 0) / 2 + C ip ip * M ip ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 2 + C ip ip * M ip ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + C ip ip * M ip ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 2 - C ip ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS C 0) / 2 - C ip ip * M iq iq *
      pathSq R 3 (rowS M 1) (colS P 0) / 2 - C ip ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS M 0) / 2 - C ip iq * C iq ip *
      pathSq R (-1) (rowS C 1) (colS M 0) / 2 - C ip iq * C iq ip *
      pathSq R 1 (rowS M 1) (colS C 0) / 2 + C ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS C 0) / 2 + C ip iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS P 0) / 2 + C ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS M 0) / 2 + C iq ip * M ip ip *
      pathSq R (-1) (rowS C 1) (colS C 1) / 2 + C iq ip * M ip ip *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 + C iq ip * M ip ip *
      pathSq R (-3) (rowS P 1) (colS M 1) / 2 + C iq ip * M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) / 2 + C iq ip * M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) / 2 + C iq ip * M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) / 2 - C iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS C 1) / 2 - C iq ip * M iq iq *
      pathSq R 1 (rowS M 1) (colS P 1) / 2 - C iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS M 1) / 2 - P iq ip * M ip iq *
      pathSq R (-1) (rowS C 1) (colS M 0) / 4 - P iq ip * M ip iq *
      pathSq R 1 (rowS M 1) (colS C 0) / 4 + P iq ip * M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) / 4 + P iq ip * M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) / 4 - P iq iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS M 1) / 2 + P iq iq * M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) / 2 - P iq iq * M iq ip *
      pathSq R 1 (rowS M 1) (colS C 1) / 2 + P iq iq * M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) / 2 + M ip iq * M iq ip *
      pathSq R (-1) (rowS C 1) (colS P 0) / 4 + M ip iq * M iq ip *
      pathSq R (-3) (rowS P 1) (colS C 0) / 4 - M iq ip * M iq iq *
      pathSq R 1 (rowS C 1) (colS P 1) / 2 + M iq ip * M iq iq *
      pathSq R (-1) (rowS C 1) (colS P 1) / 2 - M iq ip * M iq iq *
      pathSq R (-1) (rowS P 1) (colS C 1) / 2 + M iq ip * M iq iq *
      pathSq R (-3) (rowS P 1) (colS C 1) / 2) +
  (pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) +
      pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), M.toBlocks₂₂, R 1] (colS C 0) +
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS C 1)
      [R (-1), M.toBlocks₂₂, R 1, M.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS C 1) [R (-1), P.toBlocks₂₂,
      R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1,
      C.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) + pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) +
      pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, C.toBlocks₂₂, R 3] (colS P 0) + pathW (rowS M 1)
      [R 1, M.toBlocks₂₂, R 3, P.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂,
      R (-1), C.toBlocks₂₂, R (-1)] (colS M 0) + pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1),
      M.toBlocks₂₂, R 1] (colS C 0) + pathW (rowS P 1) [R (-3), C.toBlocks₂₂, R (-3), M.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) + pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), M.toBlocks₂₂,
      R 1] (colS C 0) + C ip ip ^ 2 * pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) +
      C ip ip ^ 2 * pathW (rowS M 1) [R 1, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS C 1)
      [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1),
      M.toBlocks₂₂, R 1, R 1] (colS C 0) - C ip ip * pathW (rowS C 1) [R (-1), R (-1), C.toBlocks₂₂,
      R (-1)] (colS M 0) - C ip ip * pathW (rowS C 1) [R (-1), R (-1), M.toBlocks₂₂,
      R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS C 0) -
      C ip ip * pathW (rowS M 1) [R 1, M.toBlocks₂₂, R 3, R 3] (colS P 0) - C ip ip *
      pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip * pathW (rowS M 1)
      [R 1, R 1, C.toBlocks₂₂, R 1] (colS C 0) - C ip ip * pathW (rowS M 1) [R 1, R 1, M.toBlocks₂₂,
      R 3] (colS P 0) - C ip ip * pathW (rowS M 1) [R 1, R 1, P.toBlocks₂₂, R (-1)] (colS M 0) -
      C ip ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1), R (-1)] (colS M 0) - C ip ip *
      pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂, R (-1)] (colS M 0) - M iq ip *
      pathW (rowS C 1) [R (-1), C.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
      pathW (rowS C 1) [R (-1), M.toBlocks₂₂, R 1, R 1] (colS P 1) - M iq ip * pathW (rowS C 1)
      [R (-1), P.toBlocks₂₂, R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS C 1) [R (-1),
      R (-1), C.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      M.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS C 1) [R (-1), R (-1), P.toBlocks₂₂,
      R (-3)] (colS M 1) - M iq ip * pathW (rowS M 1) [R 1, C.toBlocks₂₂, R 1, R 1] (colS P 1) -
      M iq ip * pathW (rowS M 1) [R 1, P.toBlocks₂₂, R (-1), R (-1)] (colS C 1) - M iq ip *
      pathW (rowS M 1) [R 1, R 1, C.toBlocks₂₂, R 1] (colS P 1) - M iq ip * pathW (rowS M 1) [R 1,
      R 1, P.toBlocks₂₂, R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), C.toBlocks₂₂,
      R (-3), R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), M.toBlocks₂₂, R (-1),
      R (-1)] (colS C 1) - M iq ip * pathW (rowS P 1) [R (-3), R (-3), C.toBlocks₂₂,
      R (-3)] (colS M 1) - M iq ip * pathW (rowS P 1) [R (-3), R (-3), M.toBlocks₂₂,
      R (-1)] (colS C 1) - path1 R 1 (rowS C 0) (colS C 0) * pathSq R (-1) (rowS C 1) (colS M 0) -
      path1 R 1 (rowS C 0) (colS C 0) * pathSq R 1 (rowS M 1) (colS C 0) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-1) (rowS C 1) (colS C 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R 1 (rowS M 1) (colS P 1) -
      path1 R (-1) (rowS C 1) (colS M 0) * pathSq R (-3) (rowS P 1) (colS M 1) -
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R (-1) (rowS C 1) (colS M 0) -
      path1 R 3 (rowS M 0) (colS P 0) * pathSq R 1 (rowS M 1) (colS C 0) -
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-1) (rowS C 1) (colS C 1) -
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R 1 (rowS M 1) (colS P 1) -
      path1 R 1 (rowS M 1) (colS C 0) * pathSq R (-3) (rowS P 1) (colS M 1) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R (-1) (rowS C 1) (colS M 0) -
      path1 R (-1) (rowS P 0) (colS M 0) * pathSq R 1 (rowS M 1) (colS C 0) + C ip ip * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS C 1) + C ip ip * M iq ip * pathW (rowS M 1)
      [R 1, R 1, R 1] (colS P 1) + C ip ip * M iq ip * pathW (rowS P 1) [R (-3), R (-3),
      R (-3)] (colS M 1) + C iq iq * M iq ip * pathW (rowS C 1) [R (-1), R (-1),
      R (-1)] (colS C 1) + C iq iq * M iq ip * pathW (rowS M 1) [R 1, R 1, R 1] (colS P 1) +
      C iq iq * M iq ip * pathW (rowS P 1) [R (-3), R (-3), R (-3)] (colS M 1) + P ip iq * M iq ip *
      pathW (rowS C 1) [R (-1), R (-1), R (-1)] (colS M 0) + P ip iq * M iq ip * pathW (rowS M 1)
      [R 1, R 1, R 1] (colS C 0))

/-! ### The third-order harmonics as functions of `(ν, R, C, P, M)` -/

/-- The third-order harmonic `c₃(−3)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c3_m3`). -/
def resC3m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C _P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-path2 R (-3) (-1) (rowS C 0) M.toBlocks₂₂ (colS M 0) * ci ν / 4 -
      path2 R (-1) (-1) (rowS M 0) C.toBlocks₂₂ (colS M 0) * ci ν / 4 -
      path2 R (-1) 1 (rowS M 0) M.toBlocks₂₂ (colS C 0) * ci ν / 4 + C ip ip *
      pathSq R (-1) (rowS M 0) (colS M 0) * ci ν / 4 + C ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ 2 / 8 - C iq ip *
      path1 R (-1) (rowS M 0) (colS M 1) * ci ν ^ 2 / 8 + M ip ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ 2 / 8 + M ip ip *
      path1 R (-3) (rowS C 0) (colS M 0) * ci ν ^ 2 / 8 + M ip ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ 2 / 8 + M ip ip *
      path1 R (-1) (rowS M 0) (colS C 0) * ci ν ^ 2 / 8 - M ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ 2 / 16 - M ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ 2 / 16 - M iq ip *
      path1 R (-3) (rowS C 0) (colS M 1) * ci ν ^ 2 / 16 - M iq ip *
      path1 R (-1) (rowS M 0) (colS C 1) * ci ν ^ 2 / 16 + M iq ip *
      pathSq R (-3) (rowS C 0) (colS M 1) * ci ν / 4 + M iq ip *
      pathSq R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 64 + C ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 32 + 3 * C ip iq *
      M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 32 - C iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq *
      M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 64,
      -path2 R (-3) (-1) (rowS C 1) M.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) (-1) (rowS M 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) 1 (rowS M 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 - C ip ip *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ 2 / 4 + C ip ip *
      pathSq R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + C ip iq * M iq ip ^ 2 *
      ci ν ^ (3 : ℕ) / 4 - C iq ip * M ip ip ^ 2 * ci ν ^ (3 : ℕ) / 16 - C iq ip *
      M iq iq ^ 2 * ci ν ^ (3 : ℕ) / 8 + C iq ip * path1 R (-1) (rowS M 0) (colS M 0) *
      ci ν ^ 2 / 8 - C iq ip * path1 R (-1) (rowS M 1) (colS M 1) * ci ν ^ 2 / 4 +
      C iq iq * path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R (-3) (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R (-1) (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 + M iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ 2 / 4 - M iq ip *
      path1 R (-3) (rowS C 1) (colS M 1) * ci ν ^ 2 / 4 + M iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ 2 / 4 - M iq ip *
      path1 R (-1) (rowS M 1) (colS C 1) * ci ν ^ 2 / 4 + M iq ip *
      pathSq R (-3) (rowS C 1) (colS M 1) * ci ν / 2 + M iq ip *
      pathSq R (-1) (rowS M 1) (colS C 1) * ci ν / 2 - M iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 - M iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 + C ip ip * M ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C ip ip * M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 8 + C iq ip * M ip ip *
      M iq iq * ci ν ^ (3 : ℕ) / 8 + 7 * C iq ip * M ip iq * M iq ip * ci ν ^ (3 : ℕ) / 32 -
      C iq iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 8 + C iq iq * M iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 8] (R (-3) *ᵥ ((-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 -
      path1 R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq * M iq ip * ci ν ^ 2 / 4 -
      C iq ip * M ip iq * ci ν ^ 2 / 4) • (colS M 0) + (M ip ip ^ 2 *
      ci ν ^ 2 / 8 - path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip *
      ci ν ^ 2 / 16) • (colS C 0) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 +
      M ip ip * M iq ip * ci ν ^ 2 / 4 - M iq ip * M iq iq * ci ν ^ 2 / 4) •
      (colS C 1) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
      (R (-3) *ᵥ (colS M 0)) + (-path1 R (-1) (rowS C 1) (colS M 0) -
      path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
      ci ν / 2) • (R (-3) *ᵥ (colS M 1)) + (M ip iq * M iq ip * ci ν / 4) •
      (R (-3) *ᵥ (colS C 0)) + (M iq ip * M iq iq * ci ν / 2) • (R (-3) *ᵥ (colS C 1)) +
      (C iq ip * ci ν / 2) • (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R (-3) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))

/-- The third-order harmonic `c₃(−1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c3_m1`). -/
def resC3m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![-path2 R (-1) (-1) (rowS C 0) C.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-1) 1 (rowS C 0) M.toBlocks₂₂ (colS C 0) * ci ν / 2 -
      path2 R 1 1 (rowS M 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 -
      path2 R 1 3 (rowS M 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 -
      path2 R 1 (-1) (rowS M 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 -
      path2 R (-3) (-1) (rowS P 0) M.toBlocks₂₂ (colS M 0) * ci ν / 2 + C ip ip *
      pathSq R (-1) (rowS C 0) (colS M 0) * ci ν / 2 + C ip ip *
      pathSq R 1 (rowS M 0) (colS C 0) * ci ν / 2 - C ip iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 - C ip iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 - C iq ip *
      path1 R (-1) (rowS C 0) (colS M 1) * ci ν ^ 2 / 4 - C iq ip *
      path1 R 1 (rowS M 0) (colS C 1) * ci ν ^ 2 / 4 - P ip ip * M ip ip ^ 2 *
      ci ν ^ (3 : ℕ) / 16 - P ip ip * path1 R 1 (rowS M 0) (colS M 0) * ci ν ^ 2 / 4 +
      P ip ip * path1 R (-1) (rowS M 0) (colS M 0) * ci ν ^ 2 / 8 + P ip iq *
      path1 R (-1) (rowS M 1) (colS M 0) * ci ν ^ 2 / 4 - P iq ip *
      path1 R 1 (rowS M 0) (colS M 1) * ci ν ^ 2 / 8 - M ip ip *
      path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R (-1) (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R 1 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 - M ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 - M ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R (-3) (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 - M ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ 2 / 4 - M ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 4 - M ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 4 - M iq ip *
      path1 R (-1) (rowS C 0) (colS C 1) * ci ν ^ 2 / 4 - M iq ip *
      path1 R 1 (rowS M 0) (colS P 1) * ci ν ^ 2 / 4 - M iq ip *
      path1 R (-3) (rowS P 0) (colS M 1) * ci ν ^ 2 / 4 + M iq ip *
      pathSq R (-1) (rowS C 0) (colS C 1) * ci ν / 2 + M iq ip *
      pathSq R 1 (rowS M 0) (colS P 1) * ci ν / 2 + M iq ip *
      pathSq R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8 + C ip ip * C iq ip * M ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq ip *
      M iq iq * ci ν ^ (3 : ℕ) / 8 - C ip iq * C iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      C iq iq * M ip iq * ci ν ^ (3 : ℕ) / 8 - P ip ip * M ip iq * M iq ip *
      ci ν ^ (3 : ℕ) / 32 - P ip iq * M ip ip * M iq ip * ci ν ^ (3 : ℕ) / 4 + P ip iq *
      M iq ip * M iq iq * ci ν ^ (3 : ℕ) / 4 + P iq ip * M ip ip * M ip iq *
      ci ν ^ (3 : ℕ) / 16 - P iq ip * M ip iq * M iq iq * ci ν ^ (3 : ℕ) / 16,
      0] (R (-1) *ᵥ ((path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
      path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν / 2 - C ip ip * C iq ip * ci ν ^ 2 / 4 + C iq ip * C iq iq *
      ci ν ^ 2 / 4 + P ip ip * M iq ip * ci ν ^ 2 / 4 - P iq ip * M ip ip *
      ci ν ^ 2 / 4 + P iq ip * M iq iq * ci ν ^ 2 / 8 - P iq iq * M iq ip *
      ci ν ^ 2 / 4) • (colS M 1) + (M ip ip ^ 2 * ci ν ^ 2 / 8 -
      path1 R (-1) (rowS M 0) (colS M 0) * ci ν / 4 - M ip iq * M iq ip * ci ν ^ 2 / 16) •
      (colS P 0) + (-path1 R (-1) (rowS M 1) (colS M 0) * ci ν / 2 + M ip ip * M iq ip *
      ci ν ^ 2 / 4 - M iq ip * M iq iq * ci ν ^ 2 / 4) • (colS P 1) +
      (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ 2 / 4 - C iq ip * M ip iq *
      ci ν ^ 2 / 4) • (colS C 0) + (-path1 R 1 (rowS C 0) (colS C 0) -
      path1 R 3 (rowS M 0) (colS P 0) - path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip *
      ci ν / 2 - P iq ip * M ip iq * ci ν / 4) • (R (-1) *ᵥ (colS M 0)) + (-C ip ip * C iq ip *
      ci ν / 2 - P iq iq * M iq ip * ci ν / 2) • (R (-1) *ᵥ (colS M 1)) + (M ip iq * M iq ip *
      ci ν / 4) • (R (-1) *ᵥ (colS P 0)) + (M iq ip * M iq iq * ci ν / 2) •
      (R (-1) *ᵥ (colS P 1)) + (C ip ip * M ip ip * ci ν / 2 + C ip iq * M iq ip * ci ν / 2) •
      (R (-1) *ᵥ (colS C 0)) + (-path1 R (-1) (rowS C 1) (colS M 0) -
      path1 R 1 (rowS M 1) (colS C 0) + C iq ip * M ip ip * ci ν / 2 - C iq ip * M iq iq *
      ci ν / 2) • (R (-1) *ᵥ (colS C 1)) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 0))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (C ip ip ^ 2 + P ip iq * M iq ip) •
      (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1))) + (-M iq ip) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-M iq ip) •
      (R (-1) *ᵥ (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1)))) + (-C ip ip) •
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (M.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))))))

/-- The third-order harmonic `c₃(1)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c3_p1`). -/
def resC3p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![0, path2 R 1 1 (rowS C 1) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 1 3 (rowS C 1) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 (-1) (rowS C 1) P.toBlocks₂₂ (colS M 0) * ci ν / 2 +
      path2 R 3 3 (rowS M 1) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 3 1 (rowS M 1) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R (-1) (-1) (rowS P 1) C.toBlocks₂₂ (colS M 0) * ci ν / 2 +
      path2 R (-1) 1 (rowS P 1) M.toBlocks₂₂ (colS C 0) * ci ν / 2 + C ip ip ^ 2 *
      C iq ip * ci ν ^ (3 : ℕ) / 8 - C ip ip * path1 R 1 (rowS C 1) (colS C 0) *
      ci ν ^ 2 / 4 - C ip ip * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 4 -
      C ip ip * path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 4 - C ip ip *
      pathSq R 1 (rowS C 1) (colS C 0) * ci ν / 2 - C ip ip * pathSq R 3 (rowS M 1) (colS P 0) *
      ci ν / 2 - C ip ip * pathSq R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip iq *
      C iq ip ^ 2 * ci ν ^ (3 : ℕ) / 8 + C iq ip * C iq iq ^ 2 * ci ν ^ (3 : ℕ) / 8 -
      C iq ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 + C iq ip *
      path1 R 1 (rowS C 1) (colS C 1) * ci ν ^ 2 / 4 - C iq ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 + C iq ip *
      path1 R 3 (rowS M 1) (colS P 1) * ci ν ^ 2 / 4 - C iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 + C iq ip *
      path1 R (-1) (rowS P 1) (colS M 1) * ci ν ^ 2 / 4 + C iq iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ 2 / 4 + C iq iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 4 + C iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 4 + P ip ip *
      path1 R 1 (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 + P ip ip *
      path1 R 3 (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 - P iq ip *
      path1 R (-1) (rowS C 0) (colS M 0) * ci ν ^ 2 / 4 + P iq ip *
      path1 R 1 (rowS C 1) (colS M 1) * ci ν ^ 2 / 8 - P iq ip *
      path1 R 1 (rowS M 0) (colS C 0) * ci ν ^ 2 / 4 + P iq ip *
      path1 R 3 (rowS M 1) (colS C 1) * ci ν ^ 2 / 8 - P iq iq *
      path1 R (-1) (rowS C 1) (colS M 0) * ci ν ^ 2 / 4 - P iq iq *
      path1 R 1 (rowS M 1) (colS C 0) * ci ν ^ 2 / 4 - M ip ip *
      path1 R 1 (rowS C 1) (colS P 0) * ci ν ^ 2 / 4 - M ip ip *
      path1 R (-1) (rowS P 1) (colS C 0) * ci ν ^ 2 / 4 + M iq ip *
      path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ 2 / 4 - M iq ip *
      path1 R 1 (rowS C 1) (colS P 1) * ci ν ^ 2 / 4 + M iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ 2 / 4 - M iq ip *
      path1 R (-1) (rowS P 1) (colS C 1) * ci ν ^ 2 / 4 - M iq ip *
      pathSq R 1 (rowS C 1) (colS P 1) * ci ν / 2 - M iq ip *
      pathSq R (-1) (rowS P 1) (colS C 1) * ci ν / 2 + M iq iq *
      path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ 2 / 8 + M iq iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ 2 / 8 - C ip ip * C iq ip * C iq iq *
      ci ν ^ (3 : ℕ) / 4 - C ip ip * P ip ip * M iq ip * ci ν ^ (3 : ℕ) / 8 + C ip ip * P iq ip *
      M ip ip * ci ν ^ (3 : ℕ) / 8 - 3 * C ip ip * P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 +
      C ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 8 + C ip iq * P iq ip * M iq ip *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P ip ip * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq ip *
      P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 - 3 * C iq ip * P iq ip * M ip iq *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * P iq iq * M ip ip * ci ν ^ (3 : ℕ) / 8 - C iq ip *
      P iq iq * M iq iq * ci ν ^ (3 : ℕ) / 16 + C iq iq * P ip ip * M iq ip *
      ci ν ^ (3 : ℕ) / 8 - C iq iq * P iq ip * M ip ip * ci ν ^ (3 : ℕ) / 8 + 3 * C iq iq *
      P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 32 - C iq iq * P iq iq * M iq ip *
      ci ν ^ (3 : ℕ) / 8] (R 1 *ᵥ ((path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
      path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ 2 / 8 +
      C iq ip * P ip iq * ci ν ^ 2 / 4) • (colS M 0) + (path1 R 3 (rowS C 1) (colS P 0) *
      ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip *
      ci ν ^ 2 / 16 + C iq ip * P ip ip * ci ν ^ 2 / 8 + C iq ip * P iq iq *
      ci ν ^ 2 / 8 + C iq iq * P iq ip * ci ν ^ 2 / 16) • (colS M 1) +
      (-path1 R (-1) (rowS C 0) (colS M 0) * ci ν / 2 - path1 R 1 (rowS M 0) (colS C 0) *
      ci ν / 2 - C ip iq * M iq ip * ci ν ^ 2 / 4 - C iq ip * M ip iq *
      ci ν ^ 2 / 4) • (colS P 0) + (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 +
      path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 + path1 R (-1) (rowS P 1) (colS M 0) *
      ci ν / 2 - C ip ip * C iq ip * ci ν ^ 2 / 4 + C iq ip * C iq iq *
      ci ν ^ 2 / 4 + P ip ip * M iq ip * ci ν ^ 2 / 4 - P iq ip * M ip ip *
      ci ν ^ 2 / 4 + P iq ip * M iq iq * ci ν ^ 2 / 8 - P iq iq * M iq ip *
      ci ν ^ 2 / 4) • (colS C 1) + (-C ip ip * P ip ip * ci ν / 2) • (R 1 *ᵥ (colS M 0)) +
      (-C ip ip * P iq ip * ci ν / 4) • (R 1 *ᵥ (colS M 1)) + (C ip ip * M ip ip * ci ν / 2 +
      C ip iq * M iq ip * ci ν / 2) • (R 1 *ᵥ (colS P 0)) +
      (-path1 R (-1) (rowS C 1) (colS M 0) - path1 R 1 (rowS M 1) (colS C 0) + C iq ip *
      M ip ip * ci ν / 2 - C iq ip * M iq iq * ci ν / 2) • (R 1 *ᵥ (colS P 1)) +
      (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
      path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
      ci ν / 4) • (R 1 *ᵥ (colS C 0)) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip *
      ci ν / 2) • (R 1 *ᵥ (colS C 1)) + (C iq ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (C iq ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 0))) + (P ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (C ip ip * M iq ip + C iq iq * M iq ip) •
      (R 1 *ᵥ (R 1 *ᵥ (colS P 1))) + (C ip ip ^ 2 + P ip iq * M iq ip) •
      (R 1 *ᵥ (R 1 *ᵥ (colS C 0))) + (-C ip ip) •
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) + (-C ip ip) •
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0)))) + (-M iq ip) •
      (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1)))) + (-M iq ip) •
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) +
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))))))

/-- The third-order harmonic `c₃(3)` in resolvent form, as a function of `(ν, R, C, P, M)`
(`c3_p3`). -/
def resC3p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![path2 R 3 3 (rowS C 0) C.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 3 1 (rowS C 0) P.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 5 3 (rowS M 0) P.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 1 (rowS P 0) C.toBlocks₂₂ (colS C 0) * ci ν / 2 +
      path2 R 1 3 (rowS P 0) M.toBlocks₂₂ (colS P 0) * ci ν / 2 +
      path2 R 1 (-1) (rowS P 0) P.toBlocks₂₂ (colS M 0) * ci ν / 2 - C ip ip *
      pathSq R 3 (rowS C 0) (colS P 0) * ci ν / 2 - C ip ip * pathSq R 1 (rowS P 0) (colS C 0) *
      ci ν / 2 + C ip iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ 2 / 8 + C ip iq *
      path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ 2 / 8 + C iq ip *
      path1 R 3 (rowS C 0) (colS P 1) * ci ν ^ 2 / 4 + C iq ip *
      path1 R 1 (rowS P 0) (colS C 1) * ci ν ^ 2 / 4 + P ip ip ^ 2 * M ip ip *
      ci ν ^ (3 : ℕ) / 16 - P ip ip * path1 R 1 (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 +
      P ip ip * path1 R 3 (rowS C 0) (colS C 0) * ci ν ^ 2 / 4 - P ip ip *
      path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 + P ip ip *
      path1 R 5 (rowS M 0) (colS P 0) * ci ν ^ 2 / 4 + P ip ip *
      path1 R 1 (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 - P ip ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ 2 / 4 + P ip iq *
      path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ 2 / 4 + P ip iq *
      path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 4 + P ip iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 4 + P iq ip *
      path1 R 3 (rowS C 0) (colS C 1) * ci ν ^ 2 / 8 + P iq ip *
      path1 R 5 (rowS M 0) (colS P 1) * ci ν ^ 2 / 8 + P iq ip *
      path1 R 1 (rowS P 0) (colS M 1) * ci ν ^ 2 / 8 - M ip ip *
      path1 R 1 (rowS P 0) (colS P 0) * ci ν ^ 2 / 4 + M ip ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ 2 / 8 + M ip iq *
      path1 R 3 (rowS P 1) (colS P 0) * ci ν ^ 2 / 12 - M iq ip *
      path1 R 1 (rowS P 0) (colS P 1) * ci ν ^ 2 / 4 - M iq ip *
      pathSq R 1 (rowS P 0) (colS P 1) * ci ν / 2 - C ip ip * C ip iq * P iq ip *
      ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq ip * P ip iq * ci ν ^ (3 : ℕ) / 8 - C ip iq *
      C iq ip * P ip ip * ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq ip * P iq iq *
      ci ν ^ (3 : ℕ) / 16 + C ip iq * C iq iq * P iq ip * ci ν ^ (3 : ℕ) / 32 + C iq ip *
      C iq iq * P ip iq * ci ν ^ (3 : ℕ) / 8 + P ip ip * P ip iq * M iq ip * ci ν ^ (3 : ℕ) / 4 -
      P ip ip * P iq ip * M ip iq * ci ν ^ (3 : ℕ) / 48 - 3 * P ip iq * P iq ip * M ip ip *
      ci ν ^ (3 : ℕ) / 32 + P ip iq * P iq ip * M iq iq * ci ν ^ (3 : ℕ) / 16 - P ip iq *
      P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 4 + P iq ip * P iq iq * M ip iq * ci ν ^ (3 : ℕ) / 48,
      path2 R 3 3 (rowS C 1) C.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 3 1 (rowS C 1) P.toBlocks₂₂ (colS C 0) * ci ν / 4 +
      path2 R 5 3 (rowS M 1) P.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 1 1 (rowS P 1) C.toBlocks₂₂ (colS C 0) * ci ν / 4 +
      path2 R 1 3 (rowS P 1) M.toBlocks₂₂ (colS P 0) * ci ν / 4 +
      path2 R 1 (-1) (rowS P 1) P.toBlocks₂₂ (colS M 0) * ci ν / 4 + C ip ip ^ 2 *
      P iq ip * ci ν ^ (3 : ℕ) / 64 - C ip ip * path1 R 3 (rowS C 1) (colS P 0) *
      ci ν ^ 2 / 16 - C ip ip * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ 2 / 16 -
      C ip ip * pathSq R 3 (rowS C 1) (colS P 0) * ci ν / 4 - C ip ip *
      pathSq R 1 (rowS P 1) (colS C 0) * ci ν / 4 + C iq ip ^ 2 * P ip iq *
      ci ν ^ (3 : ℕ) / 16 + C iq ip * path1 R 3 (rowS C 0) (colS P 0) * ci ν ^ 2 / 8 +
      C iq ip * path1 R 3 (rowS C 1) (colS P 1) * ci ν ^ 2 / 8 + C iq ip *
      path1 R 1 (rowS P 0) (colS C 0) * ci ν ^ 2 / 8 + C iq ip *
      path1 R 1 (rowS P 1) (colS C 1) * ci ν ^ 2 / 8 + C iq iq ^ 2 * P iq ip *
      ci ν ^ (3 : ℕ) / 64 + C iq iq * path1 R 3 (rowS C 1) (colS P 0) * ci ν ^ 2 / 16 +
      C iq iq * path1 R 1 (rowS P 1) (colS C 0) * ci ν ^ 2 / 16 + P ip ip ^ 2 *
      M iq ip * ci ν ^ (3 : ℕ) / 32 + P ip ip * path1 R 3 (rowS C 1) (colS C 0) *
      ci ν ^ 2 / 8 + P ip ip * path1 R 5 (rowS M 1) (colS P 0) * ci ν ^ 2 / 8 +
      P ip ip * path1 R 1 (rowS P 1) (colS M 0) * ci ν ^ 2 / 8 - P iq ip ^ 2 *
      M ip iq * ci ν ^ (3 : ℕ) / 64 - P iq ip * path1 R 1 (rowS C 0) (colS C 0) *
      ci ν ^ 2 / 16 + P iq ip * path1 R 3 (rowS C 1) (colS C 1) * ci ν ^ 2 / 16 -
      P iq ip * path1 R 3 (rowS M 0) (colS P 0) * ci ν ^ 2 / 16 + P iq ip *
      path1 R 5 (rowS M 1) (colS P 1) * ci ν ^ 2 / 16 - P iq ip *
      path1 R (-1) (rowS P 0) (colS M 0) * ci ν ^ 2 / 16 + P iq ip *
      path1 R 1 (rowS P 1) (colS M 1) * ci ν ^ 2 / 16 - 3 * P iq iq ^ 2 * M iq ip *
      ci ν ^ (3 : ℕ) / 32 + P iq iq * path1 R 1 (rowS C 1) (colS C 0) * ci ν ^ 2 / 8 +
      P iq iq * path1 R 3 (rowS M 1) (colS P 0) * ci ν ^ 2 / 8 + P iq iq *
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν ^ 2 / 8 - M ip ip *
      path1 R 1 (rowS P 1) (colS P 0) * ci ν ^ 2 / 8 + M iq ip *
      path1 R 3 (rowS P 0) (colS P 0) * ci ν ^ 2 / 16 - M iq ip *
      path1 R 1 (rowS P 1) (colS P 1) * ci ν ^ 2 / 16 - M iq ip *
      pathSq R 1 (rowS P 1) (colS P 1) * ci ν / 4 + M iq iq * path1 R 3 (rowS P 1) (colS P 0) *
      ci ν ^ 2 / 24 - C ip ip * C iq ip * P ip ip * ci ν ^ (3 : ℕ) / 32 - 3 * C ip ip *
      C iq ip * P iq iq * ci ν ^ (3 : ℕ) / 32 - C ip ip * C iq iq * P iq ip *
      ci ν ^ (3 : ℕ) / 32 + C iq ip * C iq iq * P ip ip * ci ν ^ (3 : ℕ) / 32 + 3 * C iq ip *
      C iq iq * P iq iq * ci ν ^ (3 : ℕ) / 32 + P ip ip * P iq ip * M iq iq *
      ci ν ^ (3 : ℕ) / 48 + P ip ip * P iq iq * M iq ip * ci ν ^ (3 : ℕ) / 16 + P ip iq *
      P iq ip * M iq ip * ci ν ^ (3 : ℕ) / 32 - P iq ip * P iq iq * M ip ip *
      ci ν ^ (3 : ℕ) / 16 + P iq ip * P iq iq * M iq iq *
      ci ν ^ (3 : ℕ) / 24] (R 3 *ᵥ ((P ip ip ^ 2 * ci ν ^ 2 / 8 +
      path1 R 3 (rowS P 0) (colS P 0) * ci ν / 4 + P ip iq * P iq ip * ci ν ^ 2 / 16) •
      (colS M 0) + (path1 R 3 (rowS P 1) (colS P 0) * ci ν / 6 + P ip ip * P iq ip *
      ci ν ^ 2 / 12 + P iq ip * P iq iq * ci ν ^ 2 / 24) • (colS M 1) +
      (path1 R 1 (rowS C 1) (colS C 0) * ci ν / 2 + path1 R 3 (rowS M 1) (colS P 0) * ci ν / 2 +
      path1 R (-1) (rowS P 1) (colS M 0) * ci ν / 2 - C ip ip * C iq ip * ci ν ^ 2 / 4 +
      C iq ip * C iq iq * ci ν ^ 2 / 4 + P ip ip * M iq ip * ci ν ^ 2 / 4 - P iq ip *
      M ip ip * ci ν ^ 2 / 4 + P iq ip * M iq iq * ci ν ^ 2 / 8 - P iq iq * M iq ip *
      ci ν ^ 2 / 4) • (colS P 1) + (path1 R 3 (rowS C 0) (colS P 0) * ci ν / 2 +
      path1 R 1 (rowS P 0) (colS C 0) * ci ν / 2 + C ip iq * P iq ip * ci ν ^ 2 / 8 +
      C iq ip * P ip iq * ci ν ^ 2 / 4) • (colS C 0) + (path1 R 3 (rowS C 1) (colS P 0) *
      ci ν / 4 + path1 R 1 (rowS P 1) (colS C 0) * ci ν / 4 - C ip ip * P iq ip *
      ci ν ^ 2 / 16 + C iq ip * P ip ip * ci ν ^ 2 / 8 + C iq ip * P iq iq *
      ci ν ^ 2 / 8 + C iq iq * P iq ip * ci ν ^ 2 / 16) • (colS C 1) +
      (-path1 R 1 (rowS C 0) (colS C 0) - path1 R 3 (rowS M 0) (colS P 0) -
      path1 R (-1) (rowS P 0) (colS M 0) - C ip iq * C iq ip * ci ν / 2 - P iq ip * M ip iq *
      ci ν / 4) • (R 3 *ᵥ (colS P 0)) + (-C ip ip * C iq ip * ci ν / 2 - P iq iq * M iq ip *
      ci ν / 2) • (R 3 *ᵥ (colS P 1)) + (-C ip ip * P ip ip * ci ν / 2) • (R 3 *ᵥ (colS C 0)) +
      (-C ip ip * P iq ip * ci ν / 4) • (R 3 *ᵥ (colS C 1)) + (P ip ip * ci ν / 2) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 0))) + (P iq ip * ci ν / 4) •
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 0))) + (P iq ip * ci ν / 4) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS M 1))) + (-M ip ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 0))) + (C iq ip * ci ν / 2) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 1))) + (C iq ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 1))) + (P ip ip * ci ν / 2) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 0))) + (P iq ip * ci ν / 4) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS C 1))) + (C ip ip ^ 2 + P ip iq * M iq ip) •
      (R 3 *ᵥ (R 3 *ᵥ (colS P 0))) + (-M iq ip) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (R 3 *ᵥ (colS P 0)))) + (-M iq ip) •
      (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1)))) + (-C ip ip) •
      (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0)))) + (-C ip ip) •
      (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))) +
      (M.toBlocks₂₂ *ᵥ (R 5 *ᵥ (P.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (M.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (P.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS M 0))))) +
      (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS C 0))))) +
      (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (C.toBlocks₂₂ *ᵥ (R 3 *ᵥ (colS P 0)))))))

end ResolventForm

/-! ## The harmonic recursion in resolvent form -/

section Recursion

variable (D : HData Y)

omit [DecidableEq Y] in
/-- **The conjugate of `c₂(-3)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC2m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC2m3 ν R C P M) = Sum.elim ![path1 R 1 (rowS P 0) (colS P 1) * ci ν / 2 -
        P ip ip * P ip iq * ci ν ^ 2 / 4 + P ip iq * P iq iq * ci ν ^ 2 / 4,
        P iq iq ^ 2 * ci ν ^ 2 / 8 + path1 R 1 (rowS P 1) (colS P 1) * ci ν / 4 -
        P ip iq * P iq ip * ci ν ^ 2 / 16] (R 3 *ᵥ ((P iq iq * ci ν / 2) •
        (colS P 1) + (-P ip iq) • (R 3 *ᵥ (colS P 0)) + (P.toBlocks₂₂ *ᵥ (R 1 *ᵥ
        (colS P 1))))) := by
  have hM := star_Am hP
  rw [resC2m3, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hP, hM, swap_ip, swap_iq, star_path1 hR hP hP, star_path1 hR hP hM,
      star_path1 hR hM hP,
      star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hP, hM, swap_ip, swap_iq, star_path1 hR hP hP, star_path1 hR hP hM,
      star_path1 hR hM hP,
      star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hP, star_colS_eq hM, star_mul',
      star_div₀, star_ci, star_ofNat, star_pow, hP, hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg,
      neg_neg]
    module

/-- The conjugate of the second-order harmonic `c₂(-3)` in resolvent form (real harmonic
data). -/
@[tmio T, powerlib_foundation] theorem cj_c2_m3
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c2 (-3)) = Sum.elim ![path1 D.res 1 (rowS D.Ap 0) (colS D.Ap 1) * ci D.ν / 2 -
        D.Ap ip ip * D.Ap ip iq * ci D.ν ^ 2 / 4 + D.Ap ip iq * D.Ap iq iq * ci D.ν ^ 2 / 4,
        D.Ap iq iq ^ 2 * ci D.ν ^ 2 / 8 + path1 D.res 1 (rowS D.Ap 1) (colS D.Ap 1) * ci D.ν / 4 -
        D.Ap ip iq * D.Ap iq ip * ci D.ν ^ 2 / 16] (D.res 3 *ᵥ ((D.Ap iq iq * ci D.ν / 2) •
        (colS D.Ap 1) + (-D.Ap ip iq) • (D.res 3 *ᵥ (colS D.Ap 0)) + (D.Ap.toBlocks₂₂ *ᵥ (D.res 1 *ᵥ
        (colS D.Ap 1))))) := by
  rw [c2_m3 D hP]; exact cj_resC2m3 _ _ _ _ _ (res_map_star D) hP

omit [DecidableEq Y] in
/-- **The conjugate of `c₂(-1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC2m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC2m1 ν R C P M) = Sum.elim ![0,
        path1 R 1 (rowS C 1) (colS P 1) * ci ν / 2 +
        path1 R (-1) (rowS P 1) (colS C 1) * ci ν / 2 - C ip iq * P iq ip *
        ci ν ^ 2 / 4 - C iq ip * P ip iq * ci ν ^ 2 / 4] (R 1 *ᵥ ((-C ip iq *
        ci ν / 2) • (colS P 0) + (P iq iq * ci ν / 2) • (colS C 1) + (-C iq iq) •
        (R 1 *ᵥ (colS P 1)) + (-P ip iq) • (R 1 *ᵥ (colS C 0)) + (P.toBlocks₂₂ *ᵥ
        (R (-1) *ᵥ (colS C 1))) + (C.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))))) := by
  have hM := star_Am hP
  rw [resC2m1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg]
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow, hC, hP,
      hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg]
    module

/-- The conjugate of the second-order harmonic `c₂(-1)` in resolvent form (real harmonic
data). -/
@[tmio T, powerlib_foundation] theorem cj_c2_m1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c2 (-1)) = Sum.elim ![0,
        path1 D.res 1 (rowS D.C 1) (colS D.Ap 1) * ci D.ν / 2 +
        path1 D.res (-1) (rowS D.Ap 1) (colS D.C 1) * ci D.ν / 2 - D.C ip iq * D.Ap iq ip *
        ci D.ν ^ 2 / 4 - D.C iq ip * D.Ap ip iq * ci D.ν ^ 2 / 4] (D.res 1 *ᵥ ((-D.C ip iq *
        ci D.ν / 2) • (colS D.Ap 0) + (D.Ap iq iq * ci D.ν / 2) • (colS D.C 1) + (-D.C iq iq) •
        (D.res 1 *ᵥ (colS D.Ap 1)) + (-D.Ap ip iq) • (D.res 1 *ᵥ (colS D.C 0)) + (D.Ap.toBlocks₂₂ *ᵥ
        (D.res (-1) *ᵥ (colS D.C 1))) + (D.C.toBlocks₂₂ *ᵥ (D.res 1 *ᵥ (colS D.Ap 1))))) := by
  rw [c2_m1 D hC]; exact cj_resC2m1 _ _ _ _ _ (res_map_star D) hC hP

omit [DecidableEq Y] in
/-- **The conjugate of `c₂(1)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC2p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC2p1 ν R C P M) = Sum.elim ![-path1 R (-1) (rowS C 0) (colS C 1) * ci ν / 2 -
        path1 R 1 (rowS M 0) (colS P 1) * ci ν / 2 -
        path1 R (-3) (rowS P 0) (colS M 1) * ci ν / 2 + C ip ip * C ip iq *
        ci ν ^ 2 / 4 - C ip iq * C iq iq * ci ν ^ 2 / 4 + P ip ip * M ip iq *
        ci ν ^ 2 / 8 - P ip iq * M ip ip * ci ν ^ 2 / 4 + P ip iq * M iq iq *
        ci ν ^ 2 / 4 - P iq iq * M ip iq * ci ν ^ 2 / 4,
        0] (R (-1) *ᵥ ((P iq iq * ci ν / 2) • (colS M 1) + (-M ip iq * ci ν / 4) •
        (colS P 0) + (-M iq iq * ci ν / 2) • (colS P 1) + (-C ip iq * ci ν / 2) •
        (colS C 0) + (-P ip iq) • (R (-1) *ᵥ (colS M 0)) + (-C iq iq) • (R (-1) *ᵥ
        (colS C 1)) + (M.toBlocks₂₂ *ᵥ (R 1 *ᵥ (colS P 1))) + (P.toBlocks₂₂ *ᵥ
        (R (-3) *ᵥ (colS M 1))) + (C.toBlocks₂₂ *ᵥ (R (-1) *ᵥ (colS C 1))))) := by
  have hM := star_Am hP
  rw [resC2p1, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg]
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow, hC, hP,
      hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg]
    module

/-- The conjugate of the second-order harmonic `c₂(1)` in resolvent form (real harmonic
data). -/
@[tmio T, powerlib_foundation] theorem cj_c2_p1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c2 1) = Sum.elim ![-path1 D.res (-1) (rowS D.C 0) (colS D.C 1) * ci D.ν / 2 -
        path1 D.res 1 (rowS D.Am 0) (colS D.Ap 1) * ci D.ν / 2 -
        path1 D.res (-3) (rowS D.Ap 0) (colS D.Am 1) * ci D.ν / 2 + D.C ip ip * D.C ip iq *
        ci D.ν ^ 2 / 4 - D.C ip iq * D.C iq iq * ci D.ν ^ 2 / 4 + D.Ap ip ip * D.Am ip iq *
        ci D.ν ^ 2 / 8 - D.Ap ip iq * D.Am ip ip * ci D.ν ^ 2 / 4 + D.Ap ip iq * D.Am iq iq *
        ci D.ν ^ 2 / 4 - D.Ap iq iq * D.Am ip iq * ci D.ν ^ 2 / 4,
        0] (D.res (-1) *ᵥ ((D.Ap iq iq * ci D.ν / 2) • (colS D.Am 1) + (-D.Am ip iq * ci D.ν / 4) •
        (colS D.Ap 0) + (-D.Am iq iq * ci D.ν / 2) • (colS D.Ap 1) + (-D.C ip iq * ci D.ν / 2) •
        (colS D.C 0) + (-D.Ap ip iq) • (D.res (-1) *ᵥ (colS D.Am 0)) + (-D.C iq iq) • (D.res (-1) *ᵥ
        (colS D.C 1)) + (D.Am.toBlocks₂₂ *ᵥ (D.res 1 *ᵥ (colS D.Ap 1))) + (D.Ap.toBlocks₂₂ *ᵥ
        (D.res (-3) *ᵥ (colS D.Am 1))) + (D.C.toBlocks₂₂ *ᵥ (D.res (-1) *ᵥ (colS D.C 1))))) := by
  rw [c2_p1 D hP]; exact cj_resC2p1 _ _ _ _ _ (res_map_star D) hC hP

omit [DecidableEq Y] in
/-- **The conjugate of `c₂(3)` in resolvent form, as a function of `(ν, R, C, P, M)`**: for
real data and any family of resolvents with `conj R(m) = R(−m)` (`res_map_star`). -/
@[tmio T, powerlib_foundation] theorem cj_resC2p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (hR : ∀ m, (R m).map star = R (-m))
    (hC : ∀ i j, star (C i j) = C (swapS i) (swapS j))
    (hP : ∀ i j, star (P i j) = M (swapS i) (swapS j)) :
    cj (resC2p3 ν R C P M) = Sum.elim ![-path1 R (-3) (rowS C 0) (colS M 1) * ci ν / 4 -
        path1 R (-1) (rowS M 0) (colS C 1) * ci ν / 4 + C ip ip * M ip iq *
        ci ν ^ 2 / 16 + C ip iq * M ip ip * ci ν ^ 2 / 8 + C ip iq * M iq iq *
        ci ν ^ 2 / 8 - C iq iq * M ip iq * ci ν ^ 2 / 16,
        -path1 R (-3) (rowS C 1) (colS M 1) * ci ν / 2 -
        path1 R (-1) (rowS M 1) (colS C 1) * ci ν / 2 + C ip iq * M iq ip *
        ci ν ^ 2 / 4 + C iq ip * M ip iq * ci ν ^ 2 / 8] (R (-3) *ᵥ ((-C ip iq *
        ci ν / 2) • (colS M 0) + (-M ip iq * ci ν / 4) • (colS C 0) + (-M iq iq *
        ci ν / 2) • (colS C 1) + (-C iq iq) • (R (-3) *ᵥ (colS M 1)) + (M.toBlocks₂₂
        *ᵥ (R (-1) *ᵥ (colS C 1))) + (C.toBlocks₂₂ *ᵥ (R (-3) *ᵥ (colS M 1))))) := by
  have hM := star_Am hP
  rw [resC2p3, cj_elim]
  refine elim_ext ?_ ?_ ?_
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · simp only [star_add, star_sub, star_neg, star_mul', star_div₀, star_ci, star_ofNat, star_pow,
      star_zero, hC, hP, hM, swap_ip, swap_iq, star_path1 hR hC hC, star_path1 hR hC hP,
      star_path1 hR hC hM,
      star_path1 hR hP hC, star_path1 hR hP hP, star_path1 hR hP hM, star_path1 hR hM hC,
      star_path1 hR hM hP, star_path1 hR hM hM, r0, r1, Int.reduceNeg, neg_neg] <;> qpoly_rfl
  · rw [star_mulVec_map, hR]
    congr 1
    simp only [star_add, star_sub, star_neg, star_smul, star_mulVec_map, hR,
      toBlocks₂₂_map_star hC, toBlocks₂₂_map_star hP, toBlocks₂₂_map_star hM, star_colS_eq hC,
      star_colS_eq hP, star_colS_eq hM, star_mul', star_div₀, star_ci, star_ofNat, star_pow, hC, hP,
      hM, swap_ip, swap_iq, r0, r1, Int.reduceNeg, neg_neg]
    module

/-- The conjugate of the second-order harmonic `c₂(3)` in resolvent form (real harmonic
data). -/
@[tmio T, powerlib_foundation] theorem cj_c2_p3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    cj (D.c2 3) = Sum.elim ![-path1 D.res (-3) (rowS D.C 0) (colS D.Am 1) * ci D.ν / 4 -
        path1 D.res (-1) (rowS D.Am 0) (colS D.C 1) * ci D.ν / 4 + D.C ip ip * D.Am ip iq *
        ci D.ν ^ 2 / 16 + D.C ip iq * D.Am ip ip * ci D.ν ^ 2 / 8 + D.C ip iq * D.Am iq iq *
        ci D.ν ^ 2 / 8 - D.C iq iq * D.Am ip iq * ci D.ν ^ 2 / 16,
        -path1 D.res (-3) (rowS D.C 1) (colS D.Am 1) * ci D.ν / 2 -
        path1 D.res (-1) (rowS D.Am 1) (colS D.C 1) * ci D.ν / 2 + D.C ip iq * D.Am iq ip *
        ci D.ν ^ 2 / 4 + D.C iq ip * D.Am ip iq * ci D.ν ^ 2 / 8] (D.res (-3) *ᵥ ((-D.C ip iq *
        ci D.ν / 2) • (colS D.Am 0) + (-D.Am ip iq * ci D.ν / 4) • (colS D.C 0) + (-D.Am iq iq *
        ci D.ν / 2) • (colS D.C 1) + (-D.C iq iq) • (D.res (-3) *ᵥ (colS D.Am 1)) + (D.Am.toBlocks₂₂
        *ᵥ (D.res (-1) *ᵥ (colS D.C 1))) + (D.C.toBlocks₂₂ *ᵥ (D.res (-3) *ᵥ (colS D.Am 1))))) := by
  rw [c2_p3 D]; exact cj_resC2p3 _ _ _ _ _ (res_map_star D) hC hP

set_option maxHeartbeats 4000000 in
/-- **The third-order harmonic `c₃(-3)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_m3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 (-3) = resC3m3 D.ν D.res D.C D.Ap D.Am := by
  rw [resC3m3]
  have z2m5 : D.c2 (-5) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]
    exact HData.c2_eq_zero _ ⟨by decide, by decide, by decide, by decide, by decide⟩
  have z1m3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0m3 : (c0 (-3) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0p3 : (c0 3 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c2_p3 D hC hP, cj_c1_p3 D hP, z2m5, z1m3, z0m3, z0p3]
  simp only [c2_m1 D hC, resC2m1, c2_m3 D hP, resC2m3, z2m5, z1m3, z0m3, z0p3, c0_one, mulVec_elim,
    elim_add,
    elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci]
    module

set_option maxHeartbeats 4000000 in
/-- **The third-order harmonic `c₃(-1)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_m1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 (-1) = resC3m1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC3m1]
  have z0m1 : (c0 (-1) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c2_p1 D hC hP, cj_c1_p1 D hC, z0m1]
  simp only [c2_m1 D hC, resC2m1, c2_m3 D hP, resC2m3, c2_p1 D hP, resC2p1, c1_m1, resC1m1, z0m1,
    c0_one, mulVec_elim, elim_add,
    elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci]
    module

set_option maxHeartbeats 4000000 in
/-- **The third-order harmonic `c₃(1)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_p1
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 1 = resC3p1 D.ν D.res D.C D.Ap D.Am := by
  rw [resC3p1]
  have z0m1 : (c0 (-1) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c2_m1 D hC hP, cj_c1_m1 D hP, z0m1]
  simp only [c2_m1 D hC, resC2m1, c2_p1 D hP, resC2p1, c2_p3 D, resC2p3, c1_p1, resC1p1, z0m1,
    c0_one, mulVec_elim, elim_add,
    elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub]
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci]
    module

set_option maxHeartbeats 4000000 in
/-- **The third-order harmonic `c₃(3)` in resolvent form** (real harmonic data). -/
@[tmio T, powerlib_foundation] theorem c3_p3
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.c3 3 = resC3p3 D.ν D.res D.C D.Ap D.Am := by
  rw [resC3p3]
  have z1m3 : D.c1 (-3) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact HData.c1_eq_zero _ ⟨by decide, by decide, by decide⟩
  have z0p3 : (c0 3 : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  have z0m3 : (c0 (-3) : Fin 2 ⊕ Y → ℂ) = Sum.elim ![0, 0] 0 := by
    rw [← zero_elim]; exact c0_ne (by decide)
  obtain ⟨h1, h1', h2, h2', -, -⟩ := coeffs_resolvent_form D hC hP
  rw [HData.c3, HData.rhs3, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub, neg_neg]
  simp only [cj_c2_m3 D hP, z1m3, z0p3, z0m3]
  simp only [c2_p1 D hP, resC2p1, c2_p3 D, resC2p3, c2_p5 D, c1_p3, resC1p3, z1m3, z0p3, z0m3,
    c0_one, mulVec_elim,
    elim_add, elim_sub, elim_smul, cj_elim, solve_elim, h1, h1', h2, h2', star_zero, star_one]
  refine elim_ext ?_ ?_ ?_
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · simp only [Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_add,
      dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, sub_self, neg_add_cancel, mul_zero, zero_mul, div_zero, dotProduct_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  · congr 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
      Matrix.mulVec_zero, smul_add, smul_sub, smul_neg, smul_zero, add_zero, zero_add, sub_zero,
      zero_sub, resA2, resB2, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, ci]
    module

set_option maxHeartbeats 8000000 in
@[tmio T, powerlib_foundation] private theorem a4_eq
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    a4 D = resA4 D.ν D.res D.C D.Ap D.Am := by
  rw [a4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  rw [c3_p1 D hC hP, resC3p1, c3_m1 D hC hP, resC3m1, c3_p3 D hC hP, resC3p3]
  simp only [mulVec_elim, elim_add, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_neg, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg,
    smul_eq_mul, resA4, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil]
  qpoly_rfl

set_option maxHeartbeats 8000000 in
@[tmio T, powerlib_foundation] private theorem b4_eq
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    b4 D = resB4 D.ν D.res D.C D.Ap D.Am := by
  rw [b4, HData.lin]
  simp only [Int.reduceNeg, Int.reduceAdd, Int.reduceSub]
  rw [c3_m1 D hC hP, resC3m1, c3_m3 D hC hP, resC3m3, c3_p1 D hC hP, resC3p1]
  simp only [mulVec_elim, elim_add, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_neg, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_neg,
    smul_eq_mul, resB4, path1, pathSq, path2, pathW, List.foldr_cons, List.foldr_nil]
  qpoly_rfl

end Recursion

/-! ## The coefficients and the verdict -/

section ResolventTheorems

/-- **The fourth-order harmonic coefficients in resolvent form, for every stable block.** For
harmonic data `D` on `Fin 2 ⊕ Y` (any finite `Y`, any real `A_s`) whose modal matrices come from
a real system (`conj C_ij = C_{σi σj}`, `conj (A₊)_ij = (A₋)_{σi σj}`, `σ = swapS`): `a₄` and
`b₄` are `resA4`, `resB4` of `(ν, R, C, P, M) = (D.ν, D.res, D.C, D.Ap, D.Am)`, with the matrix
resolvents `R(m) = (jmν − A_s)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem coeffs4_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    a4 D = resA4 D.ν D.res D.C D.Ap D.Am ∧ b4 D = resB4 D.ν D.res D.C D.Ap D.Am :=
  ⟨a4_eq D hC hP, b4_eq D hC hP⟩

/-- **The fourth-order quantity in resolvent form**:
`2 Re(ā₂a₃ − b̄₂b₃) + 2 Re(ā₁a₄ − b̄₁b₄)` with `a₁ = C_pp`, `b₁ = M_qp`, `a₂ … b₃` of
`ModalThirdOrder` and `a₄`, `b₄` of `resA4`, `resB4`. -/
def resFourthK (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : ℝ :=
  2 * ((resA2 ν R C P M).re * (resA3 ν R C P M).re +
      (resA2 ν R C P M).im * (resA3 ν R C P M).im) -
    2 * ((resB2 ν R C P M).re * (resB3 ν R C P M).re +
      (resB2 ν R C P M).im * (resB3 ν R C P M).im) +
    2 * ((C ip ip).re * (resA4 ν R C P M).re + (C ip ip).im * (resA4 ν R C P M).im) -
    2 * ((M iq ip).re * (resB4 ν R C P M).re + (M iq ip).im * (resB4 ν R C P M).im)

/-- **The fourth-order quantity of the harmonic recursion in resolvent form**:
`fourthK D = resFourthK D.ν D.res D.C D.Ap D.Am` (hypotheses of `coeffs4_resolvent_form`). -/
@[tmio T, powerlib_foundation] theorem fourthK_resolvent_form (D : HData Y)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    fourthK D = resFourthK D.ν D.res D.C D.Ap D.Am := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨h7, h8⟩ := coeffs4_resolvent_form D hC hP
  rw [fourthK, resFourthK, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **The fourth-order quantity of a block core in resolvent form, for every stable block.** For
`BlockAveraging.fullN s d ω A_s A B 0 ε` (any real `A_s`, any complex `A`, any real `B`) the
quantity `fourthK` (`AllOrdersIdentification.harmK_low`: `harmK D 3 = fourthK D`) is
`resFourthK` of the resolvents of `A_s` and the modal matrices `ModalThirdOrder.coreC s d B`,
`coreP A`, `coreP Ā`. -/
@[tmio T, powerlib_foundation] theorem core_fourth_resolvent_form (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A) (coreP (A.map star)) := by
  rw [coreData_eq]
  exact fourthK_resolvent_form _ (coreC_star s d B) (coreP_star A)

/-- **The third-order boundary of a block core in harmonic form, from its resolvent form**: on the
first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and `ModalThirdOrder.resThirdK = 0` (resolvents
of `A_s`, `ρ(e^{TA_s}) < 1`), `Re a₁ < 0` and `harmK D i = 0` for `i < 3`. -/
@[tmio T, powerlib_foundation] theorem third_boundary {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0 ∧
      ∀ i < 3, AllOrdersIdentification.harmK
        (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) i = 0 := by
  obtain ⟨ha, hb'⟩ := first_order_hyps hω As A B hρ hs hb
  obtain ⟨h0, h1, h2, -⟩ := AllOrdersIdentification.harmK_low
    (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0))
  refine ⟨ha, fun i hi => ?_⟩
  interval_cases i
  · rw [h0, hb', sub_self]
  · rw [h1]
    have := ThirdOrderIdentification.blockMixed_eq_secondM (s := s) (d := d) hω As A B hρ
    linarith
  · rw [h2, (core_resolvent_form s d ω As A B).2]; exact hk

/-- **A block core on its fourth-order boundary, decided in resolvent form for every stable
block.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), an
arbitrary complex modulation `ε Re{A e^{jωt}}` and real constant part `εB`, on the first-order
boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and
`ModalThirdOrder.resThirdK (ω/2) R (coreC s d B) (coreP A) (coreP Ā) = 0` (`R` the resolvents of
`A_s`): the sign of `resFourthK (ω/2) R (coreC s d B) (coreP A) (coreP Ā)` decides — positive puts
every Floquet multiplier inside the unit circle, negative gives Floquet instability, for all small
`ε > 0`. -/
@[tmio T, powerlib_foundation] theorem resolvent_fourth_order {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0) :
    (0 < resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
          (coreP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  obtain ⟨ha, hK⟩ := third_boundary hω As A B hρ hs hb hm hk
  have h := AllOrdersIdentification.core_all_orders_harmonic hω As A B hρ ha (k := 3)
    (by norm_num) hK
  rw [(AllOrdersIdentification.harmK_low _).2.2.2] at h
  rwa [core_fourth_resolvent_form s d ω As A B] at h

end ResolventTheorems

/-! ## Jordan and diagonalizable stable blocks -/

section Modal

set_option maxHeartbeats 4000000 in
/-- **The fourth-order coefficients are invariant under a change of stable coordinates**: for
`V W = 1`, `resA4`, `resB4` of `(R, C, P, M)` and of `(W R V, stab W V C, stab W V P,
stab W V M)` agree. -/
@[tmio T, powerlib_foundation] theorem res_stab4 {V W : Matrix Y Y ℂ} (hVW : V * W = 1) (ν : ℝ)
    (R : ℤ → Matrix Y Y ℂ) (C P M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) :
    resA4 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resA4 ν R C P M ∧
      resB4 ν (fun m => W * R m * V) (stab W V C) (stab W V P) (stab W V M) = resB4 ν R C P M := by
  refine ⟨?_, ?_⟩ <;>
    simp only [resA4, resB4, stab_crit, rowS_stab, colS_stab, toBlocks₂₂_stab, path1, pathSq,
      path2, pathW, List.foldr_cons, List.foldr_nil, mulVec_stab hVW, dot_stab hVW]

/-- **The fourth-order coefficients for a stable block in Jordan form** (hypotheses of
`ModalThirdOrder.coeffs_jordan`): `a₄`, `b₄` are `resA4`, `resB4` with the Jordan resolvents
`jordanRes ν λ N q` and the modal matrices `stab W V C`, …; every path word is then a finite
sum over the modes with poles of order up to the chain lengths
(`ModalThirdOrder.path1_jordanRes`, `pathW_jordanRes_runWord`, and with `N` commuting with
`diag(λ)` the combined powers of `JordanStableBlock.pathSq_jordanRes`,
`JordanStableBlock.pathW_jordanRes_RRKR`, …). -/
@[tmio T, powerlib_foundation] theorem coeffs4_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    a4 D = resA4 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      b4 D = resB4 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨h1, h2⟩ := coeffs4_resolvent_form D hC hP
  obtain ⟨e1, e2⟩ := res_stab4 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e1 e2
  exact ⟨h1.trans e1.symm, h2.trans e2.symm⟩

/-- **The fourth-order quantity for a stable block in Jordan form** (hypotheses of
`coeffs_jordan`): `fourthK D` is `resFourthK` of the Jordan resolvents and the modal matrices in
the Jordan basis. -/
@[tmio T, powerlib_foundation] theorem fourthK_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    fourthK D = resFourthK D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
      (stab W V D.Am) := by
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  obtain ⟨e6, e7⟩ := res_stab4 (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5 e6 e7
  rw [fourthK_resolvent_form D hC hP, resFourthK, resFourthK, e2, e3, e4, e5, e6, e7, stab_crit,
    stab_crit]

/-- **The fourth-order coefficients for a diagonalizable stable block, as sums over its
modes.** For real harmonic data `D` with `A_s = V diag(λ) W` (`W V = 1`, complex `λᵢ`,
`Re λᵢ ≠ 0`): `a₄`, `b₄` are `resA4`, `resB4` with the diagonal resolvents `modalRes ν λ` and
the modal matrices in the eigenbasis `stab W V C`, … (every path word is then a finite sum over
the modes: `pathW_modalRes_runWord`, `ModalThirdOrder.path1_modalRes`,
`ModalThirdOrder.pathSq_modalRes`, `ModalThirdOrder.path2_modalRes`); `coeffs4_jordan` with
`N = 0`, `q = 1`. -/
@[tmio T, powerlib_foundation] theorem coeffs4_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    a4 D = resA4 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      b4 D = resB4 D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact coeffs4_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP

/-- **The fourth-order quantity for a diagonalizable stable block** (hypotheses of
`coeffs4_modal`): `fourthK D` is `resFourthK` of the diagonal resolvents and the modal matrices in
the eigenbasis. -/
@[tmio T, powerlib_foundation] theorem fourthK_modal (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} (hWV : W * V = 1) (hAs : D.As.map (algebraMap ℝ ℂ) = V * diagonal lam * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    fourthK D = resFourthK D.ν (modalRes D.ν lam) (stab W V D.C) (stab W V D.Ap)
      (stab W V D.Am) := by
  rw [← jordanRes_zero_one]
  exact fourthK_jordan D hWV (by rw [add_zero]; exact hAs) hlam (by simp) (pow_one 0) hC hP

/-- **The fourth-order quantity of a block core with a diagonalizable stable block, as a sum over
its modes.** With `A_s = V diag(λ) W` (`W V = 1`, `Re λᵢ ≠ 0`): `fourthK` of the core is
`resFourthK` of `modalRes (ω/2) λ` and `stab W V (coreC s d B)`, `stab W V (coreP A)`,
`stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_fourth_modal (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
      resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
        (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  exact fourthK_modal _ hWV hAs hlam (coreC_star s d B) (coreP_star A)

/-- **A block core with a diagonalizable stable block on its fourth-order boundary, decided by
sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V diag(λ) W`
(`W V = 1`, `Re λᵢ < 0`), on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² =
|g/2|²`, `s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the modal
`ModalThirdOrder.resThirdK = 0`: the sign of the modal sum
`resFourthK (ω/2) (modalRes (ω/2) λ) (stab W V (coreC s d B)) (stab W V (coreP A))
(stab W V (coreP Ā))` decides — positive puts every Floquet multiplier inside the unit circle,
negative gives Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem modal_fourth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * diagonal lam * W) (hlam : ∀ i, (lam i).re < 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B)) (stab W V (coreP A))
      (stab W V (coreP (A.map star))) = 0) :
    (0 < resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2,
      (core_modal s d ω hWV hAs (fun i => (hlam i).ne) A B).2]
    exact hk
  have h := resolvent_fourth_order hω As A B hρ hs hb hm hk'
  rwa [← core_fourth_resolvent_form s d ω As A B,
    core_fourth_modal s d ω hWV hAs (fun i => (hlam i).ne) A B] at h

end Modal

/-! ## Physical coordinates -/

section Physical

open Transform (complexSymm)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The fourth-order verdict in physical coordinates, in resolvent form for every stable
block.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`, `ρ(e^{TA_s}) < 1`,
`T = 2π/ω`), `A = Q A₁ P`, `B = Q A₀' P` (the modal modulation and constant part), on the
first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0` (`g = u A₁₁ r̄`), with
`BlockCoreClosedForm.blockMixed 0 0 ω A_s A B = 0` and
`ModalThirdOrder.resThirdK (ω/2) R (coreC 0 0 B) (coreP A) (coreP Ā) = 0` (`R` the resolvents
of `A_s`). Then `resFourthK (ω/2) R (coreC 0 0 B) (coreP A) (coreP Ā) > 0` puts every Floquet
multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `< 0` gives Floquet
instability, for all small `ε > 0` (`resolvent_fourth_order`,
`BlockThirdOrderClosedForm.physical_transfer`). -/
@[tmio T, powerlib_foundation] theorem physical_resolvent_fourth_order {ω : ℝ} (hω : 0 < ω)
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
      (coreP (A.map star)) = 0) :
    (0 < resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
        (coreP (A.map star)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
          (coreP (A.map star)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  have h := resolvent_fourth_order (s := 0) (d := 0) hω As A B hρ (by linarith)
    (by rw [zero_sub, zero_sub, neg_sq, neg_sq]; exact hb) hm hk
  subst hA hB
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun hp => t1 (h.1 hp), fun hn => t2 (h.2 hn)⟩

/-- **The fourth-order verdict in physical coordinates for a diagonalizable stable block**, the
fourth-order analogue of `ModalThirdOrder.physical_modal_third_order`. Let
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`), `A_s = V diag(λ) W` (`W V = 1`,
`Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P`, on the first-order boundary
`shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`, with `blockMixed 0 0 ω A_s A B = 0` and the
modal `resThirdK (ω/2) (modalRes (ω/2) λ) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
(stab W V (coreP Ā)) = 0`. Then the modal sum
`resFourthK (ω/2) (modalRes (ω/2) λ) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
(stab W V (coreP Ā)) > 0` puts every Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
inside the unit circle and `< 0` gives Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_modal_fourth_order {ω : ℝ} (hω : 0 < ω)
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
      (stab W V (coreP (A.map star))) = 0) :
    (0 < resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (modalRes (ω / 2) lam) (stab W V (coreC 0 0 B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_modal hWV hAs hlam (T := 2 * Real.pi / ω) (by positivity)
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2,
      (core_modal 0 0 ω hWV hAs (fun i => (hlam i).ne) A B).2]
    exact hk
  have h := physical_resolvent_fourth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk'
  rwa [← core_fourth_resolvent_form 0 0 ω As A B,
    core_fourth_modal 0 0 ω hWV hAs (fun i => (hlam i).ne) A B] at h

end Physical

end powerlib.ParametricResonance.ModalFourthOrder
