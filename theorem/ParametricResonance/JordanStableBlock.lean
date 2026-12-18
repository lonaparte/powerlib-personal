import theorem.ParametricResonance.ModalFourthOrder
import theorem.ParametricResonance.StableHurwitz

/-! # Defective stable blocks: the harmonic coefficients as modal sums with higher-order poles

`theorem/ParametricResonance/ModalThirdOrder.lean` and `ModalFourthOrder.lean` write the harmonic
coefficients `a₂ … b₄` of a block core through the resolvents `(jmν − A_s)⁻¹` of its stable
block, and as sums over the modes for a diagonalizable `A_s`, leaving defective stable blocks to
the resolvent form. This file gives the modal form, and the verdicts at third and fourth order,
for every stable block in Jordan form.

* Jordan resolvents (`jordanRes`, `inv_jordan`, `res_jordan`): if `A_s = V (diag(λ) + N) W`
  (`W V = 1`) with `N` nilpotent (`N^q = 0`) and commuting with `diag(λ)` (`Nᵢⱼ ≠ 0` only for
  `λᵢ = λⱼ`, e.g. the Jordan form) and no `λᵢ` purely imaginary, then
  `(jmν − A_s)⁻¹ = V (∑_{k<q} N^k diag((jmν − λᵢ)^{−(k+1)})) W`: the Neumann series of
  `(D − N)⁻¹ = D⁻¹(1 − N D⁻¹)⁻¹` terminates.
* The coefficients (`coeffs_jordan`): `a₂, b₂, a₃, b₃` are the resolvent forms `resA2 … resB3` of
  `ModalThirdOrder` with the Jordan resolvents and the modal matrices `stab W V C`, …
* One resolvent (`path1_jordanRes`): `u R(m) w = ∑_{k<q} ∑ᵢⱼ uᵢ (N^k)ᵢⱼ wⱼ/(jmν − λⱼ)^{k+1}`:
  each Jordan chain adds poles of order up to its length; for `N = 0` (`q = 1`) the diagonal
  sums of `ModalThirdOrder.path1_modalRes`.
* The square of one resolvent (`jordanRes_sq`, `pathSq_jordanRes`):
  `u R(m)² w = ∑_{k,l<q} ∑ᵢⱼ uᵢ (N^{k+l})ᵢⱼ wⱼ/(jmν − λⱼ)^{k+l+2}` (`N` commutes with the
  diagonal resolvent); two resolvents through a stable–stable block (`jordanRes_apply`,
  `path2_jordanRes`): `u R(m) K R(n) w = ∑ᵢⱼₐᵦ ∑_{k,l<q} uᵢ (N^k)ᵢⱼ Kⱼₐ (N^l)ₐᵦ wᵦ /
  ((jmν − λⱼ)^{k+1}(jnν − λᵦ)^{l+1})`. With `path1_jordanRes` every term of `resA2 … resB3`
  is an explicit sum over the modes.
* Three resolvents, the words of `ModalFourthOrder.resA4`, `resB4` (`jordanRes_cube`,
  `pathW_jordanRes`, `pathW_jordanRes_RRKR`, `pathW_jordanRes_RKRR`, `pathW_jordanRes_RRR`):
  `u R(m) K R(n) K' R(k) w = ∑_{a,b,c<q} ∑ uᵢ (N^a)ᵢⱼ Kⱼₓ (N^b)ₓᵧ K'ᵧ₂ (N^c)₂ₜ wₜ /
  ((jmν − λⱼ)^{a+1}(jnν − λᵧ)^{b+1}(jkν − λₜ)^{c+1})`, and for the repeated resolvents
  `R(m)² ↦ ∑_{a,b} N^{a+b}/(jmν − λ)^{a+b+2}`, `R(m)³ ↦ ∑_{a,b,c} N^{a+b+c}/(jmν − λ)^{a+b+c+3}`.
* The coefficients at fourth order (`coeffs4_jordan`, `fourthK_jordan`, `secondM_thirdK_jordan`,
  `core_jordan`): `a₄`, `b₄`, `secondM`, `thirdK`, `fourthK` with the Jordan resolvents and the
  modal matrices in the Jordan basis.
* Contraction (`eig_jordan`, `spectralRadius_expS_jordan`): every eigenvalue of
  `V (diag(λ) + N) W` is some `λᵢ`, so `Re λᵢ < 0` gives `ρ(e^{TA_s}) < 1` for `T > 0`.
* Verdicts (`jordan_third_order`, `jordan_fourth_order`, in physical coordinates
  `physical_jordan_fourth_order`): on the first-order boundary with
  `blockMixed = 0`, the sign of the Jordan-form `resThirdK` decides; if it vanishes, the sign of
  the Jordan-form `resFourthK` decides (inside the unit circle / Floquet unstable, small `ε > 0`).

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with a stable block in complex
  Jordan form `V (diag(λ) + N) W`, `W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
  `Re λᵢ ≠ 0`; every `m`. The verdicts (`Re λᵢ < 0`, `ω > 0`, all small `ε > 0`) are those of
  `ModalThirdOrder.resolvent_third_order` and `ModalFourthOrder.resolvent_fourth_order`.
* Fifth order in Jordan form: `JordanFifthOrder` (`JordanFifthOrder.jordan_fifth_order`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ModalThirdOrder.lean` (Scope: "Not covered:
a modal form for defective stable blocks (their resolvents have higher-order poles …)"); the
resolvent of a Jordan block (Kato, *Perturbation Theory for Linear Operators*, Ch. I §5.3, the
Laurent expansion at an eigenvalue); `ModalThirdOrder.coeffs_resolvent_form`,
`ModalThirdOrder.res_stab`, `ModalThirdOrder.res_modal`, `ModalThirdOrder.path1_modalRes`;
`ModalFourthOrder.coeffs4_resolvent_form`, `ModalFourthOrder.res_stab4`,
`ModalFourthOrder.resolvent_fourth_order` (the wave-14 open item of `ModalFourthOrder`: the
three-resolvent words of a Jordan block); `ForcedOrbit.spectralRadius_expS_of_hurwitz`.

Results.
* `jordanRes` — the Jordan resolvents `∑_{k<q} N^k diag((jmν − λ)^{−(k+1)})`.
* `inv_jordan`, `res_jordan` — the resolvent of a stable block in Jordan form.
* `coeffs_jordan` — `a₂, b₂, a₃, b₃` with the Jordan resolvents.
* `path1_jordanRes` — the path through one resolvent as a modal sum with higher-order poles.
* `jordanRes_apply`, `jordanRes_sq`, `pathSq_jordanRes`, `path2_jordanRes` — the paths through
  the square of one resolvent and through two resolvents as modal sums.
* `res_conj_jordan` — the Jordan resolvents in the Jordan basis.
* `pow_mul_pow` — products of powers of `N` and of the diagonal resolvent combine.
* `jordanRes_cube`, `pathW_jordanRes`, `pathW_jordanRes_RRKR`, `pathW_jordanRes_RKRR`,
  `pathW_jordanRes_RRR` — the three-resolvent words as modal sums.
* `secondM_thirdK_jordan`, `coeffs4_jordan`, `fourthK_jordan`, `core_jordan` — the second-,
  third- and fourth-order quantities with the Jordan resolvents.
* `eig_jordan`, `spectralRadius_expS_jordan` — contraction of a Jordan block with `Re λᵢ < 0`.
* `jordan_third_order`, `jordan_fourth_order`, `physical_jordan_fourth_order` — the verdicts.

Corrections.
None: an extension (defective stable blocks in modal form).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.JordanStableBlock

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm ModalThirdOrder ModalFourthOrder
open BlockFourthOrderClosedForm (a4 b4 fourthK)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The Jordan resolvents `∑_{k<q} N^k diag((jmν − λᵢ)⁻¹)^{k+1}`. -/
def jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ) (q : ℕ) (m : ℤ) : Matrix Y Y ℂ :=
  ∑ k ∈ Finset.range q, N ^ k * modalRes ν lam m ^ (k + 1)

/-- A matrix commuting with `diag(λ)` commutes with `diag(f ∘ λ)` for every `f`. -/
@[tmio T, powerlib_foundation] private theorem commute_diagonal_comp {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (f : ℂ → ℂ) :
    N * diagonal (fun i => f (lam i)) = diagonal (fun i => f (lam i)) * N := by
  ext i j
  have h := congrFun (congrFun hc i) j
  simp only [diagonal_mul, mul_diagonal] at h ⊢
  by_cases hN : N i j = 0
  · simp [hN]
  · have : lam i = lam j := by
      have h' : N i j * (lam i - lam j) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hN)
    rw [this, mul_comm]

/-- **The inverse of `D − N`.** If `Dinv D = 1`, `N^q = 0` and `N` commutes with `Dinv`, then
`(∑_{k<q} N^k Dinv^{k+1}) (D − N) = 1`. -/
@[tmio T, powerlib_foundation] theorem inv_jordan {D Dinv N : Matrix Y Y ℂ} (hD : Dinv * D = 1)
    (hc : N * Dinv = Dinv * N) {q : ℕ} (hN : N ^ q = 0) :
    (∑ k ∈ Finset.range q, N ^ k * Dinv ^ (k + 1)) * (D - N) = 1 := by
  have hcp : ∀ k, Dinv ^ k * N = N * Dinv ^ k := fun k => ((Commute.pow_left hc.symm k)).eq
  have hterm : ∀ k, N ^ k * Dinv ^ (k + 1) * (D - N) =
      N ^ k * Dinv ^ k - N ^ (k + 1) * Dinv ^ (k + 1) := by
    intro k
    have h1 : N ^ k * Dinv ^ (k + 1) * D = N ^ k * Dinv ^ k := by
      rw [pow_succ, Matrix.mul_assoc (N ^ k), Matrix.mul_assoc (Dinv ^ k), hD, Matrix.mul_one]
    have h2 : N ^ k * Dinv ^ (k + 1) * N = N ^ (k + 1) * Dinv ^ (k + 1) := by
      rw [Matrix.mul_assoc, hcp (k + 1), ← Matrix.mul_assoc, ← pow_succ]
    rw [Matrix.mul_sub, h1, h2]
  rw [Finset.sum_mul]
  simp only [hterm]
  rw [Finset.sum_range_sub' (fun k => N ^ k * Dinv ^ k) q]
  simp [hN]

/-- **The resolvent of a stable block in Jordan form.** If `A_s = V (diag(λ) + N) W` (`W V = 1`),
`N^q = 0`, `diag(λ) N = N diag(λ)` and no `λᵢ` is purely imaginary, then
`(jmν − A_s)⁻¹ = V jordanRes W` for every `m`. -/
@[tmio T, powerlib_foundation] theorem res_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (m : ℤ) : D.res m = V * jordanRes D.ν lam N q m * W := by
  have hVW : V * W = 1 := mul_eq_one_comm.mp hWV
  set z : ℂ := I * (m : ℂ) * (D.ν : ℂ) with hz
  have hne : ∀ i, z - lam i ≠ 0 := by
    intro i h
    have := congrArg Complex.re h
    simp [hz] at this
    exact hlam i (by linarith)
  set Dz : Matrix Y Y ℂ := diagonal fun i => z - lam i with hDz
  have hS : z • (1 : Matrix Y Y ℂ) - D.As.map (algebraMap ℝ ℂ) = V * (Dz - N) * W := by
    rw [hAs, show Dz - N = z • (1 : Matrix Y Y ℂ) - (diagonal lam + N) by
      rw [hDz]
      ext i j; by_cases h : i = j
      · subst h; simp; ring
      · simp [h]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVW]
  have hmod : modalRes D.ν lam m = diagonal fun i => (fun x => (z - x)⁻¹) (lam i) := rfl
  have hinv : modalRes D.ν lam m * Dz = 1 := by
    rw [modalRes, hDz, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hne i)
  have hcomm : N * modalRes D.ν lam m = modalRes D.ν lam m * N := by
    rw [hmod]; exact commute_diagonal_comp hc (fun x => (z - x)⁻¹)
  have hJ := inv_jordan hinv hcomm hN
  rw [HData.res, hS]
  refine Matrix.inv_eq_left_inv ?_
  calc V * jordanRes D.ν lam N q m * W * (V * (Dz - N) * W)
      = V * (jordanRes D.ν lam N q m * (W * V) * (Dz - N)) * W := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hWV, Matrix.mul_one, jordanRes, hJ, Matrix.mul_one, hVW]

/-- **The Jordan resolvents in the Jordan basis**: under the hypotheses of `res_jordan`,
`W (jmν − A_s)⁻¹ V = jordanRes ν λ N q m` for every `m`. -/
@[tmio T, powerlib_foundation] theorem res_conj_jordan (D : HData Y)
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0) :
    (fun m => W * D.res m * V) = jordanRes D.ν lam N q := by
  funext m
  rw [res_jordan D hWV hAs hlam hc hN m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWV,
    Matrix.one_mul, Matrix.mul_assoc, hWV, Matrix.mul_one]

/-- **The harmonic coefficients for a stable block in Jordan form.** For real harmonic data `D`
(hypotheses of `ModalThirdOrder.coeffs_resolvent_form`) with `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ ≠ 0`): `a₂, b₂, a₃, b₃` are
`resA2 … resB3` with the Jordan resolvents `jordanRes ν λ N q` and the modal matrices
`stab W V C`, … (sums over the modes with poles of order up to the chain lengths,
`path1_jordanRes`). -/
@[tmio T, powerlib_foundation] theorem coeffs_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    D.a2 = resA2 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b2 = resB2 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.a3 = resA3 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap) (stab W V D.Am) ∧
      D.b3 = resB3 D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨-, -, h2, h3, h4, h5⟩ := coeffs_resolvent_form D hC hP
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5
  exact ⟨h2.trans e2.symm, h3.trans e3.symm, h4.trans e4.symm, h5.trans e5.symm⟩

/-- **One resolvent of a Jordan block as a modal sum**:
`u R(m) w = ∑_{k<q} ∑ᵢ ∑ⱼ uᵢ (N^k)ᵢⱼ wⱼ/(jmν − λⱼ)^{k+1}`. -/
@[tmio T, powerlib_foundation] theorem path1_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m : ℤ) (u w : Y → ℂ) :
    path1 (jordanRes ν lam N q) m u w = ∑ k ∈ Finset.range q, ∑ i, ∑ j,
      u i * (N ^ k) i j * w j / (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (k + 1) := by
  simp only [path1, jordanRes, modalRes, diagonal_pow, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv]
  ring

/-- **The square of a Jordan resolvent**: if `N` commutes with `diag(λ)`,
`(∑_{k<q} N^k D^{k+1})² = ∑_{k,l<q} N^{k+l} D^{k+l+2}` with `D = diag((jmν − λᵢ)⁻¹)`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_sq (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ) :
    jordanRes ν lam N q m * jordanRes ν lam N q m = ∑ k ∈ Finset.range q,
      ∑ l ∈ Finset.range q, N ^ (k + l) * modalRes ν lam m ^ (k + l + 2) := by
  have hD : N * modalRes ν lam m = modalRes ν lam m * N :=
    commute_diagonal_comp hc (fun x => (I * (m : ℂ) * (ν : ℂ) - x)⁻¹)
  have hp : ∀ a b : ℕ, modalRes ν lam m ^ a * N ^ b = N ^ b * modalRes ν lam m ^ a :=
    fun a b => ((Commute.pow_pow hD.symm a b)).eq
  rw [jordanRes, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc N ^ k * modalRes ν lam m ^ (k + 1) * (N ^ l * modalRes ν lam m ^ (l + 1))
      = N ^ k * (modalRes ν lam m ^ (k + 1) * N ^ l) * modalRes ν lam m ^ (l + 1) := by
        simp only [Matrix.mul_assoc]
    _ = N ^ (k + l) * modalRes ν lam m ^ (k + l + 2) := by
        rw [hp, ← Matrix.mul_assoc, ← pow_add, Matrix.mul_assoc, ← pow_add]
        congr 2; omega

/-- **The square of one resolvent of a Jordan block as a modal sum**:
`u R(m)² w = ∑_{k,l<q} ∑ᵢ ∑ⱼ uᵢ (N^{k+l})ᵢⱼ wⱼ/(jmν − λⱼ)^{k+l+2}` (`N` commuting with
`diag(λ)`; for `N = 0`, `q = 1`, the sums of `ModalThirdOrder.pathSq_modalRes`). -/
@[tmio T, powerlib_foundation] theorem pathSq_jordanRes (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ) (u w : Y → ℂ) :
    pathSq (jordanRes ν lam N q) m u w = ∑ k ∈ Finset.range q, ∑ l ∈ Finset.range q, ∑ i, ∑ j,
      u i * (N ^ (k + l)) i j * w j / (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (k + l + 2) := by
  rw [pathSq, Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [modalRes, diagonal_pow, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv]
  ring

/-- The entries of a Jordan resolvent: `∑_{k<q} (N^k)ᵢⱼ/(jmν − λⱼ)^{k+1}`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_apply (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m : ℤ) (i j : Y) :
    jordanRes ν lam N q m i j =
      ∑ k ∈ Finset.range q, (N ^ k) i j / (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (k + 1) := by
  simp only [jordanRes, modalRes, diagonal_pow, Matrix.sum_apply, Matrix.mul_diagonal,
    Pi.pow_apply, inv_pow, div_eq_mul_inv]

/-- **Two resolvents of a Jordan block through a stable–stable block as a modal sum**:
`u R(m) K R(n) w = ∑ᵢ ∑ⱼ ∑ₐ ∑ᵦ ∑_{k,l<q} uᵢ (N^k)ᵢⱼ Kⱼₐ (N^l)ₐᵦ wᵦ/
((jmν − λⱼ)^{k+1}(jnν − λᵦ)^{l+1})`
(for `N = 0`, `q = 1`, the sums of `ModalThirdOrder.path2_modalRes`). -/
@[tmio T, powerlib_foundation] theorem path2_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    path2 (jordanRes ν lam N q) m n u K w = ∑ i, ∑ j, ∑ a, ∑ b, ∑ k ∈ Finset.range q,
      ∑ l ∈ Finset.range q, u i * (N ^ k) i j * K j a * (N ^ l) a b * w b /
        ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (k + 1) *
          (I * (n : ℂ) * (ν : ℂ) - lam b) ^ (l + 1)) := by
  simp only [path2, dotProduct, Matrix.mulVec, jordanRes_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-! ## Three resolvents: the words of the fourth order -/

/-- Products of the powers of `N` and of the diagonal resolvent combine:
`N^a D^b N^c D^d = N^{a+c} D^{b+d}` when `N` commutes with `diag(λ)`. -/
@[tmio T, powerlib_foundation] theorem pow_mul_pow (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (m : ℤ) (a b c d : ℕ) :
    N ^ a * modalRes ν lam m ^ b * (N ^ c * modalRes ν lam m ^ d) =
      N ^ (a + c) * modalRes ν lam m ^ (b + d) := by
  have hD : N * modalRes ν lam m = modalRes ν lam m * N :=
    commute_diagonal_comp hc (fun x => (I * (m : ℂ) * (ν : ℂ) - x)⁻¹)
  have hp : modalRes ν lam m ^ b * N ^ c = N ^ c * modalRes ν lam m ^ b :=
    ((Commute.pow_pow hD.symm b c)).eq
  calc N ^ a * modalRes ν lam m ^ b * (N ^ c * modalRes ν lam m ^ d)
      = N ^ a * (modalRes ν lam m ^ b * N ^ c) * modalRes ν lam m ^ d := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp, ← Matrix.mul_assoc, ← pow_add, Matrix.mul_assoc, ← pow_add]

/-- **The cube of a Jordan resolvent**: if `N` commutes with `diag(λ)`,
`(∑_{k<q} N^k D^{k+1})³ = ∑_{a,b,c<q} N^{a+b+c} D^{a+b+c+3}` with `D = diag((jmν − λᵢ)⁻¹)`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_cube (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ) :
    jordanRes ν lam N q m * jordanRes ν lam N q m * jordanRes ν lam N q m =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q,
        N ^ (a + b + c) * modalRes ν lam m ^ (a + b + c + 3) := by
  rw [jordanRes_sq ν hc, jordanRes, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pow_mul_pow ν hc]
  congr 2; omega

/-- **The word `u R(m) K R(n) K' R(k) w` of a Jordan block as a modal sum**:
`∑_{c,b,a<q} ∑ᵢⱼₓᵧ₂ₜ uᵢ (N^a)ᵢⱼ Kⱼₓ (N^b)ₓᵧ K'ᵧ₂ (N^c)₂ₜ wₜ /
((jmν − λⱼ)^{a+1}(jnν − λᵧ)^{b+1}(jkν − λₜ)^{c+1})` (no hypothesis on `N`; for `N = 0`,
`q = 1`, the sums of `ModalFourthOrder.pathW_modalRes`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, K', jordanRes ν lam N q k] w =
      ∑ c ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ a ∈ Finset.range q,
        ∑ i, ∑ j, ∑ x, ∑ y, ∑ z, ∑ t, u i * (N ^ a) i j * K j x * (N ^ b) x y * K' y z *
          (N ^ c) z t * w t / ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) *
            (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (b + 1) *
              (I * (k : ℂ) * (ν : ℂ) - lam t) ^ (c + 1)) := by
  simp only [pathW, List.foldr_cons, List.foldr_nil, jordanRes, Matrix.sum_mulVec,
    Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)² K R(n) w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): `∑_{c,a,b<q} ∑ᵢⱼₓᵧ uᵢ (N^{a+b})ᵢⱼ Kⱼₓ (N^c)ₓᵧ wᵧ /
((jmν − λⱼ)^{a+b+2}(jnν − λᵧ)^{c+1})` (for `N = 0`, `q = 1`,
`ModalFourthOrder.pathW_modalRes_RRKR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRKR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m n : ℤ)
    (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, K, jordanRes ν lam N q n] w =
      ∑ c ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
        ∑ i, ∑ j, ∑ x, ∑ y, u i * (N ^ (a + b)) i j * K j x * (N ^ c) x y * w y /
          ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + b + 2) *
            (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (c + 1)) := by
  simp only [pathW, List.foldr_cons, List.foldr_nil]
  rw [Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m) K R(n)² w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): `∑_{b,c,a<q} ∑ᵢⱼₓᵧ uᵢ (N^a)ᵢⱼ Kⱼₓ (N^{b+c})ₓᵧ wᵧ /
((jmν − λⱼ)^{a+1}(jnν − λᵧ)^{b+c+2})` (for `N = 0`, `q = 1`,
`ModalFourthOrder.pathW_modalRes_RKRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RKRR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m n : ℤ)
    (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, jordanRes ν lam N q n] w =
      ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ a ∈ Finset.range q,
        ∑ i, ∑ j, ∑ x, ∑ y, u i * (N ^ a) i j * K j x * (N ^ (b + c)) x y * w y /
          ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) *
            (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (b + c + 2)) := by
  simp only [pathW, List.foldr_cons, List.foldr_nil]
  rw [Matrix.mulVec_mulVec w, jordanRes_sq ν hc]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)³ w` of a Jordan block as a modal sum** (`N` commuting with `diag(λ)`):
`∑_{a,b,c<q} ∑ᵢⱼ uᵢ (N^{a+b+c})ᵢⱼ wⱼ/(jmν − λⱼ)^{a+b+c+3}` (for `N = 0`, `q = 1`,
`ModalFourthOrder.pathW_modalRes_RRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ)
    (u w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, jordanRes ν lam N q m] w =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ i, ∑ j,
        u i * (N ^ (a + b + c)) i j * w j /
          (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + b + c + 3) := by
  simp only [pathW, List.foldr_cons, List.foldr_nil, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [jordanRes_cube ν hc]
  simp only [modalRes, diagonal_pow, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv]
  ring

/-! ## The coefficients and the verdicts for a stable block in Jordan form -/

/-- **The second- and third-order quantities for a stable block in Jordan form** (hypotheses of
`coeffs_jordan`): `secondM D` and `thirdK D` are `resSecondM`, `resThirdK` of the Jordan
resolvents and the modal matrices in the Jordan basis. -/
@[tmio T, powerlib_foundation] theorem secondM_thirdK_jordan (D : HData Y) {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : D.As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re ≠ 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (hC : ∀ i j, star (D.C i j) = D.C (swapS i) (swapS j))
    (hP : ∀ i j, star (D.Ap i j) = D.Am (swapS i) (swapS j)) :
    secondM D = resSecondM D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) ∧
      thirdK D = resThirdK D.ν (jordanRes D.ν lam N q) (stab W V D.C) (stab W V D.Ap)
        (stab W V D.Am) := by
  obtain ⟨e2, e3, e4, e5⟩ := res_stab (mul_eq_one_comm.mp hWV) D.ν D.res D.C D.Ap D.Am
  rw [res_conj_jordan D hWV hAs hlam hc hN] at e2 e3 e4 e5
  refine ⟨?_, ?_⟩
  · rw [secondM_resolvent_form D hC hP, resSecondM, resSecondM, e2, e3, stab_crit, stab_crit]
  · rw [thirdK_resolvent_form D hC hP, resThirdK, resThirdK, e2, e3, e4, e5, stab_crit,
      stab_crit]

/-- **The fourth-order coefficients for a stable block in Jordan form** (hypotheses of
`coeffs_jordan`): `a₄`, `b₄` are `ModalFourthOrder.resA4`, `resB4` with the Jordan resolvents
`jordanRes ν λ N q` and the modal matrices `stab W V C`, …; every path word is then a finite
sum over the modes with poles of order up to the chain lengths (`path1_jordanRes`,
`pathSq_jordanRes`, `path2_jordanRes`, `pathW_jordanRes`, `pathW_jordanRes_RRKR`,
`pathW_jordanRes_RKRR`, `pathW_jordanRes_RRR`). -/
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

/-- **The second-, third- and fourth-order quantities of a block core with a stable block in
Jordan form.** With `A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`,
`diag(λ) N = N diag(λ)`, `Re λᵢ ≠ 0`): `secondM`, `thirdK` and `fourthK` of the core are
`resSecondM`, `resThirdK`, `resFourthK` of `jordanRes (ω/2) λ N q` and
`stab W V (coreC s d B)`, `stab W V (coreP A)`, `stab W V (coreP Ā)`. -/
@[tmio T, powerlib_foundation] theorem core_jordan (s d ω : ℝ) {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W) (hlam : ∀ i, (lam i).re ≠ 0)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resSecondM (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) ∧
      thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) ∧
      fourthK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) =
        resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) := by
  rw [coreData_eq]
  set D : HData Y := ⟨ω / 2, As, coreC s d B, coreP A, coreP (A.map star)⟩
  obtain ⟨h1, h2⟩ := secondM_thirdK_jordan D hWV hAs hlam hc hN (coreC_star s d B)
    (coreP_star A)
  exact ⟨h1, h2, fourthK_jordan D hWV hAs hlam hc hN (coreC_star s d B) (coreP_star A)⟩

/-- **The eigenvalues of a stable block in Jordan form**: if `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`), every complex eigenvalue of `A_s` is some
`λᵢ` (on an eigenvector `x = W v` of `diag(λ) + N`, `(diag(λ) − μ)^q x = (−N)^q x = 0`). -/
@[tmio T, powerlib_foundation] theorem eig_jordan {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0) {μ : ℂ} {v : Y → ℂ}
    (hv : v ≠ 0) (h : As.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) : ∃ i, μ = lam i := by
  have hVW : V * W = 1 := mul_eq_one_comm.mp hWV
  set x := W *ᵥ v with hx
  have hx0 : x ≠ 0 := by
    intro h0; apply hv
    have : V *ᵥ x = v := by simp [hx, Matrix.mulVec_mulVec, hVW]
    rw [← this, h0, Matrix.mulVec_zero]
  have hDN : (diagonal lam + N) *ᵥ x = μ • x := by
    have : W *ᵥ (As.map (algebraMap ℝ ℂ) *ᵥ v) = (diagonal lam + N) *ᵥ x := by
      rw [hAs, hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hWV, Matrix.one_mul]
    rw [← this, h, Matrix.mulVec_smul]
  set Dm : Matrix Y Y ℂ := diagonal lam - μ • 1 with hDm
  have hDx : Dm *ᵥ x = -N *ᵥ x := by
    rw [hDm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hDN,
      Matrix.add_mulVec, Matrix.neg_mulVec]
    abel
  have hcm : Dm * -N = -N * Dm := by
    rw [hDm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul, hc,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hpow : ∀ k : ℕ, (Dm ^ k) *ᵥ x = ((-N) ^ k) *ᵥ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : Dm ^ k * -N = -N * Dm ^ k := ((Commute.pow_left hcm k)).eq
      rw [pow_succ, ← Matrix.mulVec_mulVec, hDx, Matrix.mulVec_mulVec, hk,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have h0 : (Dm ^ q) *ᵥ x = 0 := by
    rw [hpow q, neg_pow, hN, Matrix.mul_zero, Matrix.zero_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  refine ⟨i, ?_⟩
  have hD : Dm = diagonal fun j => lam j - μ := by
    rw [hDm]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have h1 := congrFun h0 i
  rw [hD, diagonal_pow, mulVec_diagonal, Pi.zero_apply] at h1
  have h2 : (lam i - μ) ^ q = 0 := (mul_eq_zero.1 h1).resolve_right hi
  exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)).symm

section Contraction

open scoped Matrix.Norms.Operator

/-- **A stable block in Jordan form with `Re λᵢ < 0` contracts over every period**:
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`) gives
`ρ(e^{TA_s}) < 1` for `T > 0` (`eig_jordan`: `A_s` is Hurwitz;
`ForcedOrbit.spectralRadius_expS_of_hurwitz` after reindexing `Y` by `Fin (card Y)`). -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_jordan {As : Matrix Y Y ℝ}
    {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    {T : ℝ} (hT : 0 < T) :
    spectralRadius ℂ ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ)) < 1 := by
  set e := Fintype.equivFin Y
  have hH : LinearSystems.IsHurwitz (reindex e e As) := by
    intro μ v hv heq
    have hv' : v ∘ e ≠ 0 := by
      intro h0; apply hv; funext i
      have := congrFun h0 (e.symm i)
      simpa using this
    have heq' : As.map (algebraMap ℝ ℂ) *ᵥ (v ∘ e) = μ • (v ∘ e) := by
      have h1 := Matrix.submatrix_mulVec_equiv (As.map (algebraMap ℝ ℂ)) v e.symm e.symm
      have h2 : (As.map (algebraMap ℝ ℂ)).submatrix e.symm e.symm = (reindex e e As).map
          (algebraMap ℝ ℂ) := by
        ext i j; simp [reindex_apply]
      rw [h2, heq] at h1
      funext i
      have := congrFun h1 (e i)
      simpa using this.symm
    obtain ⟨i, hi⟩ := eig_jordan hWV hAs hc hN hv' heq'
    rw [hi, neg_zero]; exact hlam i
  have h := ForcedOrbit.spectralRadius_expS_of_hurwitz hH hT
  have hx : BlockAveraging.expS (reindex e e As) T =
      reindexAlgEquiv ℝ ℝ e (BlockAveraging.expS As T) := by
    have hcont : Continuous (reindexAlgEquiv ℝ ℝ e).toRingHom :=
      continuous_id.matrix_reindex e e
    rw [BlockAveraging.expS, BlockAveraging.expS]
    have := NormedSpace.map_exp (reindexAlgEquiv ℝ ℝ e).toRingHom hcont (T • As)
    rw [show T • reindex e e As = (reindexAlgEquiv ℝ ℝ e).toRingHom (T • As) by
      ext i j; simp [reindex_apply]]
    exact this.symm
  have hm : (BlockAveraging.expS (reindex e e As) T).map (algebraMap ℝ ℂ) =
      reindexAlgEquiv ℂ ℂ e ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ)) := by
    rw [hx]; ext i j; simp [reindex_apply]
  rw [hm] at h
  have hs := AlgEquiv.spectrum_eq (reindexAlgEquiv ℂ ℂ e)
    ((BlockAveraging.expS As T).map (algebraMap ℝ ℂ))
  unfold spectralRadius at h ⊢
  rwa [quasispectrum_eq_spectrum_union_zero, hs, ← quasispectrum_eq_spectrum_union_zero] at h

end Contraction

/-- **A block core with a stable block in Jordan form on its degenerate first-order boundary,
decided at third order by sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε`
with `A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
`Re λᵢ < 0`), on the first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`,
`s > shiftRe B`, with `BlockCoreClosedForm.blockMixed s d ω A_s A B = 0`: the sign of
`resThirdK (ω/2) (jordanRes (ω/2) λ N q) (stab W V (coreC s d B)) (stab W V (coreP A))
(stab W V (coreP Ā))` decides — positive puts every Floquet multiplier inside the unit circle,
negative gives Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem jordan_third_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ}
    (hWV : W * V = 1) (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0) :
    (0 < resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω) (by positivity)
  have h := resolvent_third_order hω As A B hρ hs hb hm
  rwa [← (core_resolvent_form s d ω As A B).2,
    (core_jordan s d ω hWV hAs (fun i => (hlam i).ne) hc hN A B).2.1] at h

/-- **A block core with a stable block in Jordan form on its fourth-order boundary, decided by
sums over the modes.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`), on the
first-order boundary `(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the Jordan-form
`ModalThirdOrder.resThirdK = 0`: the sign of
`resFourthK (ω/2) (jordanRes (ω/2) λ N q) (stab W V (coreC s d B)) (stab W V (coreP A))
(stab W V (coreP Ā))` — a finite sum over the modes (`pathW_jordanRes`, …) — decides:
positive puts every Floquet multiplier inside the unit circle, negative gives Floquet
instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem jordan_fourth_order {s d ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ} {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ}
    (hWV : W * V = 1) (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
    (hlam : ∀ i, (lam i).re < 0) (hc : diagonal lam * N = N * diagonal lam) (hN : N ^ q = 0)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hs : 0 < s - shiftRe B)
    (hb : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hm : BlockCoreClosedForm.blockMixed s d ω As A B = 0)
    (hk : resThirdK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω) (by positivity)
  have hJ := core_jordan s d ω hWV hAs (fun i => (hlam i).ne) hc hN A B
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2, hJ.2.1]
    exact hk
  have h := resolvent_fourth_order hω As A B hρ hs hb hm hk'
  rwa [← core_fourth_resolvent_form s d ω As A B, hJ.2.2] at h

/-- **The fourth-order verdict in physical coordinates for a stable block in Jordan form.** Let
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`), `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`), `A = Q A₁ P`, `B = Q A₀' P`, on the
first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`, `shiftRe B < 0`, with
`blockMixed 0 0 ω A_s A B = 0` and the Jordan-form
`resThirdK (ω/2) (jordanRes (ω/2) λ N q) (stab W V (coreC 0 0 B)) (stab W V (coreP A))
(stab W V (coreP Ā)) = 0`. Then the Jordan-form `resFourthK` of the same data `> 0` puts every
Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `< 0` gives
Floquet instability, for all small `ε > 0` (`ModalFourthOrder.physical_resolvent_fourth_order`,
`spectralRadius_expS_jordan`, `core_jordan`). -/
@[tmio T, powerlib_foundation] theorem physical_jordan_fourth_order {X : Type*} [Fintype X]
    [DecidableEq X] {ω : ℝ} (hω : 0 < ω) {As : Matrix Y Y ℝ} {V W : Matrix Y Y ℂ}
    {lam : Y → ℂ} {N : Matrix Y Y ℂ} {q : ℕ} (hWV : W * V = 1)
    (hAs : As.map (algebraMap ℝ ℂ) = V * (diagonal lam + N) * W)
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
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω) (by positivity)
  have hJ := core_jordan 0 0 ω hWV hAs (fun i => (hlam i).ne) hc hN A B
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2, hJ.2.1]
    exact hk
  have h := physical_resolvent_fourth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk'
  rwa [← core_fourth_resolvent_form 0 0 ω As A B, hJ.2.2] at h

end powerlib.ParametricResonance.JordanStableBlock
