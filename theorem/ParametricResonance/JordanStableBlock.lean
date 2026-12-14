import theorem.ParametricResonance.ModalThirdOrder

/-! # Defective stable blocks: the harmonic coefficients as modal sums with higher-order poles

`theorem/ParametricResonance/ModalThirdOrder.lean` writes the harmonic coefficients `a₂, b₂, a₃,
b₃` of a block core through the resolvents `(jmν − A_s)⁻¹` of its stable block, and as sums over
the modes for a diagonalizable `A_s`, leaving defective stable blocks to the resolvent form. This
file gives the modal form for every stable block in Jordan form.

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

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with a stable block in complex
  Jordan form `V (diag(λ) + N) W`, `W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
  `Re λᵢ ≠ 0`; every `m`. The verdicts are those of `ModalThirdOrder.resolvent_third_order`
  (`ρ(e^{TA_s}) < 1`, all small `ε > 0`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ModalThirdOrder.lean` (Scope: "Not covered:
a modal form for defective stable blocks (their resolvents have higher-order poles …)"); the
resolvent of a Jordan block (Kato, *Perturbation Theory for Linear Operators*, Ch. I §5.3, the
Laurent expansion at an eigenvalue); `ModalThirdOrder.coeffs_resolvent_form`,
`ModalThirdOrder.res_stab`, `ModalThirdOrder.res_modal`, `ModalThirdOrder.path1_modalRes`.

Results.
* `jordanRes` — the Jordan resolvents `∑_{k<q} N^k diag((jmν − λ)^{−(k+1)})`.
* `inv_jordan`, `res_jordan` — the resolvent of a stable block in Jordan form.
* `coeffs_jordan` — `a₂, b₂, a₃, b₃` with the Jordan resolvents.
* `path1_jordanRes` — the path through one resolvent as a modal sum with higher-order poles.
* `jordanRes_apply`, `jordanRes_sq`, `pathSq_jordanRes`, `path2_jordanRes` — the paths through
  the square of one resolvent and through two resolvents as modal sums.

Corrections.
None: an extension (defective stable blocks in modal form).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.JordanStableBlock

open Matrix Complex
open BlockThirdOrderClosedForm ModalThirdOrder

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

@[tmio T, powerlib_foundation] private theorem res_conj_jordan (D : HData Y)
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

end powerlib.ParametricResonance.JordanStableBlock
