import theorem.ParametricResonance.ModalFourthOrder
import theorem.ParametricResonance.StableHurwitz

/-! # Defective stable blocks: the higher harmonic coefficients as modal sums

`theorem/ParametricResonance/ModalThirdOrder.lean` and `ModalFourthOrder.lean` write the harmonic
coefficients `a₂ … b₄` of a block core through the resolvents `(jmν − A_s)⁻¹` of its stable
block, and as sums over the modes for a diagonalizable `A_s`. `ModalThirdOrder` also gives the
Jordan resolvents of a stable block in Jordan form (`ModalThirdOrder.jordanRes`,
`ModalThirdOrder.res_jordan`, `ModalThirdOrder.res_conj_jordan`), `a₂ … b₃`, `secondM`,
`thirdK` with them (`ModalThirdOrder.coeffs_jordan`, `ModalThirdOrder.secondM_thirdK_jordan`),
the path through one resolvent (`ModalThirdOrder.path1_jordanRes`) and the contraction
`ρ(e^{TA_s}) < 1` for `Re λᵢ < 0` (`ModalThirdOrder.spectralRadius_expS_jordan`);
`ModalFourthOrder` gives `a₄`, `b₄`, `fourthK` with them (`ModalFourthOrder.coeffs4_jordan`,
`ModalFourthOrder.fourthK_jordan`) and every word of single Jordan resolvents
(`ModalFourthOrder.pathW_jordanRes_runWord`). This file gives the remaining paths as modal sums
with combined powers of `N`, the quantities of the block core, and the verdicts at third and
fourth order, for every stable block in Jordan form.

* The square of one resolvent (`jordanRes_sq`, `pathSq_jordanRes`):
  `u R(m)² w = ∑_{k,l<q} ∑ᵢⱼ uᵢ (N^{k+l})ᵢⱼ wⱼ/(jmν − λⱼ)^{k+l+2}` (`N` commutes with the
  diagonal resolvent); two resolvents through a stable–stable block (`jordanRes_apply`,
  `path2_jordanRes`): `u R(m) K R(n) w = ∑ᵢⱼₐᵦ ∑_{k,l<q} uᵢ (N^k)ᵢⱼ Kⱼₐ (N^l)ₐᵦ wᵦ /
  ((jmν − λⱼ)^{k+1}(jnν − λᵦ)^{l+1})`. With `ModalThirdOrder.path1_jordanRes` every term of
  `resA2 … resB3` is an explicit sum over the modes.
* Three resolvents, the words of `ModalFourthOrder.resA4`, `resB4` (`jordanRes_cube`,
  `pathW_jordanRes`, `pathW_jordanRes_RRKR`, `pathW_jordanRes_RKRR`, `pathW_jordanRes_RRR`):
  `u R(m) K R(n) K' R(k) w = ∑_{a,b,c<q} ∑ uᵢ (N^a)ᵢⱼ Kⱼₓ (N^b)ₓᵧ K'ᵧ₂ (N^c)₂ₜ wₜ /
  ((jmν − λⱼ)^{a+1}(jnν − λᵧ)^{b+1}(jkν − λₜ)^{c+1})`, and for the repeated resolvents
  `R(m)² ↦ ∑_{a,b} N^{a+b}/(jmν − λ)^{a+b+2}`, `R(m)³ ↦ ∑_{a,b,c} N^{a+b+c}/(jmν − λ)^{a+b+c+3}`.
* The block core (`core_jordan`): `secondM`, `thirdK`, `fourthK` with the Jordan resolvents and
  the modal matrices in the Jordan basis.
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
`ModalThirdOrder.res_stab`, `ModalThirdOrder.res_conj_jordan`,
`ModalThirdOrder.commute_diagonal_comp`, `ModalThirdOrder.secondM_thirdK_jordan`,
`ModalThirdOrder.spectralRadius_expS_jordan`; `ModalFourthOrder.coeffs4_resolvent_form`,
`ModalFourthOrder.fourthK_jordan`, `ModalFourthOrder.resolvent_fourth_order` (the wave-14 open
item of `ModalFourthOrder`: the three-resolvent words of a Jordan block).

Results.
* `jordanRes_apply`, `jordanRes_sq`, `pathSq_jordanRes`, `path2_jordanRes` — the paths through
  the square of one resolvent and through two resolvents as modal sums.
* `pow_mul_pow` — products of powers of `N` and of the diagonal resolvent combine.
* `jordanRes_cube`, `pathW_jordanRes`, `pathW_jordanRes_RRKR`, `pathW_jordanRes_RKRR`,
  `pathW_jordanRes_RRR` — the three-resolvent words as modal sums.
* `core_jordan` — the second-, third- and fourth-order quantities of the block core with the
  Jordan resolvents.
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

/-- **The square of a Jordan resolvent**: if `N` commutes with `diag(λ)`,
`(∑_{k<q} N^k D^{k+1})² = ∑_{k,l<q} N^{k+l} D^{k+l+2}` with `D = diag((jmν − λᵢ)⁻¹)`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_sq (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ) :
    jordanRes ν lam N q m * jordanRes ν lam N q m = ∑ k ∈ Finset.range q,
      ∑ l ∈ Finset.range q, N ^ (k + l) * modalRes ν lam m ^ (k + l + 2) := by
  rw [jordanRes, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_mul_pow ν hc]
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
`q = 1`, the sums of `ModalFourthOrder.pathW_modalRes_runWord`). -/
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
`ModalFourthOrder.pathW_modalRes_runWord`). -/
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
`ModalFourthOrder.pathW_modalRes_runWord`). -/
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
`ModalFourthOrder.pathW_modalRes_runWord`). -/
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
`ModalThirdOrder.spectralRadius_expS_jordan`, `core_jordan`). -/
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
