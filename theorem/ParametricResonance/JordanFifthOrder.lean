import theorem.ParametricResonance.ModalFifthModes
import theorem.ParametricResonance.JordanStableBlock

/-! # Block cores at fifth order: stable blocks in Jordan form, modal sums with higher-order poles

`ModalFifthOrder` writes the fifth-order quantity `harmK 4` of a block core through the
resolvents `R(m) = (jmν − A_s)⁻¹` of its stable block; `ModalFifthModes` gives its modal form for
a diagonalizable `A_s`. This file gives it for a stable block in Jordan form
`A_s = V (diag(λ) + N) W`, as `JordanStableBlock` does at third and fourth order: the resolvents
are the Jordan resolvents
`JordanStableBlock.jordanRes ν λ N q = ∑_{k<q} N^k diag((jmν − λ)⁻¹)^{k+1}`.

* The fourth power of a Jordan resolvent (`jordanRes_four`):
  `R(m)⁴ = ∑_{a,b,c,e<q} N^{a+b+c+e} diag((jmν − λ)⁻¹)^{a+b+c+e+4}` (`N` commuting with `diag(λ)`).
* The four-resolvent words as modal sums (`pathW_jordanRes_RKRKRKR`, `pathW_jordanRes_RKRKRR`,
  `pathW_jordanRes_RKRRKR`, `pathW_jordanRes_RRKRKR`, `pathW_jordanRes_RKRRR`,
  `pathW_jordanRes_RRKRR`, `pathW_jordanRes_RRRKR`, `pathW_jordanRes_RRRR`): the eight word shapes
  of `ModalFifthOrder.resA5`, `resB5` through four Jordan resolvents; a run `R(m)^r` contributes
  `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole `(jmν − λ)^{a₁+⋯+a_r+r}`. For `N = 0`, `q = 1`
  they are the sums of `ModalFifthModes`.
* The coefficients (`coeffs5_jordan`, `fifthK_jordan`, `core_fifth_jordan`): `a₅`, `b₅` and
  `harmK 4` with the Jordan resolvents and the modal matrices in the Jordan basis
  (`ModalFifthModes.res_stab5`, `JordanStableBlock.res_conj_jordan`).
* Verdicts (`jordan_fifth_order`, in physical coordinates `physical_jordan_fifth_order`): on the
  first-order boundary with `blockMixed = 0` and the Jordan-form `resThirdK = resFourthK = 0`, the
  sign of the Jordan-form `resFifthK` decides (inside the unit circle / Floquet unstable, all
  small `ε > 0`); the same sum gives the frame exponent `κ₄ = T resFifthK/(2(shiftRe B − s))`
  and the critical multiplier `−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵ + O(ε⁶)`, in physical
  coordinates `−1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)`.

Scope.
* Generic mathematics: harmonic data on `Fin 2 ⊕ Y` (`Y` finite) with a stable block in complex
  Jordan form `V (diag(λ) + N) W`, `W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`,
  `Re λᵢ ≠ 0` (the verdicts: `Re λᵢ < 0`, `ω > 0`, all small `ε > 0`), real harmonic data.
* Sixth order: `ModalSixthModes` (`ModalSixthModes.jordan_sixth_order`,
  `ModalSixthModes.physical_jordan_sixth_order`); words of single Jordan resolvents of every
  length as modal sums, with no commutation hypothesis on `N`:
  `ModalWordSums.pathW_jordanRes_runWord`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the Jordan-block modal sums at fifth order, left
open in `theorem/ParametricResonance/ModalFifthOrder.lean`, Scope);
`JordanStableBlock.jordanRes_cube`, `JordanStableBlock.pow_mul_pow`,
`JordanStableBlock.res_conj_jordan`, `JordanStableBlock.core_jordan`,
`JordanStableBlock.spectralRadius_expS_jordan`, `ModalFifthModes.res_stab5`,
`ModalFifthOrder.resolvent_fifth_order`, `ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`, `ModalFifthOrder.physical_resolvent_fifth_order`
(`theorem/ParametricResonance/JordanStableBlock.lean`,
`theorem/ParametricResonance/ModalFifthModes.lean`,
`theorem/ParametricResonance/ModalFifthOrder.lean`); the resolvent of a Jordan block (Kato,
*Perturbation Theory for Linear Operators*, Ch. I §5.3).

Results.
* `jordanRes_four` — the fourth power of a Jordan resolvent.
* `pathW_jordanRes_RKRKRKR`, `pathW_jordanRes_RKRKRR`, `pathW_jordanRes_RKRRKR`,
  `pathW_jordanRes_RRKRKR`, `pathW_jordanRes_RKRRR`, `pathW_jordanRes_RRKRR`,
  `pathW_jordanRes_RRRKR`, `pathW_jordanRes_RRRR` — the four-resolvent words as modal sums.
* `coeffs5_jordan`, `fifthK_jordan`, `core_fifth_jordan` — the fifth-order coefficients and
  quantity with the Jordan resolvents.
* `jordan_fifth_order`, `physical_jordan_fifth_order` — the verdicts, `κ₄` and the critical
  multiplier.

Corrections.
None: an extension (the fifth order of `JordanStableBlock`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.JordanFifthOrder

open Matrix Complex Filter Topology
open BlockThirdOrderClosedForm ModalThirdOrder
open BlockAllOrdersHarmonic (aS bS)
open AllOrdersIdentification (harmK)
open ModalFourthOrder (pathW resFourthK res_stab4 core_fourth_resolvent_form)
open ModalFifthOrder (resA5 resB5 resFifthK coeffs5_resolvent_form fifthK_resolvent_form
  core_fifth_resolvent_form resolvent_fifth_order resolvent_fifth_kappa resolvent_fifth_multiplier
  physical_resolvent_fifth_order)
open ModalFifthModes (res_stab5)
open JordanStableBlock (jordanRes jordanRes_sq jordanRes_cube pow_mul_pow res_conj_jordan
  core_jordan spectralRadius_expS_jordan)
open BlockAveraging (shiftRe shiftIm)
open TwoToOne (left right)

set_option linter.unusedSimpArgs false

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Four resolvents: the words of the fifth order -/

/-- **The fourth power of a Jordan resolvent**: if `N` commutes with `diag(λ)`,
`(∑_{k<q} N^k D^{k+1})⁴ = ∑_{a,b,c,e<q} N^{a+b+c+e} D^{a+b+c+e+4}` with
`D = diag((jmν − λᵢ)⁻¹)`. -/
@[tmio T, powerlib_foundation] theorem jordanRes_four (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam) (q : ℕ) (m : ℤ) :
    jordanRes ν lam N q m * jordanRes ν lam N q m * jordanRes ν lam N q m *
        jordanRes ν lam N q m =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q,
        N ^ (a + b + c + e) * modalRes ν lam m ^ (a + b + c + e + 4) := by
  rw [jordanRes_cube ν hc, jordanRes, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pow_mul_pow ν hc]
  congr 2; omega

/-- **The word `u R(m) K R(n) K' R(k) K'' R(p) w` of a Jordan block as a modal sum**: a run `R(m)^r`
contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole `(jmν − λ)^{a₁+⋯+a_r+r}` (for `N = 0`,
`q = 1`, `ModalFifthModes.pathW_modalRes_RKRKRKR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RKRKRKR (ν : ℝ) (lam : Y → ℂ)
    (N : Matrix Y Y ℂ)
    (q : ℕ) (m n k p : ℤ) (u : Y → ℂ) (K K' K'' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, K', jordanRes ν lam N q k, K'',
      jordanRes ν lam N q p] w =
      ∑ e ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, ∑ z, ∑ t, ∑ g, ∑ h, u i * (N ^ a) i j * K j x * (N ^ b) x y * K' y z *
        (N ^ c) z t * K'' t g * (N ^ e) g h * w h / ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) *
        (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (b + 1) * (I * (k : ℂ) * (ν : ℂ) - lam t) ^ (c + 1) *
        (I * (p : ℂ) * (ν : ℂ) - lam h) ^ (e + 1)) := by
  simp only [pathW, List.foldr_cons, List.foldr_nil]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m) K R(n) K' R(k)² w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole
`(jmν − λ)^{a₁+⋯+a_r+r}` (for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RKRKRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RKRKRR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, K', jordanRes ν lam N q k,
      jordanRes ν lam N q k] w =
      ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, ∑ z, ∑ t, u i * (N ^ a) i j * K j x * (N ^ b) x y * K' y z * (N ^ (c + e)) z
        t * w t / ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) * (I * (n : ℂ) * (ν : ℂ) - lam y)
        ^ (b + 1) * (I * (k : ℂ) * (ν : ℂ) - lam t) ^ (c + e + 2)) := by
  have h2 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ x) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, N ^ (a + b) * modalRes ν lam m ^ (a + b + 2)) *ᵥ
        x := fun m x => by
    rw [Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h2]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m) K R(n)² K' R(k) w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole
`(jmν − λ)^{a₁+⋯+a_r+r}` (for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RKRRKR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RKRRKR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, jordanRes ν lam N q n, K',
      jordanRes ν lam N q k] w =
      ∑ e ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, ∑ z, ∑ t, u i * (N ^ a) i j * K j x * (N ^ (b + c)) x y * K' y z *
        (N ^ e) z t * w t / ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) *
        (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (b + c + 2) * (I * (k : ℂ) * (ν : ℂ) - lam t) ^ (e + 1))
        := by
  have h2 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ x) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, N ^ (a + b) * modalRes ν lam m ^ (a + b + 2)) *ᵥ
        x := fun m x => by
    rw [Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h2]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)² K R(n) K' R(k) w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole
`(jmν − λ)^{a₁+⋯+a_r+r}` (for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RRKRKR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRKRKR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n k : ℤ) (u : Y → ℂ) (K K' : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, K, jordanRes ν lam N q n, K',
      jordanRes ν lam N q k] w =
      ∑ e ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, ∑ z, ∑ t, u i * (N ^ (a + b)) i j * K j x * (N ^ c) x y * K' y z *
        (N ^ e) z t * w t / ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + b + 2) *
        (I * (n : ℂ) * (ν : ℂ) - lam y) ^ (c + 1) * (I * (k : ℂ) * (ν : ℂ) - lam t) ^ (e + 1)) := by
  have h2 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ x) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, N ^ (a + b) * modalRes ν lam m ^ (a + b + 2)) *ᵥ
        x := fun m x => by
    rw [Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h2]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m) K R(n)³ w` of a Jordan block as a modal sum** (`N` commuting with `diag(λ)`):
a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole `(jmν − λ)^{a₁+⋯+a_r+r}`
(for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RKRRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RKRRR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, K, jordanRes ν lam N q n, jordanRes ν lam N q n,
      jordanRes ν lam N q n] w =
      ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, u i * (N ^ a) i j * K j x * (N ^ (b + c + e)) x y * w y /
        ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1) * (I * (n : ℂ) * (ν : ℂ) - lam y)
        ^ (b + c + e + 3)) := by
  have h3 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ
      (jordanRes ν lam N q m *ᵥ x)) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, N ^ (a + b + c) *
        modalRes ν lam m ^ (a + b + c + 3)) *ᵥ x := fun m x => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, jordanRes_cube ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h3]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)² K R(n)² w` of a Jordan block as a modal sum** (`N` commuting with
`diag(λ)`): a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole
`(jmν − λ)^{a₁+⋯+a_r+r}` (for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RRKRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRKRR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, K, jordanRes ν lam N q n,
      jordanRes ν lam N q n] w =
      ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, u i * (N ^ (a + b)) i j * K j x * (N ^ (c + e)) x y * w y /
        ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + b + 2) * (I * (n : ℂ) * (ν : ℂ) - lam y)
        ^ (c + e + 2)) := by
  have h2 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ x) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, N ^ (a + b) * modalRes ν lam m ^ (a + b + 2)) *ᵥ
        x := fun m x => by
    rw [Matrix.mulVec_mulVec, jordanRes_sq ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h2]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)³ K R(n) w` of a Jordan block as a modal sum** (`N` commuting with `diag(λ)`):
a run `R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole `(jmν − λ)^{a₁+⋯+a_r+r}`
(for `N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RRRKR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRRKR (ν : ℝ) {lam : Y → ℂ}
    {N : Matrix Y Y ℂ} (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m n : ℤ) (u : Y → ℂ) (K : Matrix Y Y ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, jordanRes ν lam N q m, K,
      jordanRes ν lam N q n] w =
      ∑ e ∈ Finset.range q, ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ i,
        ∑ j, ∑ x, ∑ y, u i * (N ^ (a + b + c)) i j * K j x * (N ^ e) x y * w y /
        ((I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + b + c + 3) * (I * (n : ℂ) * (ν : ℂ) - lam y)
        ^ (e + 1)) := by
  have h3 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ
      (jordanRes ν lam N q m *ᵥ x)) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, N ^ (a + b + c) *
        modalRes ν lam m ^ (a + b + c + 3)) *ᵥ x := fun m x => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, jordanRes_cube ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h3]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- **The word `u R(m)⁴ w` of a Jordan block as a modal sum** (`N` commuting with `diag(λ)`): a run
`R(m)^r` contributes `∑_{a₁ … a_r < q} N^{a₁+⋯+a_r}` and the pole `(jmν − λ)^{a₁+⋯+a_r+r}` (for
`N = 0`, `q = 1`, `ModalFifthModes.pathW_modalRes_RRRR`). -/
@[tmio T, powerlib_foundation] theorem pathW_jordanRes_RRRR (ν : ℝ) {lam : Y → ℂ} {N : Matrix Y Y ℂ}
    (hc : diagonal lam * N = N * diagonal lam)
    (q : ℕ) (m : ℤ) (u : Y → ℂ) (w : Y → ℂ) :
    pathW u [jordanRes ν lam N q m, jordanRes ν lam N q m, jordanRes ν lam N q m,
      jordanRes ν lam N q m] w =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q, ∑ i,
        ∑ j, u i * (N ^ (a + b + c + e)) i j * w j / (I * (m : ℂ) * (ν : ℂ) - lam j)
        ^ (a + b + c + e + 4) := by
  have h4 : ∀ (m : ℤ) (x : Y → ℂ), jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ
      (jordanRes ν lam N q m *ᵥ (jordanRes ν lam N q m *ᵥ x))) =
      (∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ e ∈ Finset.range q, N
        ^ (a + b + c + e) * modalRes ν lam m ^ (a + b + c + e + 4)) *ᵥ x := fun m x => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, jordanRes_four ν hc]
  simp only [pathW, List.foldr_cons, List.foldr_nil, h4]
  simp only [jordanRes, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [modalRes, diagonal_pow, dotProduct, Matrix.mulVec, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply, inv_pow, div_eq_mul_inv, mul_inv]
  ring


/-! ## The coefficients and the verdicts for a stable block in Jordan form -/

/-- **The fifth-order coefficients for a stable block in Jordan form** (hypotheses of
`JordanStableBlock.coeffs_jordan`): `a₅ = aS D 5`, `b₅ = bS D 5` are `ModalFifthOrder.resA5`,
`resB5` with the Jordan resolvents `jordanRes ν λ N q` and the modal matrices `stab W V C`, …;
every path word is then a finite sum over the modes with poles of order up to the chain lengths
(`pathW_jordanRes_RKRKRKR`, `pathW_jordanRes_RKRKRR`, `pathW_jordanRes_RKRRKR`,
`pathW_jordanRes_RRKRKR`, `pathW_jordanRes_RKRRR`, `pathW_jordanRes_RRKRR`, `pathW_jordanRes_RRRKR`,
`pathW_jordanRes_RRRR` and the words through at most three resolvents of `JordanStableBlock`). -/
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

/-- **A block core with a stable block in Jordan form on its fourth-order boundary, decided at
fifth order.** For `BlockAveraging.fullN s d ω A_s A B 0 ε` with `A_s = V (diag(λ) + N) W`
(`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`), on the first-order boundary
`(s − shiftRe B)² + (d − shiftIm B)² = |g/2|²`, `s > shiftRe B`, with
`BlockCoreClosedForm.blockMixed s d ω A_s A B = 0` and the Jordan-form
`ModalThirdOrder.resThirdK = ModalFourthOrder.resFourthK = 0` at
`(ω/2, jordanRes (ω/2) λ N q, stab W V (coreC s d B), stab W V (coreP A), stab W V (coreP Ā))`:
the sign of `resFifthK` at the same data — a finite sum over the modes (`pathW_jordanRes_RKRKRKR`,
`pathW_jordanRes_RKRKRR`, `pathW_jordanRes_RKRRKR`, `pathW_jordanRes_RRKRKR`,
`pathW_jordanRes_RKRRR`, `pathW_jordanRes_RRKRR`, `pathW_jordanRes_RRRKR`, `pathW_jordanRes_RRRR`,
…) —
decides: positive puts every Floquet multiplier inside the unit circle, negative gives Floquet
instability, for all small `ε > 0`. The size of the effect is the same Jordan-form sum: the frame
exponents `κ_j` vanish for `j < 4`, `κ₄ = T resFifthK/(2(shiftRe B − s))` (`T = 2π/ω`), and there
is `K ≥ 0` such that for all small `ε > 0` the monodromy has a real eigenvalue within `K ε⁶` of
`−1 − (T resFifthK/(2(shiftRe B − s))) ε⁵` (`ModalFifthOrder.resolvent_fifth_kappa`,
`ModalFifthOrder.resolvent_fifth_multiplier`, `core_fifth_jordan`). -/
@[tmio T, powerlib_foundation] theorem jordan_fifth_order {s d ω : ℝ} (hω : 0 < ω)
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
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) ∧
      (∀ j < 4, BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
        (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) ∧
      BlockAllOrders.frameKappa (BlockAveraging.Fzc s d ω (2 * Real.pi / ω) As A B)
          (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) 4 =
        2 * Real.pi / ω * resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC s d B))
          (stab W V (coreP A)) (stab W V (coreP (A.map star))) / (2 * (shiftRe B - s)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
        (μ • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) -
          Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).det =
            0 ∧
        |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (jordanRes (ω / 2) lam N q)
            (stab W V (coreC s d B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
            (2 * (shiftRe B - s)) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hJ := core_jordan s d ω hWV hAs hl hc hN A B
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form s d ω As A B).2, hJ.2.1]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC s d B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form s d ω As A B, hJ.2.2]
    exact hk4
  have h := resolvent_fifth_order hω As A B hρ hs hb hm hk' hk4'
  have hκ := resolvent_fifth_kappa hω As A B hρ hs hb hm hk' hk4'
  have hμ := resolvent_fifth_multiplier hω As A B hρ hs hb hm hk' hk4'
  rw [← core_fifth_resolvent_form s d ω As A B,
    core_fifth_jordan s d ω hWV hAs hl hc hN A B] at h hκ hμ
  exact ⟨h.1, h.2, hκ.1, hκ.2, hμ⟩

/-- **The fifth-order verdict and critical multiplier in physical coordinates for a stable block
in Jordan form.** Let `Q A₀c P = diag(complexSymm(0, ω/2), A_s)` (`P Q = Q P = 1`),
`A_s = V (diag(λ) + N) W` (`W V = 1`, `N^q = 0`, `diag(λ) N = N diag(λ)`, `Re λᵢ < 0`),
`A = Q A₁ P`, `B = Q A₀' P`, on the first-order boundary `shiftRe B² + shiftIm B² = |g/2|²`,
`shiftRe B < 0`, with `blockMixed 0 0 ω A_s A B = 0` and the Jordan-form
`resThirdK = resFourthK = 0` at `(ω/2, jordanRes (ω/2) λ N q, stab W V (coreC 0 0 B),
stab W V (coreP A), stab W V (coreP Ā))`. Then, for all small `ε > 0`, for
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})`: the Jordan-form `resFifthK > 0` at the same data puts every
Floquet multiplier inside the unit circle, `< 0` gives Floquet instability, and there is a real
multiplier `μ_c = −1 − (T resFifthK/(2 shiftRe B)) ε⁵ + O(ε⁶)` (`T = 2π/ω`;
`ModalFifthOrder.physical_resolvent_fifth_order`, `JordanStableBlock.spectralRadius_expS_jordan`,
`core_fifth_jordan`). -/
@[tmio T, powerlib_foundation] theorem physical_jordan_fifth_order {X : Type*} [Fintype X]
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
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0)
    (hk4 : resFourthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
      (stab W V (coreP A)) (stab W V (coreP (A.map star))) = 0) :
    (0 < resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (resFifthK (ω / 2) (jordanRes (ω / 2) lam N q) (stab W V (coreC 0 0 B))
        (stab W V (coreP A)) (stab W V (coreP (A.map star))) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ • (1 : Matrix X X ℝ) -
        Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).det = 0 ∧
      |μ - (-1 - 2 * Real.pi / ω * resFifthK (ω / 2) (jordanRes (ω / 2) lam N q)
          (stab W V (coreC 0 0 B)) (stab W V (coreP A)) (stab W V (coreP (A.map star))) /
          (2 * shiftRe B) * ε ^ 5)| ≤ K * ε ^ 6 := by
  have hρ := spectralRadius_expS_jordan hWV hAs hlam hc hN (T := 2 * Real.pi / ω) (by positivity)
  have hl : ∀ i, (lam i).re ≠ 0 := fun i => (hlam i).ne
  have hJ := core_jordan 0 0 ω hWV hAs hl hc hN A B
  have hk' : resThirdK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← (core_resolvent_form 0 0 ω As A B).2, hJ.2.1]
    exact hk
  have hk4' : resFourthK (ω / 2) (resolvents (ω / 2) As) (coreC 0 0 B) (coreP A)
      (coreP (A.map star)) = 0 := by
    rw [← core_fourth_resolvent_form 0 0 ω As A B, hJ.2.2]
    exact hk4
  have h := physical_resolvent_fifth_order hω hPQ hQP As hA0 A0' A1 hA hB hρ hs hb hm hk' hk4'
  rwa [← core_fifth_resolvent_form 0 0 ω As A B, core_fifth_jordan 0 0 ω hWV hAs hl hc hN A B] at h

end powerlib.ParametricResonance.JordanFifthOrder
