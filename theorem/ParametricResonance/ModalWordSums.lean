import theorem.ParametricResonance.ModalSixthModes

/-! # Path words of every length as sums over the modes, and the modal solve

`ModalFifthModes.pathW_modalRes_RKRKRKR`, … and `JordanFifthOrder.pathW_jordanRes_RKRKRKR`, …
write the path words of the fifth-order coefficients, through at most four diagonal or Jordan
resolvents, as finite sums over the modes, one lemma per word shape. At sixth order the words of
`a₆`, `b₆` pass through up to five resolvents (sixteen shapes with five resolvents), and from the
sixth order on the coefficients are computed with the solve `ModalSixthOrder.solveR` rather than
written out as words (`ModalSixthOrder`, `ModalSixthModes`). This file gives the sums for words
of every length and shape at once, and the solve at diagonal and Jordan resolvents.

* `runWord`: the word `R(m₀)^{r₀} K₀ R(m₁)^{r₁} K₁ ⋯ K_{k−1} R(m_k)^{r_k}` of `k + 1` runs of
  equal resolvents separated by stable–stable blocks (definition).
* `pathW_modalRes_runWord`: through diagonal resolvents `modalRes ν λ`, for every `k`, modes
  `mₗ`, run lengths `rₗ` (`rₗ = 0` allowed) and blocks `Kₗ`,
  `u R(m₀)^{r₀} K₀ ⋯ R(m_k)^{r_k} w = ∑_{i₀ … i_k} u_{i₀} K₀_{i₀i₁} ⋯ K_{k−1, i_{k−1}i_k} w_{i_k} /
  ∏ₗ (jmₗν − λ_{iₗ})^{rₗ}`. The fifth-order lemmas are the cases `k ≤ 3`; the five-resolvent
  words of the sixth order are the cases `∑ rₗ = 5`.
* `foldr_jordanRes_runWord`, `pathW_jordanRes_runWord`: words of single Jordan resolvents
  `jordanRes ν λ N q` (runs of length one; a run `R(m)^r` is the word with `K = 1` between equal
  modes): each resolvent `∑_{a<q} N^a diag((jmν − λ)⁻¹)^{a+1}` contributes a run of length
  `a + 1` of diagonal resolvents after `N^a`, so
  `u R(m₀) K₀ ⋯ R(m_k) w = ∑_{a₀ … a_k < q} ∑_{i₀ … i_k} (u N^{a₀})_{i₀} (K₀N^{a₁})_{i₀i₁} ⋯
  w_{i_k}/∏ₗ (jmₗν − λ_{iₗ})^{aₗ+1}`. No commutation of `N` with `diag(λ)` is needed.
* `solveR_modalRes`, `solveR_jordanRes`: the solve of the recursion at diagonal resolvents divides
  the stable part mode by mode, `yᵢ ↦ yᵢ/(jmν − λᵢ)`; at Jordan resolvents
  `yᵢ ↦ ∑_{a<q} ∑ⱼ (N^a)ᵢⱼ yⱼ/(jmν − λⱼ)^{a+1}`. With `ModalSixthModes.coeffs6_modal`,
  `ModalSixthModes.coeffs6_jordan` this writes `c₅(m)`, `a₆`, `b₆` and `resSixthK` of a
  diagonalizable or Jordan stable block as nested finite sums over the modes.

Scope.
* Generic mathematics: words of complex `Y × Y` matrices (`Y` finite), any `ν`, any `λ`
  (Lean's inverse at a pole `jmν = λᵢ`); no hypothesis on `N` for the Jordan sums.
* The sixth-order coefficients `a₆`, `b₆` written out monomial by monomial (2.6–2.9 · 10⁴
  monomials, for real data) are `ModalSixthExpanded.resA6_expanded`, `resB6_expanded`; over the
  modes they are the nested sums obtained from `solveR_modalRes`, `solveR_jordanRes` and
  `pathW_modalRes_runWord`.
* Generic mathematics; no model family.

Source: the wave-14 question of this library (the sixth-order words as sums over the modes, left
open in `theorem/ParametricResonance/ModalSixthModes.lean`, Scope);
`ModalFourthOrder.pathW`, `ModalThirdOrder.modalRes`, `JordanStableBlock.jordanRes`,
`JordanStableBlock.jordanRes_apply`, `ModalSixthOrder.solveR`
(`theorem/ParametricResonance/ModalFourthOrder.lean`,
`theorem/ParametricResonance/ModalThirdOrder.lean`,
`theorem/ParametricResonance/JordanStableBlock.lean`,
`theorem/ParametricResonance/ModalSixthOrder.lean`); the resolvent of a Jordan block (Kato,
*Perturbation Theory for Linear Operators*, Ch. I §5.3).

Results.
* `runWord` — a word of runs of equal resolvents (definition).
* `pathW_modalRes_runWord` — every word through diagonal resolvents as a sum over the modes.
* `foldr_jordanRes_runWord`, `pathW_jordanRes_runWord` — every word of Jordan resolvents.
* `solveR_modalRes`, `solveR_jordanRes` — the solve at diagonal and Jordan resolvents.

Corrections.
None: an extension (the word lemmas of `ModalFifthModes` and `JordanFifthOrder` to every length).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModalWordSums

open Matrix Complex Finset
open ModalThirdOrder (modalRes)
open ModalFourthOrder (pathW)
open JordanStableBlock (jordanRes jordanRes_apply)
open ModalSixthOrder (solveR)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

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
∏ₗ (jmₗν − λ_{iₗ})^{rₗ}` (`rₗ = 0` allowed). `ModalFifthModes.pathW_modalRes_RKRKRKR`, … are the
cases `k ≤ 3`; the sixth-order words are the cases `∑ rₗ ≤ 5`. -/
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

/-- **The solve at diagonal resolvents**: `solveR ν (modalRes ν λ) m v` keeps the critical
solve and divides the stable part mode by mode, `yᵢ ↦ yᵢ/(jmν − λᵢ)`. -/
@[tmio T, powerlib_foundation] theorem solveR_modalRes (ν : ℝ) (lam : Y → ℂ) (m : ℤ)
    (v : Fin 2 ⊕ Y → ℂ) :
    solveR ν (modalRes ν lam) m v =
      Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
        v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))]
        (fun i => v (Sum.inr i) / (I * (m : ℂ) * (ν : ℂ) - lam i)) := by
  rw [solveR]
  congr 1
  funext i
  rw [modalRes, mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- **The solve at Jordan resolvents**: `solveR ν (jordanRes ν λ N q) m v` keeps the critical
solve, and its stable part is `yᵢ ↦ ∑_{a<q} ∑ⱼ (N^a)ᵢⱼ yⱼ/(jmν − λⱼ)^{a+1}`. -/
@[tmio T, powerlib_foundation] theorem solveR_jordanRes (ν : ℝ) (lam : Y → ℂ) (N : Matrix Y Y ℂ)
    (q : ℕ) (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) :
    solveR ν (jordanRes ν lam N q) m v =
      Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
        v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))]
        (fun i => ∑ a ∈ Finset.range q, ∑ j, (N ^ a) i j * v (Sum.inr j) /
          (I * (m : ℂ) * (ν : ℂ) - lam j) ^ (a + 1)) := by
  rw [solveR]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, jordanRes_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end powerlib.ParametricResonance.ModalWordSums
