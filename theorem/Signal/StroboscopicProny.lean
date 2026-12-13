import theorem.Signal.Prony
import dependencies.LeanForControl

/-! # Prony's method on the outputs of a discrete linear system

The output `y_k = c Mᵏ x₀` of a discrete linear system `x_{k+1} = M x_k`, `y = c x` (in the
application: the stroboscopic samples of a free solution of a periodic linear system, `M` its
monodromy matrix) is a linear recurrence whose characteristic roots are eigenvalues of `M`, and
Prony's method of `theorem/Signal/Prony.lean` reads them off exactly: the `p × p` Hankel matrix
of the record factors as `H = O K` (observability rows `c Mᵏ` times Krylov columns `Mʲ x₀`), so
the order-`n` Hankel system is uniquely solvable exactly when `(M, c)` is observable and
`(M, x₀)` controllable (`x₀` cyclic), and then its solution is the characteristic polynomial of
`M`: all eigenvalues, with their algebraic multiplicities, Jordan blocks included. For a
diagonalizable `M = V diag(μ) W` the record is the exponential sum `Σ_i (c vᵢ)(wᵢ x₀) μᵢᵏ`: Prony
returns exactly the eigenvalues that are both excited (`wᵢ x₀ ≠ 0`) and observed (`c vᵢ ≠ 0`),
and the others do not enter the record at all. Finally a record with `s_{k+N} = μ s_k` (the
samples of a Floquet mode taken `N` times per period) is the exponential sum over the `N` roots
`r ωʲ` of `X^N − μ` (`ω = e^{2πi/N}`), with discrete-Fourier amplitudes.

Scope.
* Complex sequences, complex `n × n` matrices `M`, row `c` and initial state `x₀`
  (`Fin n → ℂ`); real systems enter through their complexification. Observability and
  controllability are LeanForControl's predicates `LinearSystems.IsObservable` and
  `LinearSystems.IsControllable` of the single-output pair `(M, c)` (one-row matrix
  `replicateRow (Fin 1) c`) and of the single-input pair `(M, x₀)` (one-column matrix
  `replicateCol (Fin 1) x₀`).
* Prony's method is the exact algebra of `theorem/Signal/Prony.lean` (`hankel`, `monicOfCoeffs`,
  `expSum`, `pronyPoly`): the `p × p` Hankel system `Σ_{j<p} a_j y_{k+j} = −y_{k+p}`, `k < p`,
  built from `y_0, …, y_{2p−1}`, and the roots of `X^p + Σ_{j<p} a_j X^j`. No noise, no model
  order selection: the order `p` is the number of excited and observed modes (or `n`).
* No model family; generic linear algebra.

Source: R. de Prony (1795); J. F. Hauer, C. J. Demeure, L. L. Scharf, "Initial results in Prony
analysis of power system response signals", IEEE Trans. Power Syst. 5 (1990); IEEE PES TR-110
"Forced Oscillations in Power Systems" (2023) §3.3 (Prony's method on ringdowns); B. L. Ho,
R. E. Kalman, "Effective construction of linear state-variable models from input/output
functions" (1966) (Hankel matrix = observability × controllability); Kalman's rank conditions
(LeanForControl `LinearSystems.IsObservable`, `LinearSystems.IsControllable`).

Results.
* `powerOutput`, `obsRows`, `krylovCols` — `y_k = c Mᵏ x₀`, the rows `c Mᵏ` and the columns
  `Mʲ x₀`.
* `prediction_of_aeval`, `charpoly_prediction` — a polynomial `q` with `q(M) x₀ = 0` annihilates the
  record, `Σ_j q_j y_{k+j} = 0`; in particular the characteristic polynomial does (Cayley–Hamilton):
  the record is a linear recurrence whose characteristic roots are eigenvalues of `M`.
* `hankel_powerOutput` — `H_p(y) = O_p K_p` for every order `p`.
* `isObservable_iff_det_obsRows`, `isControllable_iff_det_krylovCols`,
  `det_hankel_ne_zero_iff` — the order-`n` Hankel matrix is nonsingular exactly when `(M, c)` is
  observable and `(M, x₀)` controllable; `isObservable_map_iff`, `isControllable_map_iff` — both
  conditions are unchanged by a field embedding (a real pair and its complexification).
* `monicOfCoeffs_coeff`, `hankelSystem_iff_charpoly`, `prony_charpoly` — then the Hankel system
  has the unique solution `a_j = χ_M.coeff j`, the Prony polynomial is the characteristic
  polynomial `χ_M`, and its roots are exactly the eigenvalues of `M` (with algebraic
  multiplicity).
* `expSum_annihilator` — every mode of an exponential sum (distinct modes, nonzero amplitudes)
  obeying an `N`-step recurrence `Σ_j P_j s_{k+Nj} = 0` satisfies `P(zᴺ) = 0`.
* `modalAmp`, `powerOutput_modal`, `charpoly_modal` — for `M = V diag(μ) W`, `W V = 1`: the record
  is `Σ_i (c V)_i (W x₀)_i μ_iᵏ` and `χ_M = ∏_i (X − μ_i)`.
* `expSum_restrict`, `prony_modal` — terms of zero amplitude drop out of an exponential sum; if
  `e` enumerates the modes with nonzero amplitude (excited and observed) and their eigenvalues
  are distinct, the order-`p` Prony polynomial is `∏_j (X − μ_{e j})`, its roots are these
  eigenvalues, and it divides `χ_M`.
* `powerOutput_modal_update`, `invisible_modes` — a mode with zero amplitude is invisible: changing
  its eigenvalue does not change the record; explicit two-state counterexamples (an unexcited and
  an unobserved mode, either eigenvalue arbitrary, singular order-2 Hankel matrix).
* `aliasMode`, `aliasAmp`, `aliasMode_pow`, `aliasMode_injective`, `expSum_alias`, `prony_alias`
  — a record with `s_{k+N} = r^N s_k` (`r ≠ 0`) is `Σ_{j<N} b_j (r ωʲ)ᵏ` with the discrete Fourier
  amplitudes `b_j = (1/N) Σ_{m<N} s_m (r ωʲ)^{−m}`; the `N` modes are distinct and all satisfy
  `νᴺ = rᴺ`, so the Prony polynomial of the excited ones divides `Xᴺ − rᴺ`.
-/

noncomputable section
namespace powerlib.Signal.StroboscopicProny
open Polynomial Matrix Finset Complex
open powerlib.Signal.Prony

variable {n p : ℕ}

/-! ## The output record and its recurrence -/

/-- The output `y_k = c Mᵏ x₀` of `x_{k+1} = M x_k`, `y = c x`, `x(0) = x₀`. -/
def powerOutput {R : Type*} [CommRing R] (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) (k : ℕ) : R :=
  c ⬝ᵥ (M ^ k *ᵥ x₀)

/-- The `p × n` observability rows `c Mᵏ`, `k < p`. -/
def obsRows {R : Type*} [CommRing R] (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin p) (Fin n) R :=
  of fun k i => (c ᵥ* M ^ (k : ℕ)) i

/-- The `n × p` Krylov columns `Mʲ x₀`, `j < p`. -/
def krylovCols {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) :
    Matrix (Fin n) (Fin p) R :=
  of fun i j => (M ^ (j : ℕ) *ᵥ x₀) i

/-- **Linear prediction from an annihilating polynomial.** If `q(M) x₀ = 0`, then
`Σ_{j ≤ deg q} q_j y_{k+j} = 0` for every `k`. -/
@[tmio T, powerlib_foundation] theorem prediction_of_aeval {R : Type*} [CommRing R]
    (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) {q : R[X]}
    (hq : aeval M q *ᵥ x₀ = 0) (k : ℕ) :
    ∑ j ∈ range (q.natDegree + 1), q.coeff j * powerOutput c M x₀ (k + j) = 0 := by
  have h : M ^ k * aeval M q = ∑ j ∈ range (q.natDegree + 1), q.coeff j • M ^ (k + j) := by
    rw [aeval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have h2 : c ⬝ᵥ ((M ^ k * aeval M q) *ᵥ x₀) = 0 := by
    rw [← mulVec_mulVec, hq, mulVec_zero, dotProduct_zero]
  rw [h, sum_mulVec, dotProduct_sum] at h2
  rw [← h2]
  refine sum_congr rfl fun j _ => ?_
  rw [powerOutput, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Cayley–Hamilton.** The characteristic polynomial annihilates the record:
`Σ_{j ≤ n} χ_j y_{k+j} = 0`. -/
@[tmio T, powerlib_foundation] theorem charpoly_prediction {R : Type*} [CommRing R] [Nontrivial R]
    (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) (k : ℕ) :
    ∑ j ∈ range (n + 1), M.charpoly.coeff j * powerOutput c M x₀ (k + j) = 0 := by
  have h := prediction_of_aeval c M x₀ (q := M.charpoly)
    (by rw [aeval_self_charpoly, zero_mulVec]) k
  rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at h

/-! ## The Hankel matrix: observability times controllability -/

/-- **Ho–Kalman factorization.** The `p × p` Hankel matrix of the record is
`H_{kj} = (c Mᵏ)(Mʲ x₀)`: `H = O K`. -/
@[tmio T, powerlib_foundation] theorem hankel_powerOutput (c : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (x₀ : Fin n → ℂ) :
    hankel (p := p) (powerOutput c M x₀) = obsRows c M * krylovCols M x₀ := by
  ext k j
  simp only [hankel, of_apply, powerOutput, obsRows, krylovCols, mul_apply]
  rw [pow_add, ← mulVec_mulVec, dotProduct_mulVec]
  rfl

/-- The square observability matrix is nonsingular exactly when `(M, c)` is observable. -/
@[tmio T, powerlib_foundation] theorem isObservable_iff_det_obsRows {K : Type*} [Field K]
    (c : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    LinearSystems.IsObservable M (replicateRow (Fin 1) c) ↔ (obsRows (p := n) c M).det ≠ 0 := by
  have key : ∀ x : Fin n → K, (∀ k : Fin n, (replicateRow (Fin 1) c * M ^ (k : ℕ)) *ᵥ x = 0) ↔
      obsRows (p := n) c M *ᵥ x = 0 := by
    intro x
    constructor
    · intro h
      funext k
      have hk := congrFun (h k) 0
      simp only [mulVec, dotProduct, mul_apply, replicateRow_apply, Pi.zero_apply] at hk
      simp only [mulVec, dotProduct, obsRows, of_apply, vecMul, Pi.zero_apply]
      rw [← hk]
    · intro h k
      funext r
      have hk := congrFun h k
      simp only [mulVec, dotProduct, obsRows, of_apply, vecMul, Pi.zero_apply] at hk
      simp only [mulVec, dotProduct, mul_apply, replicateRow_apply, Pi.zero_apply]
      rw [← hk]
  rw [LinearSystems.IsObservable, Ne, ← exists_mulVec_eq_zero_iff]
  simp only [key, not_exists, not_and]
  exact ⟨fun h v hv h0 => hv (h v h0), fun h v h0 => by_contra fun hv => h v hv h0⟩

/-- The square Krylov matrix is nonsingular exactly when `(M, x₀)` is controllable (`x₀` is a
cyclic vector of `M`). -/
@[tmio T, powerlib_foundation] theorem isControllable_iff_det_krylovCols {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (x₀ : Fin n → K) :
    LinearSystems.IsControllable M (replicateCol (Fin 1) x₀) ↔
      (krylovCols (p := n) M x₀).det ≠ 0 := by
  have key : ∀ u : Fin n → Fin 1 → K,
      ∑ k : Fin n, (M ^ (k : ℕ) * replicateCol (Fin 1) x₀) *ᵥ u k =
        krylovCols (p := n) M x₀ *ᵥ fun k => u k 0 := by
    intro u
    funext i
    simp only [mulVec, dotProduct, mul_apply, replicateCol_apply, krylovCols, of_apply,
      Finset.sum_apply, Fin.sum_univ_one]
  constructor
  · intro h
    -- a right inverse from the surjectivity of `K *ᵥ ·`
    choose u hu using fun j : Fin n => h (Pi.single j 1)
    refine det_ne_zero_of_right_inverse (B := of fun k j => u j k 0) ?_
    ext i j
    have hj := congrFun (hu j) i
    rw [key] at hj
    simp only [mulVec, dotProduct] at hj
    rw [mul_apply, one_apply]
    simp only [of_apply]
    rw [← hj, Pi.single_apply]
  · intro h x
    refine ⟨fun k _ => ((krylovCols (p := n) M x₀)⁻¹ *ᵥ x) k, ?_⟩
    rw [key, mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit h), one_mulVec]

/-- **When Prony's method of full order is well posed.** The order-`n` Hankel matrix of
`y_k = c Mᵏ x₀` is nonsingular exactly when `(M, c)` is observable and `(M, x₀)` is
controllable. -/
@[tmio T, powerlib_foundation] theorem det_hankel_ne_zero_iff (c : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (x₀ : Fin n → ℂ) :
    (hankel (p := n) (powerOutput c M x₀)).det ≠ 0 ↔
      LinearSystems.IsObservable M (replicateRow (Fin 1) c) ∧
        LinearSystems.IsControllable M (replicateCol (Fin 1) x₀) := by
  rw [hankel_powerOutput, det_mul, isObservable_iff_det_obsRows,
    isControllable_iff_det_krylovCols, mul_ne_zero_iff]

/-- Observability of a single-output pair is preserved and reflected by a field embedding, e.g.
the complexification of a real pair. -/
@[tmio T, powerlib_foundation] theorem isObservable_map_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (c : Fin n → K) (M : Matrix (Fin n) (Fin n) K) :
    LinearSystems.IsObservable (M.map f) (replicateRow (Fin 1) (f ∘ c)) ↔
      LinearSystems.IsObservable M (replicateRow (Fin 1) c) := by
  have h : obsRows (p := n) (f ∘ c) (M.map f) = (obsRows (p := n) c M).map f := by
    ext k i
    simp only [obsRows, of_apply, map_apply, RingHom.map_vecMul, ← Matrix.map_pow]
  rw [isObservable_iff_det_obsRows, isObservable_iff_det_obsRows, h, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, _root_.map_ne_zero]

/-- Controllability of a single-input pair is preserved and reflected by a field embedding. -/
@[tmio T, powerlib_foundation] theorem isControllable_map_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) (x₀ : Fin n → K) :
    LinearSystems.IsControllable (M.map f) (replicateCol (Fin 1) (f ∘ x₀)) ↔
      LinearSystems.IsControllable M (replicateCol (Fin 1) x₀) := by
  have h : krylovCols (p := n) (M.map f) (f ∘ x₀) = (krylovCols (p := n) M x₀).map f := by
    ext i j
    simp only [krylovCols, of_apply, map_apply, RingHom.map_mulVec, ← Matrix.map_pow]
  rw [isControllable_iff_det_krylovCols, isControllable_iff_det_krylovCols, h,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]

/-! ## Recovery of all eigenvalues -/

/-- `X^n + Σ_{j<n} p_j X^j = p` for a monic `p` of degree `n`. -/
@[tmio T, powerlib_foundation] theorem monicOfCoeffs_coeff {q : ℂ[X]} (hq : q.Monic)
    (hdeg : q.natDegree = n) : monicOfCoeffs (fun j : Fin n => q.coeff j) = q := by
  conv_rhs => rw [hq.as_sum, hdeg]
  rw [monicOfCoeffs, Fin.sum_univ_eq_sum_range (fun j => C (q.coeff j) * X ^ j)]

/-- **The Hankel system of an observable and controllable record.** Its unique solution is the
vector of the lower coefficients of the characteristic polynomial. -/
@[tmio T, powerlib_foundation] theorem hankelSystem_iff_charpoly {c : Fin n → ℂ}
    {M : Matrix (Fin n) (Fin n) ℂ} {x₀ : Fin n → ℂ}
    (hobs : LinearSystems.IsObservable M (replicateRow (Fin 1) c))
    (hctrl : LinearSystems.IsControllable M (replicateCol (Fin 1) x₀)) (a : Fin n → ℂ) :
    (∀ k : Fin n, ∑ j : Fin n, a j * powerOutput c M x₀ (k + j) =
        -powerOutput c M x₀ (k + n)) ↔ ∀ j : Fin n, a j = M.charpoly.coeff j := by
  set y := powerOutput c M x₀
  have hlead : M.charpoly.coeff n = 1 := by
    have := (charpoly_monic M).coeff_natDegree
    rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hq : ∀ k : Fin n, ∑ j : Fin n, M.charpoly.coeff j * y (k + j) = -y (k + n) := by
    intro k
    have h := charpoly_prediction c M x₀ k
    rw [sum_range_succ, hlead, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun j => M.charpoly.coeff j * y (k + j))] at h
    linear_combination h
  have hdet := (det_hankel_ne_zero_iff c M x₀).mpr ⟨hobs, hctrl⟩
  constructor
  · intro ha
    have h0 : hankel (p := n) y *ᵥ (fun j => a j - M.charpoly.coeff j) = 0 := by
      funext k
      simp only [mulVec, dotProduct, hankel, of_apply, Pi.zero_apply, mul_sub, sum_sub_distrib]
      have e1 := ha k
      have e2 := hq k
      simp only [mul_comm (y _)] at e1 e2 ⊢
      rw [e1, e2, sub_self]
    have := eq_zero_of_mulVec_eq_zero hdet h0
    intro j
    exact sub_eq_zero.mp (congrFun this j)
  · intro ha k
    simp only [ha]
    exact hq k

/-- **Prony's method recovers every eigenvalue.** If `(M, c)` is observable and `(M, x₀)`
controllable, every solution `a` of the order-`n` Hankel system of `y_k = c Mᵏ x₀` gives the
characteristic polynomial, `X^n + Σ_{j<n} a_j X^j = χ_M`; its roots are exactly the eigenvalues
of `M`, each with its algebraic multiplicity. -/
@[tmio T, powerlib_foundation] theorem prony_charpoly {c : Fin n → ℂ}
    {M : Matrix (Fin n) (Fin n) ℂ} {x₀ : Fin n → ℂ}
    (hobs : LinearSystems.IsObservable M (replicateRow (Fin 1) c))
    (hctrl : LinearSystems.IsControllable M (replicateCol (Fin 1) x₀)) {a : Fin n → ℂ}
    (ha : ∀ k : Fin n, ∑ j : Fin n, a j * powerOutput c M x₀ (k + j) =
      -powerOutput c M x₀ (k + n)) :
    monicOfCoeffs a = M.charpoly ∧ ∀ w, w ∈ (monicOfCoeffs a).roots ↔ w ∈ spectrum ℂ M := by
  have hcoef := (hankelSystem_iff_charpoly hobs hctrl a).mp ha
  have hpoly : monicOfCoeffs a = M.charpoly := by
    rw [show a = fun j : Fin n => M.charpoly.coeff j from funext hcoef]
    exact monicOfCoeffs_coeff (charpoly_monic M)
      (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  refine ⟨hpoly, fun w => ?_⟩
  rw [hpoly, mem_roots (charpoly_monic M).ne_zero, mem_spectrum_iff_isRoot_charpoly]

/-- **Annihilators of an exponential sum.** If a sum of distinct modes `z_i` with nonzero
amplitudes obeys the `N`-step recurrence `Σ_{j<d} P_j s_{k+Nj} = 0` of a polynomial `P`
(`deg P < d`) for every `k`, then every mode is an `N`-th root of a root of `P`:
`P(z_iᴺ) = 0` (`N = 1`: every mode is a root of every annihilating polynomial). -/
@[tmio T, powerlib_foundation] theorem expSum_annihilator {b z : Fin p → ℂ}
    (hz : Function.Injective z) (hb : ∀ i, b i ≠ 0) {P : ℂ[X]} {N d : ℕ} (hd : P.natDegree < d)
    (hP : ∀ k, ∑ j ∈ range d, P.coeff j * expSum b z (k + N * j) = 0) (i : Fin p) :
    P.eval (z i ^ N) = 0 := by
  have key : ∀ k, expSum (fun i => b i * P.eval (z i ^ N)) z k = 0 := by
    intro k
    rw [← hP k]
    simp only [expSum, eval_eq_sum_range' hd, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring
  have h0 := amplitudes_unique hz (c' := 0) (c := fun i => b i * P.eval (z i ^ N))
    (fun k => by simp only [Pi.zero_apply, zero_mul, sum_const_zero]; exact (key k).symm)
  have hi := congrFun h0 i
  simp only [Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (hb i)

/-! ## Diagonalizable systems: excited and observed modes -/

/-- The amplitude `(c vᵢ)(wᵢ x₀)` of mode `i` in the record of `M = V diag(μ) W`: zero exactly
when the mode is not observed (`c vᵢ = 0`) or not excited (`wᵢ x₀ = 0`). -/
def modalAmp (c : Fin n → ℂ) (V W : Matrix (Fin n) (Fin n) ℂ) (x₀ : Fin n → ℂ) (i : Fin n) : ℂ :=
  (c ᵥ* V) i * (W *ᵥ x₀) i

/-- **Modal form of the record.** For `M = V diag(μ) W` with `W V = 1`,
`y_k = Σ_i (c V)_i (W x₀)_i μ_iᵏ`. -/
@[tmio T, powerlib_foundation] theorem powerOutput_modal {c x₀ μ : Fin n → ℂ}
    {V W : Matrix (Fin n) (Fin n) ℂ} (hWV : W * V = 1) :
    powerOutput c (V * diagonal μ * W) x₀ = expSum (modalAmp c V W x₀) μ := by
  have hVW : V * W = 1 := mul_eq_one_comm.mp hWV
  have hpow : ∀ k : ℕ, (V * diagonal μ * W) ^ k = V * diagonal (μ ^ k) * W := by
    intro k
    induction k with
    | zero => simp [hVW]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, show diagonal (μ ^ k * μ) = diagonal (μ ^ k) * diagonal μ by
        rw [diagonal_mul_diagonal]; rfl]
      calc V * diagonal (μ ^ k) * W * (V * diagonal μ * W)
          = V * diagonal (μ ^ k) * (W * V) * diagonal μ * W := by
            simp only [Matrix.mul_assoc]
        _ = V * (diagonal (μ ^ k) * diagonal μ) * W := by
            rw [hWV, Matrix.mul_one, Matrix.mul_assoc V]
  funext k
  rw [powerOutput, hpow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, expSum, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [modalAmp, mulVec_diagonal, Pi.pow_apply]
  ring

/-- The characteristic polynomial of `V diag(μ) W` (`W V = 1`) is `∏_i (X − μ_i)`. -/
@[tmio T, powerlib_foundation] theorem charpoly_modal {μ : Fin n → ℂ}
    {V W : Matrix (Fin n) (Fin n) ℂ} (hWV : W * V = 1) :
    (V * diagonal μ * W).charpoly = pronyPoly μ := by
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hWV, Matrix.mul_one,
    charpoly_diagonal, pronyPoly]

/-- Terms of zero amplitude can be dropped: if the amplitudes vanish off the range of an injective
`e : Fin p → Fin n`, the sum is the `p`-term sum over `e`. -/
@[tmio T, powerlib_foundation] theorem expSum_restrict {b z : Fin n → ℂ} {e : Fin p → Fin n}
    (he : Function.Injective e) (hb : ∀ i ∉ Set.range e, b i = 0) :
    expSum b z = expSum (b ∘ e) (z ∘ e) := by
  funext k
  simp only [expSum]
  exact (Fintype.sum_of_injective e he _ _ (fun i hi => by rw [hb i hi, zero_mul])
    fun j => rfl).symm

/-- **Prony's method recovers exactly the excited and observed modes.** Let `M = V diag(μ) W`
(`W V = 1`), and let `e : Fin p → Fin n` enumerate the modes of nonzero amplitude
`(c vᵢ)(wᵢ x₀)`, with distinct eigenvalues `μ_{e j}`. Every solution `a` of the order-`p` Hankel
system of `y_k = c Mᵏ x₀` gives the polynomial `∏_j (X − μ_{e j})`: its roots are exactly the
excited and observed eigenvalues, and it divides the characteristic polynomial of `M`. -/
@[tmio T, powerlib_foundation] theorem prony_modal {c x₀ μ : Fin n → ℂ}
    {V W : Matrix (Fin n) (Fin n) ℂ} (hWV : W * V = 1) {e : Fin p → Fin n}
    (he : Function.Injective e) (hsupp : ∀ i, modalAmp c V W x₀ i ≠ 0 ↔ i ∈ Set.range e)
    (hμ : Function.Injective (μ ∘ e)) {a : Fin p → ℂ}
    (ha : ∀ k : Fin p, ∑ j : Fin p, a j * powerOutput c (V * diagonal μ * W) x₀ (k + j) =
      -powerOutput c (V * diagonal μ * W) x₀ (k + p)) :
    monicOfCoeffs a = pronyPoly (μ ∘ e) ∧
      (monicOfCoeffs a).roots = Multiset.map (μ ∘ e) univ.val ∧
        monicOfCoeffs a ∣ (V * diagonal μ * W).charpoly := by
  have hrec : powerOutput c (V * diagonal μ * W) x₀ = expSum (modalAmp c V W x₀ ∘ e) (μ ∘ e) := by
    rw [powerOutput_modal hWV]
    exact expSum_restrict he fun i hi => not_not.mp fun h => hi ((hsupp i).mp h)
  have hc : ∀ j, (modalAmp c V W x₀ ∘ e) j ≠ 0 := fun j => (hsupp (e j)).mpr ⟨j, rfl⟩
  rw [hrec] at ha
  obtain ⟨h1, h2⟩ := prony_modes hμ hc ha
  refine ⟨h1, h2, ?_⟩
  have himg : ∏ j, (X - C ((μ ∘ e) j)) = ∏ i ∈ univ.image e, (X - C (μ i)) := by
    rw [prod_image fun x _ y _ h => he h]
    rfl
  rw [h1, charpoly_modal hWV, pronyPoly, pronyPoly, himg]
  exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)

/-- **Invisible modes.** A mode of zero amplitude (not excited or not observed) does not enter
the record: replacing its eigenvalue by any `ν` leaves every sample unchanged, so no method
working on the record can detect it. -/
@[tmio T, powerlib_foundation] theorem powerOutput_modal_update {c x₀ μ : Fin n → ℂ}
    {V W : Matrix (Fin n) (Fin n) ℂ} (hWV : W * V = 1) {i : Fin n}
    (hi : modalAmp c V W x₀ i = 0) (ν : ℂ) :
    powerOutput c (V * diagonal (Function.update μ i ν) * W) x₀ =
      powerOutput c (V * diagonal μ * W) x₀ := by
  rw [powerOutput_modal hWV, powerOutput_modal hWV]
  funext k
  simp only [expSum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [hi, zero_mul, zero_mul]
  · rw [Function.update_of_ne hj]

/-- **Counterexamples: unexcited and unobserved multipliers.** For `M = diag(μ₁, μ₂)` the
initial state `(1, 0)` does not excite `μ₂` (with the output `(1, 1)`), and the output `(1, 0)`
does not observe it (from the state `(1, 1)`). In both cases the record is `μ₁ᵏ` whatever `μ₂`
is — inside or outside the unit circle —, the pair is not controllable, resp. not observable, and
the order-2 Hankel matrix is singular. -/
@[tmio T, powerlib_foundation] theorem invisible_modes (μ₁ μ₂ : ℂ) :
    (powerOutput ![1, 1] (diagonal ![μ₁, μ₂]) ![1, 0] = (fun k => μ₁ ^ k) ∧
      ¬ LinearSystems.IsControllable (diagonal ![μ₁, μ₂]) (replicateCol (Fin 1) ![1, 0]) ∧
      (hankel (p := 2) (powerOutput ![1, 1] (diagonal ![μ₁, μ₂]) ![1, 0])).det = 0) ∧
    (powerOutput ![1, 0] (diagonal ![μ₁, μ₂]) ![1, 1] = (fun k => μ₁ ^ k) ∧
      ¬ LinearSystems.IsObservable (diagonal ![μ₁, μ₂]) (replicateRow (Fin 1) ![1, 0]) ∧
      (hankel (p := 2) (powerOutput ![1, 0] (diagonal ![μ₁, μ₂]) ![1, 1])).det = 0) := by
  have r1 : powerOutput ![1, 1] (diagonal ![μ₁, μ₂]) ![1, 0] = fun k => μ₁ ^ k := by
    funext k
    simp [powerOutput, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have r2 : powerOutput ![1, 0] (diagonal ![μ₁, μ₂]) ![1, 1] = fun k => μ₁ ^ k := by
    funext k
    simp [powerOutput, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have hdet : (hankel (p := 2) (fun k : ℕ => μ₁ ^ k)).det = 0 := by
    rw [det_fin_two]
    simp only [hankel, of_apply]
    norm_num
    ring
  refine ⟨⟨r1, ?_, by rw [r1, hdet]⟩, ⟨r2, ?_, by rw [r2, hdet]⟩⟩
  · rw [isControllable_iff_det_krylovCols, not_not, det_fin_two]
    simp [krylovCols, diagonal_pow, mulVec_diagonal]
  · rw [isObservable_iff_det_obsRows, not_not, det_fin_two]
    simp [obsRows, diagonal_pow, vecMul_diagonal]

/-! ## Several samples per period: the aliased roots of a multiplier -/

/-- The `N` aliased modes `r ωʲ`, `ω = e^{2πi/N}`, `j < N`: the roots of `Xᴺ − rᴺ`. -/
def aliasMode (r : ℂ) (N : ℕ) (j : Fin N) : ℂ := r * cexp (2 * Real.pi * I / N) ^ (j : ℕ)

/-- The discrete Fourier amplitudes `b_j = (1/N) Σ_{m<N} s_m (r ωʲ)^{−m}`. -/
def aliasAmp (s : ℕ → ℂ) (r : ℂ) (N : ℕ) (j : Fin N) : ℂ :=
  (1 / N) * ∑ m : Fin N, s m * (aliasMode r N j)⁻¹ ^ (m : ℕ)

/-- Every aliased mode is an `N`-th root of `rᴺ`. -/
@[tmio T, powerlib_foundation] theorem aliasMode_pow (r : ℂ) {N : ℕ} (j : Fin N) :
    aliasMode r N j ^ N = r ^ N := by
  have hω : cexp (2 * Real.pi * I / N) ^ N = 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact (Complex.isPrimitiveRoot_exp N h.ne').pow_eq_one
  rw [aliasMode, mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hω, one_pow, mul_one]

/-- The `N` aliased modes are distinct (`r ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem aliasMode_injective {r : ℂ} (hr : r ≠ 0) (N : ℕ) :
    Function.Injective (aliasMode r N) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; exact i.elim0
  have hω := Complex.isPrimitiveRoot_exp N h.ne'
  simp only [aliasMode] at hij
  exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_left_cancel₀ hr hij))

/-- **Aliasing of a multiplier into `N` exponentials.** A record with `s_{k+N} = rᴺ s_k`
(`N ≥ 1`, `r ≠ 0`) — the samples of a Floquet mode of multiplier `rᴺ` taken `N` times per
period — is the exponential sum `Σ_{j<N} b_j (r ωʲ)ᵏ` with the discrete Fourier amplitudes
`b_j = (1/N) Σ_{m<N} s_m (r ωʲ)^{−m}`. -/
@[tmio T, powerlib_foundation] theorem expSum_alias {N : ℕ} (hN : 0 < N) {r : ℂ} (hr : r ≠ 0)
    {s : ℕ → ℂ} (hs : ∀ k, s (k + N) = r ^ N * s k) :
    s = expSum (aliasAmp s r N) (aliasMode r N) := by
  set ω := cexp (2 * Real.pi * I / N) with hωdef
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  -- the recurrence over whole periods
  have hper : ∀ q m : ℕ, s (m + N * q) = (r ^ N) ^ q * s m := by
    intro q m
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m + N * (q + 1) = (m + N * q) + N by ring, hs, ih, pow_succ]
      ring
  -- the geometric sum of a root of unity
  have hgeom : ∀ z : ℂ, z ^ N = 1 →
      ∑ j : Fin N, z ^ (j : ℕ) = if z = 1 then (N : ℂ) else 0 := by
    intro z hz
    rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
    split_ifs with h1
    · simp [h1]
    · rw [geom_sum_eq h1, hz, sub_self, zero_div]
  funext k
  have hmodes : ∀ (j : Fin N) (m : ℕ), aliasMode r N j ^ k * (aliasMode r N j)⁻¹ ^ m =
      r ^ k * r⁻¹ ^ m * (ω ^ k * ω⁻¹ ^ m) ^ (j : ℕ) := by
    intro j m
    simp only [aliasMode, ← hωdef, mul_inv, mul_pow, inv_pow, ← pow_mul]
    rw [mul_comm (j : ℕ) k, mul_comm (j : ℕ) m]
    ring
  have hz : ∀ m : ℕ, (ω ^ k * ω⁻¹ ^ m) ^ N = 1 := by
    intro m
    simp only [mul_pow, inv_pow, ← pow_mul]
    rw [mul_comm k N, mul_comm m N, pow_mul, pow_mul, hω.pow_eq_one, one_pow, one_pow, inv_one,
      mul_one]
  have hz1 : ∀ m : Fin N, ω ^ k * ω⁻¹ ^ (m : ℕ) = 1 ↔ m = ⟨k % N, Nat.mod_lt k hN⟩ := by
    intro m
    have hk : ω ^ k = ω ^ (k % N) := by
      conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
    rw [hk, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hω0), Fin.ext_iff]
    constructor
    · intro h; exact (hω.pow_inj (Nat.mod_lt k hN) m.isLt h).symm
    · intro h; rw [h]
  set m₀ : Fin N := ⟨k % N, Nat.mod_lt k hN⟩
  have hsum : expSum (aliasAmp s r N) (aliasMode r N) k = (1 / N) * ∑ m : Fin N,
      s m * (r ^ k * r⁻¹ ^ (m : ℕ)) * ∑ j : Fin N, (ω ^ k * ω⁻¹ ^ (m : ℕ)) ^ (j : ℕ) := by
    simp only [expSum, aliasAmp, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
    have := hmodes j m
    linear_combination (1 / (N : ℂ)) * s m * this
  have hinner : ∀ m : Fin N, ∑ j : Fin N, (ω ^ k * ω⁻¹ ^ (m : ℕ)) ^ (j : ℕ) =
      if m₀ = m then (N : ℂ) else 0 := by
    intro m
    rw [hgeom _ (hz m)]
    simp only [hz1 m, eq_comm]
  rw [hsum]
  simp only [hinner, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have hk : r ^ k = r ^ (k % N) * (r ^ N) ^ (k / N) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hsk : s k = (r ^ N) ^ (k / N) * s (k % N) := by
    conv_lhs => rw [← Nat.mod_add_div k N]
    exact hper _ _
  rw [hsk, hk]
  show (r ^ N) ^ (k / N) * s (k % N) =
    1 / N * (s (k % N) * (r ^ (k % N) * (r ^ N) ^ (k / N) * r⁻¹ ^ (k % N)) * N)
  rw [inv_pow]
  field_simp

/-- **What Prony's method returns on `N` samples per period.** For a record with
`s_{k+N} = rᴺ s_k` (`N ≥ 1`, `r ≠ 0`), let `e` enumerate the aliased modes of nonzero amplitude.
Every solution `a` of the order-`p` Hankel system gives `∏_j (X − r ω^{e j})`: its roots are
aliased modes `r ωʲ`, not the multiplier `rᴺ`. Each of them satisfies `νᴺ = rᴺ`, and the
polynomial divides `Xᴺ − rᴺ`: the correct reading groups the roots and raises them to the
`N`-th power. -/
@[tmio T, powerlib_foundation] theorem prony_alias {N : ℕ} (hN : 0 < N) {r : ℂ} (hr : r ≠ 0)
    {s : ℕ → ℂ} (hs : ∀ k, s (k + N) = r ^ N * s k) {e : Fin p → Fin N}
    (he : Function.Injective e) (hsupp : ∀ j, aliasAmp s r N j ≠ 0 ↔ j ∈ Set.range e)
    {a : Fin p → ℂ} (ha : ∀ k : Fin p, ∑ j : Fin p, a j * s (k + j) = -s (k + p)) :
    monicOfCoeffs a = pronyPoly (aliasMode r N ∘ e) ∧
      (∀ w ∈ (monicOfCoeffs a).roots, w ^ N = r ^ N) ∧
        monicOfCoeffs a ∣ X ^ N - C (r ^ N) := by
  have hrec : s = expSum (aliasAmp s r N ∘ e) (aliasMode r N ∘ e) := by
    conv_lhs => rw [expSum_alias hN hr hs]
    exact expSum_restrict he fun i hi => not_not.mp fun h => hi ((hsupp i).mp h)
  have hc : ∀ j, (aliasAmp s r N ∘ e) j ≠ 0 := fun j => (hsupp (e j)).mpr ⟨j, rfl⟩
  have hinj : Function.Injective (aliasMode r N ∘ e) := (aliasMode_injective hr N).comp he
  rw [hrec] at ha
  obtain ⟨h1, h2⟩ := prony_modes hinj hc ha
  have hroots : ∀ w ∈ (monicOfCoeffs a).roots, w ^ N = r ^ N := by
    intro w hw
    rw [h2, Multiset.mem_map] at hw
    obtain ⟨j, -, rfl⟩ := hw
    exact aliasMode_pow r (e j)
  refine ⟨h1, hroots, ?_⟩
  have hne : (X ^ N - C (r ^ N) : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero hN _
  have hprod : monicOfCoeffs a =
      (Multiset.map (fun w => X - C w) (monicOfCoeffs a).roots).prod := by
    rw [h2, h1, Multiset.map_map, pronyPoly, prod_eq_multiset_prod]
    rfl
  rw [hprod, Multiset.prod_X_sub_C_dvd_iff_le_roots hne,
    Multiset.le_iff_subset (by rw [h2]; exact Multiset.Nodup.map hinj univ.nodup)]
  intro w hw
  rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, hroots w hw, sub_self]

end powerlib.Signal.StroboscopicProny
