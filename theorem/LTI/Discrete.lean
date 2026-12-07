import dependencies.Mathlib
import dependencies.LeanForControl
import theorem.Attributes

/-! # Discrete-time autonomous linear time-invariant systems `x (k+1) = Φ x k`

Schur stability of the state matrix and geometric decay of every trajectory of a discrete-time
autonomous linear recursion, and the closed form of an affine recursion.

Scope.
* Time is discrete: `k : ℕ`.  The state is `Fin n → ℝ` in the submitted coordinate order.
* There is no input, no noise, no switching, no delay and no nonlinear remainder; any
  controller or numerical scheme must already be folded into the single real matrix `Φ`.
* Norms: the state norm is the default sup norm on `Fin n → ℝ`.  All norms on a
  finite-dimensional space are equivalent, so exponential decay does not depend on this choice
  (only the constant `C` does).
* Exponential stability (uniform geometric decay of every trajectory) is
  `∃ C > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) →
  ∀ k, ‖x k‖ ≤ C * ρ ^ k * ‖x 0‖`;
  it quantifies real constants, so it is written out in each statement that uses it rather
  than defined (single-semantics rule).
* `SchurStable Φ` is stated through complex eigenpairs of the complexification, exactly like
  `LinearSystems.IsHurwitz`; it is invariant under negation (`schurStable_neg_iff`).
  `schurStable_iff_spectralRadius_lt_one` connects it with the
  Banach-algebra spectral radius, through `mem_spectrum_iff_exists_eigvec` (the spectrum of a
  complex matrix over any finite index type is its set of eigenvalues) and
  `spectralRadius_lt_one_iff_eig` (spectral radius below one iff every eigenvalue is in the open
  unit disk, any finite index type); `isUnit_smul_one_sub_of_spectralRadius_lt` (spectral radius
  below `|c|`: then `c I − E` is invertible; for instance `c = −1` gives `I + E`) and its case
  `c = 1`, `isUnit_one_sub_of_spectralRadius_lt_one` (`I − E` is invertible).
* These are general mathematics: foundation results.

Source: work-sync theory/T-numerical-integration.md §2.7 (discrete recursion
`x_{n+1} = R(hA) x_n`), required as the discrete semantic layer for the numerics formalization
(`theorem/Numerics/`).

Results (all trajectory-level, for every initial state).
* `exponentiallyStable_of_schurStable`: Schur stability gives `‖x k‖ ≤ C ρ^k ‖x 0‖` with
  `ρ < 1`, via the LeanForControl Gelfand-formula lemma
  `exists_pow_norm_lt_one_of_spectralRadius_lt_one`.
* The discrete eigenmode: for a complex eigenpair `(μ, v)` of `Φ` the real and imaginary parts
  `eigenmodeSeq part μ v k = part (μ^k v)` satisfy `Φ x_k = x_{k+1}` (`mulVec_eigenmodeSeq`) and
  `(Re)² + (Im)² = |μ|^{2k} |v_j|²` componentwise (`eigenmodeSeq_sq_add_sq`);
  `exists_trajectory_not_tendsto_zero`: one eigenvalue with `‖μ‖ ≥ 1` yields a real trajectory
  that does not converge to zero.
* `exponentiallyStable_iff_schurStable`, `asymptoticallyStable_iff_schurStable`.
* Powers in blocks, in any seminormed ring: `norm_pow_le_of_block` (`‖x^m‖ ≤ e^{−γ}` and
  `‖x^r‖ ≤ B` for `r < m` give `‖x^k‖ ≤ B e^{γ} (e^{−γ/m})^k`), from the scalar
  `exp_neg_pow_div_le`; also used for the switched period map
  (`theorem/Averaging/SwitchedStability.lean`) and the linearization of maps
  (`theorem/Map/Linearization.lean`).
* Matrix powers on any finite index type (`L∞` operator norm): `norm_map_algebraMap`
  (complexification preserves the norm, rectangular matrices), `entry_le_opNorm`,
  `abs_entry_le_norm` (entries are bounded by the norm), `abs_det_sub_le` (the `2 × 2`
  determinant is locally Lipschitz in the norm), `exists_pow_norm_lt_one`
  (spectral radius `< 1` of the complexification gives a contractive power, through the
  LeanForControl Gelfand-formula lemma) and `exists_pow_norm_le_exp` (a contractive power gives
  `‖P ^ n‖ ≤ C e^{-γ n}`); used by the Floquet criterion `theorem/Periodic/Floquet.lean`.
  `SchurStable.exists_pow_bound` is their composite for a Schur matrix.
* Sampling windows `[t₀ + kT, t₀ + (k + 1) T)` (scalar time grid): `le_exp_of_sampled_decay`
  (samples decaying like `e^{−a kT}`, bounded between samples, give decay at every instant) and
  `floor_glue_eq` (window curves agreeing at the window ends glue to one curve); read by the
  Floquet criterion, the sampled-data loop, exact sampling and the switched converter.
* `prediction_closedForm`: the affine recursion `x⁺ = A x + B u + d` (any finite index types)
  has `x[k+j] = A^j x[k] + Σ_{i<j} A^{j−1−i}(B u[k+i] + d)` (multi-step prediction of
  theory/T-predictive-machine-control.md).
-/

noncomputable section
namespace powerlib.LTI
open Matrix Filter
open scoped Topology

abbrev State (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- The explicit forward solution of `x (k+1) = Φ *ᵥ x k`. -/
def response (Φ : Matrix (Fin n) (Fin n) ℝ) (initial : State n) (k : ℕ) : State n :=
  (Φ ^ k) *ᵥ initial

@[tmio T, simp, powerlib_foundation] theorem response_zero (Φ : Matrix (Fin n) (Fin n) ℝ)
    (initial : State n) : response Φ initial 0 = initial := by
  simp [response]

/-- The explicit response solves the recursion. -/
@[tmio T, powerlib_foundation] theorem response_isTrajectory (Φ : Matrix (Fin n) (Fin n) ℝ)
    (initial : State n) : ∀ k, response Φ initial (k + 1) = Φ *ᵥ response Φ initial k := by
  intro k
  simp [response, pow_succ', Matrix.mulVec_mulVec]

/-- Every trajectory is the explicit response of its initial state. -/
@[tmio T, powerlib_foundation] theorem eq_response {Φ : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → State n} (hx : ∀ k, x (k + 1) = Φ *ᵥ x k) (k : ℕ) : x k = response Φ (x 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, ih]
    exact (response_isTrajectory Φ (x 0) k).symm

/-- Schur stability: every complex eigenvalue lies in the open unit disk. -/
def SchurStable (Φ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → Φ.map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1

/-- Schur stability is invariant under negation: the eigenvalues of `−Φ` are those of `Φ`
negated. -/
@[tmio T, powerlib_foundation] theorem schurStable_neg_iff (Φ : Matrix (Fin n) (Fin n) ℝ) :
    SchurStable (-Φ) ↔ SchurStable Φ := by
  have key : ∀ Q : Matrix (Fin n) (Fin n) ℝ, SchurStable Q → SchurStable (-Q) := by
    intro Q hQ μ v hv h
    rw [Matrix.map_neg _ (map_neg _), Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at h
    simpa using hQ (-μ) v hv h
  exact ⟨fun h => by simpa using key _ h, key Φ⟩

section Spectral

open scoped Matrix.Norms.Frobenius

/-- The spectrum of a complex square matrix (any finite index type) is its set of eigenvalues. -/
@[tmio T, powerlib_foundation] theorem mem_spectrum_iff_exists_eigvec {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℂ} {z : ℂ} :
    z ∈ spectrum ℂ M ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, hMv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hMv), hv⟩

/-- A complex square matrix (any finite index type) has spectral radius below one exactly when
every eigenvalue lies in the open unit disk. -/
@[tmio T, powerlib_foundation] theorem spectralRadius_lt_one_iff_eig {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℂ) :
    spectralRadius ℂ M < 1 ↔ ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → M *ᵥ v = μ • v → ‖μ‖ < 1 := by
  constructor
  · intro h μ v hv hMv
    by_contra hμ
    have hle : spectralRadius ℂ M < ‖μ‖₊ := h.trans_le (by exact_mod_cast not_lt.1 hμ)
    exact (mem_spectrum_iff_exists_eigvec.2 ⟨v, hv, hMv⟩)
      (spectrum.mem_resolventSet_of_spectralRadius_lt hle)
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Subsingleton.elim M 0, spectrum.spectralRadius_zero]
      exact zero_lt_one
    · have h1 : ((1 : NNReal) : ENNReal) = 1 := rfl
      rw [← h1]
      refine spectrum.spectralRadius_lt_of_forall_lt _ fun z hz => ?_
      obtain ⟨v, hv, hMv⟩ := mem_spectrum_iff_exists_eigvec.1 hz
      exact_mod_cast h z v hv hMv

/-- Schur stability is exactly spectral radius below one (spectral radius of the
complexification in the Banach algebra of complex matrices). -/
@[tmio T, powerlib_foundation] theorem schurStable_iff_spectralRadius_lt_one
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    SchurStable Φ ↔ spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ)) < 1 :=
  (spectralRadius_lt_one_iff_eig _).symm

/-- A real matrix whose complexification has spectral radius below `|c|` has `c I − E` invertible:
`c` is in the resolvent set. -/
@[tmio T, powerlib_foundation] theorem isUnit_smul_one_sub_of_spectralRadius_lt {ι : Type*}
    [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℝ} {c : ℝ}
    (h : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < ‖c‖₊) :
    IsUnit (c • (1 : Matrix ι ι ℝ) - E) := by
  have h1 := spectrum.mem_resolventSet_of_spectralRadius_lt (k := (c : ℂ))
    (by rwa [Complex.nnnorm_real])
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det] at h1
  have hmap : (c : ℂ) • (1 : Matrix ι ι ℂ) - E.map (algebraMap ℝ ℂ) =
      (c • (1 : Matrix ι ι ℝ) - E).map (algebraMap ℝ ℂ) := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero, map_ne_zero] at h1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact h1

/-- A real matrix whose complexification has spectral radius below one has `I − E` invertible:
`1` is in the resolvent set (`isUnit_smul_one_sub_of_spectralRadius_lt` at `c = 1`). -/
@[tmio T, powerlib_foundation] theorem isUnit_one_sub_of_spectralRadius_lt_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℝ}
    (h : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) : IsUnit (1 - E) := by
  simpa using isUnit_smul_one_sub_of_spectralRadius_lt (c := 1) (E := E)
    (by rwa [nnnorm_one, ENNReal.coe_one])

end Spectral

section Blocks

/-- Whole blocks of `m` steps decay per step: `(e^{−γ})^{⌊k/m⌋} ≤ e^{γ} (e^{−γ/m})^k` for
`γ ≥ 0`, `m > 0`. -/
@[tmio T, powerlib_foundation] theorem exp_neg_pow_div_le {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (hm : 0 < m)
    (k : ℕ) : Real.exp (-γ) ^ (k / m) ≤ Real.exp γ * Real.exp (-(γ / m)) ^ k := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (k : ℝ) < m * ((k / m : ℕ) + 1) := by
    have : k < m * (k / m + 1) := by
      rw [mul_add, mul_one]
      exact lt_of_lt_of_le (Nat.lt_div_mul_add hm) (by rw [mul_comm])
    exact_mod_cast this
  have h2 : (k : ℝ) / m - 1 ≤ (k / m : ℕ) := by
    rw [div_sub_one hmR.ne', div_le_iff₀ hmR]
    linarith
  have h3 : γ * ((k : ℝ) / m - 1) ≤ γ * (k / m : ℕ) := mul_le_mul_of_nonneg_left h2 hγ
  have e : (k : ℝ) * -(γ / m) = -(γ * ((k : ℝ) / m)) := by ring
  rw [e]
  linarith

/-- **Block bound for powers.** In a seminormed ring, a bound `‖x^m‖ ≤ e^{−γ}` (`γ ≥ 0`) on one
block of `m > 0` steps and a bound `B` on the shorter powers give
`‖x^k‖ ≤ B e^{γ} (e^{−γ/m})^k` for every `k`. -/
@[tmio T, powerlib_foundation] theorem norm_pow_le_of_block {R : Type*} [SeminormedRing R] {x : R}
    {m : ℕ} (hm : 0 < m) {γ B : ℝ} (hγ : 0 ≤ γ) (hx : ‖x ^ m‖ ≤ Real.exp (-γ))
    (hB : ∀ r < m, ‖x ^ r‖ ≤ B) (k : ℕ) :
    ‖x ^ k‖ ≤ B * Real.exp γ * Real.exp (-(γ / m)) ^ k := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 hm)
  have hblock : ‖x ^ k‖ ≤ Real.exp (-γ) ^ (k / m) * B := by
    rcases Nat.eq_zero_or_pos (k / m) with h0 | h0
    · have hk : k < m := by
        by_contra h
        exact absurd h0 (Nat.div_pos (not_lt.mp h) hm).ne'
      rw [h0, pow_zero, one_mul]
      exact hB k hk
    calc ‖x ^ k‖ = ‖(x ^ m) ^ (k / m) * x ^ (k % m)‖ := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≤ ‖x ^ m‖ ^ (k / m) * ‖x ^ (k % m)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le' _ h0) (norm_nonneg _))
      _ ≤ Real.exp (-γ) ^ (k / m) * B :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (hB _ (Nat.mod_lt k hm))
            (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
  calc ‖x ^ k‖ ≤ Real.exp (-γ) ^ (k / m) * B := hblock
    _ ≤ Real.exp γ * Real.exp (-(γ / m)) ^ k * B :=
        mul_le_mul_of_nonneg_right (exp_neg_pow_div_le hγ hm k) hB0
    _ = B * Real.exp γ * Real.exp (-(γ / m)) ^ k := by ring

end Blocks

section SamplingWindows

open Set

/-- **Sampled decay gives decay at every instant.** If on every sampling window
`t₀ + kT ≤ t < t₀ + (k + 1) T` a quantity is at most `K` times a sample bound `g k`, and the
samples decay, `g k ≤ C e^{−a kT}`, then `f t ≤ K C e^{|a| T} e^{−a (t − t₀)}` for `t ≥ t₀`. -/
@[tmio T, powerlib_foundation] theorem le_exp_of_sampled_decay {f : ℝ → ℝ} {g : ℕ → ℝ}
    {T a K C t₀ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hwin : ∀ (k : ℕ) (t : ℝ), t₀ + k * T ≤ t → t < t₀ + (k + 1) * T → f t ≤ K * g k)
    (hg : ∀ k : ℕ, g k ≤ C * Real.exp (-(a * (k * T)))) {t : ℝ} (ht : t₀ ≤ t) :
    f t ≤ K * C * Real.exp (|a| * T) * Real.exp (-(a * (t - t₀))) := by
  set k := ⌊(t - t₀) / T⌋₊
  have hτ : 0 ≤ (t - t₀) / T := div_nonneg (sub_nonneg.mpr ht) hT.le
  have hk1 : (k : ℝ) * T ≤ t - t₀ := (le_div_iff₀ hT).mp (Nat.floor_le hτ)
  have hk2 : t - t₀ < (k + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hs : a * (t - t₀ - k * T) ≤ |a| * T :=
    (mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a))
  have he : Real.exp (-(a * (k * T))) ≤ Real.exp (|a| * T) * Real.exp (-(a * (t - t₀))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc f t ≤ K * g k := hwin k t (by linarith) (by linarith)
    _ ≤ K * (C * (Real.exp (|a| * T) * Real.exp (-(a * (t - t₀))))) := by
        gcongr
        exact (hg k).trans (by gcongr)
    _ = K * C * Real.exp (|a| * T) * Real.exp (-(a * (t - t₀))) := by ring

/-- **Gluing window curves.** If the curves `y k` of the windows `[kT, (k + 1) T]` agree at the
window ends, the glued curve `t ↦ y ⌊t / T⌋₊ t` is `y k` on the whole closed window. -/
@[tmio T, powerlib_foundation] theorem floor_glue_eq {α : Type*} {T : ℝ} (hT : 0 < T)
    {y : ℕ → ℝ → α} (hy : ∀ k : ℕ, y k ((k + 1) * T) = y (k + 1) ((k + 1) * T)) {k : ℕ}
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * T) ((k + 1) * T)) : y ⌊t / T⌋₊ t = y k t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [(Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ k * T).trans ht.1) hT.le)).2
      ⟨(le_div_iff₀ hT).2 ht.1, (div_lt_iff₀ hT).2 hlt⟩]
  · have h : ⌊((k : ℝ) + 1) * T / T⌋₊ = k + 1 := by
      rw [mul_div_assoc, div_self hT.ne', mul_one]
      exact_mod_cast Nat.floor_natCast (k + 1)
    rw [h, ← hy k]

end SamplingWindows

section MatrixPowers

open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

@[tmio T, powerlib_foundation] theorem norm_map_algebraMap {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℝ) : ‖P.map (algebraMap ℝ ℂ)‖ = ‖P‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp [Complex.nnnorm_real]

/-- An entry is bounded by the operator `L∞` norm (rectangular, any normed field). -/
@[tmio T, powerlib_foundation] theorem entry_le_opNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [NormedField 𝕜] (M : Matrix m n 𝕜) (i : m) (j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := linfty_opNorm_mulVec M (Pi.single j 1)
  have h1 : ‖(Pi.single j (1 : 𝕜) : n → 𝕜)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h2 : ‖M i j‖ ≤ ‖M *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (M *ᵥ Pi.single j (1 : 𝕜)) i
    simpa [mulVec_single] using this
  calc ‖M i j‖ ≤ ‖M‖ * ‖(Pi.single j (1 : 𝕜) : n → 𝕜)‖ := h2.trans h
    _ ≤ ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := mul_one _

/-- A real entry is bounded by the operator `L∞` norm: `|M i j| ≤ ‖M‖` (`entry_le_opNorm`). -/
@[tmio T, powerlib_foundation] theorem abs_entry_le_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ ‖M‖ := by
  classical
  exact (Real.norm_eq_abs _).symm.le.trans (entry_le_opNorm M i j)

/-- `|det A − det B| ≤ 2‖A − B‖(‖A‖ + ‖B‖)` for real `2 × 2` matrices (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem abs_det_sub_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    |A.det - B.det| ≤ 2 * ‖A - B‖ * (‖A‖ + ‖B‖) := by
  have e : ∀ i j : Fin 2, |A i j - B i j| ≤ ‖A - B‖ := fun i j => by
    have := abs_entry_le_norm (A - B) i j
    simpa using this
  have a : ∀ i j : Fin 2, |A i j| ≤ ‖A‖ := abs_entry_le_norm A
  have b : ∀ i j : Fin 2, |B i j| ≤ ‖B‖ := abs_entry_le_norm B
  have key : ∀ x y u w : ℝ, |x * y - u * w| ≤ |x - u| * |y| + |u| * |y - w| := fun x y u w => by
    have : x * y - u * w = (x - u) * y + u * (y - w) := by ring
    rw [this]
    calc |(x - u) * y + u * (y - w)| ≤ |(x - u) * y| + |u * (y - w)| := abs_add_le _ _
      _ = |x - u| * |y| + |u| * |y - w| := by rw [abs_mul, abs_mul]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have h1 := key (A 0 0) (A 1 1) (B 0 0) (B 1 1)
  have h2 := key (A 0 1) (A 1 0) (B 0 1) (B 1 0)
  have hsplit : |A 0 0 * A 1 1 - A 0 1 * A 1 0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0)| ≤
      |A 0 0 * A 1 1 - B 0 0 * B 1 1| + |A 0 1 * A 1 0 - B 0 1 * B 1 0| := by
    have : A 0 0 * A 1 1 - A 0 1 * A 1 0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
        (A 0 0 * A 1 1 - B 0 0 * B 1 1) - (A 0 1 * A 1 0 - B 0 1 * B 1 0) := by ring
    rw [this]; exact abs_sub _ _
  have hn : 0 ≤ ‖A - B‖ := norm_nonneg _
  have m1 : |A 0 0 - B 0 0| * |A 1 1| ≤ ‖A - B‖ * ‖A‖ :=
    mul_le_mul (e 0 0) (a 1 1) (abs_nonneg _) hn
  have m2 : |B 0 0| * |A 1 1 - B 1 1| ≤ ‖B‖ * ‖A - B‖ :=
    mul_le_mul (b 0 0) (e 1 1) (abs_nonneg _) (norm_nonneg _)
  have m3 : |A 0 1 - B 0 1| * |A 1 0| ≤ ‖A - B‖ * ‖A‖ :=
    mul_le_mul (e 0 1) (a 1 0) (abs_nonneg _) hn
  have m4 : |B 0 1| * |A 1 0 - B 1 0| ≤ ‖B‖ * ‖A - B‖ :=
    mul_le_mul (b 0 1) (e 1 0) (abs_nonneg _) (norm_nonneg _)
  nlinarith

/-- Spectral radius `< 1` gives a contractive power (wraps LeanForControl
`exists_pow_norm_lt_one_of_spectralRadius_lt_one` on the complexification). -/
@[tmio T, powerlib_foundation] theorem exists_pow_norm_lt_one (P : Matrix X X ℝ)
    (hρ : spectralRadius ℂ (P.map (algebraMap ℝ ℂ)) < 1) : ∃ m : ℕ, 0 < m ∧ ‖P ^ m‖ < 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨1, one_pos, ?_⟩
    rw [Subsingleton.elim (P ^ 1) 0, norm_zero]
    norm_num
  · obtain ⟨m, hm, hlt⟩ := exists_pow_norm_lt_one_of_spectralRadius_lt_one
      (P.map (algebraMap ℝ ℂ)) hρ
    refine ⟨m, hm, ?_⟩
    rw [← norm_map_algebraMap, Matrix.map_pow]
    exact hlt

/-- A contractive power gives geometric decay of all powers (`norm_pow_le_of_block` with
`e^{−γ} = max ‖P^m‖ (1/2)` and `B = Σ_{r<m} ‖P^r‖`). -/
@[tmio T, powerlib_foundation] theorem exists_pow_norm_le_exp {P : Matrix X X ℝ} {m : ℕ} (hm : 0 < m)
    (hq : ‖P ^ m‖ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ n : ℕ, ‖P ^ n‖ ≤ C * Real.exp (-(γ * n)) := by
  set q : ℝ := max ‖P ^ m‖ (1 / 2) with hq_def
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hγ : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 (max_lt hq (by norm_num)))
  set C₀ : ℝ := ∑ r ∈ Finset.range m, ‖P ^ r‖ with hC₀
  have hC₀nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C₀ * Real.exp (-Real.log q), -Real.log q / m, mul_nonneg hC₀nn (Real.exp_pos _).le,
    div_pos hγ (Nat.cast_pos.mpr hm), fun n => ?_⟩
  have h := norm_pow_le_of_block hm hγ.le
    (by rw [neg_neg, Real.exp_log hq0]; exact le_max_left _ _)
    (fun r hr => Finset.single_le_sum (f := fun r => ‖P ^ r‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hr)) n
  rwa [← Real.exp_nat_mul, show (n : ℝ) * -(-Real.log q / m) = -(-Real.log q / m * n) by ring]
    at h

end MatrixPowers

section Decay

open scoped Matrix.Norms.Operator

/-- Geometric bound on all powers of a Schur matrix (`exists_pow_norm_lt_one`,
`exists_pow_norm_le_exp`). -/
@[tmio T, powerlib_foundation] theorem SchurStable.exists_pow_bound {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : SchurStable Φ) :
    ∃ C > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖Φ ^ k‖ ≤ C * ρ ^ k := by
  obtain ⟨m, hm, hlt⟩ :=
    exists_pow_norm_lt_one Φ ((schurStable_iff_spectralRadius_lt_one Φ).mp h)
  obtain ⟨C, γ, hC, hγ, hb⟩ := exists_pow_norm_le_exp hm hlt
  refine ⟨C + 1, by linarith, Real.exp (-γ), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith), fun k => ?_⟩
  calc ‖Φ ^ k‖ ≤ C * Real.exp (-(γ * k)) := hb k
    _ = C * Real.exp (-γ) ^ k := by rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (C + 1) * Real.exp (-γ) ^ k := by gcongr; linarith

/-- Schur stability implies uniform exponential decay of every trajectory:
`‖x k‖ ≤ C ρ^k ‖x 0‖` with `C > 0`, `0 ≤ ρ < 1`. -/
@[tmio T, powerlib_foundation] theorem exponentiallyStable_of_schurStable
    {Φ : Matrix (Fin n) (Fin n) ℝ} (h : SchurStable Φ) :
    ∃ C > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → ∀ k, ‖x k‖ ≤ C * ρ ^ k * ‖x 0‖ := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := h.exists_pow_bound
  refine ⟨C, hC, ρ, hρ0.le, hρ1, fun x hx k => ?_⟩
  rw [eq_response hx k, response]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))

end Decay

section Converse

/-- One real component (`part = Complex.reCLM` or `Complex.imCLM`) of the discrete eigenmode
`k ↦ μ^k v`. -/
def eigenmodeSeq (part : ℂ →L[ℝ] ℝ) (μ : ℂ) (v : Fin n → ℂ) (k : ℕ) : State n :=
  fun j => part (μ ^ k * v j)

/-- For a complex eigenpair `(μ, v)` of `Φ`, the real and imaginary parts of `μ^k v` are carried
one step forward by `Φ`. -/
@[tmio T, powerlib_foundation] theorem mulVec_eigenmodeSeq {Φ : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ}
    {v : Fin n → ℂ} (heig : Φ.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) {part : ℂ →L[ℝ] ℝ}
    (hpart : part = Complex.reCLM ∨ part = Complex.imCLM) (k : ℕ) :
    Φ *ᵥ eigenmodeSeq part μ v k = eigenmodeSeq part μ v (k + 1) := by
  rcases hpart with rfl | rfl
  · have h := (MatrixAlgebra.matrixMulVec_re_smul_eigenpair Φ μ (μ ^ k) v heig).symm
    rw [← pow_succ] at h
    exact h
  · have h := (MatrixAlgebra.matrixMulVec_im_smul_eigenpair Φ μ (μ ^ k) v heig).symm
    rw [← pow_succ] at h
    exact h

/-- `|Re(μ^k v_j)|² + |Im(μ^k v_j)|² = |μ|^{2k} |v_j|²`. -/
@[tmio T, powerlib_foundation] theorem eigenmodeSeq_sq_add_sq (μ : ℂ) (v : Fin n → ℂ) (k : ℕ)
    (j : Fin n) :
    eigenmodeSeq Complex.reCLM μ v k j ^ 2 + eigenmodeSeq Complex.imCLM μ v k j ^ 2 =
      Complex.normSq μ ^ k * Complex.normSq (v j) := by
  rw [← map_pow, ← Complex.normSq_mul, Complex.normSq_apply]
  simp only [eigenmodeSeq, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

/-- An eigenvalue on or outside the unit circle produces a real trajectory (the real or the
imaginary part of the complex eigenmode `μ^k v`) that does not converge to zero. -/
@[tmio T, powerlib_foundation] theorem exists_trajectory_not_tendsto_zero
    {Φ : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : Φ.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (hμ : 1 ≤ ‖μ‖) :
    ∃ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  set x := eigenmodeSeq Complex.reCLM μ v
  set y := eigenmodeSeq Complex.imCLM μ v
  have hx : ∀ k, x (k + 1) = Φ *ᵥ x k := fun k => (mulVec_eigenmodeSeq heig (.inl rfl) k).symm
  have hy : ∀ k, y (k + 1) = Φ *ᵥ y k := fun k => (mulVec_eigenmodeSeq heig (.inr rfl) k).symm
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hxt := hcon x hx
  have hyt := hcon y hy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hxj : Tendsto (fun k => x k j) atTop (𝓝 0) :=
    ((continuous_apply j).tendsto 0).comp hxt
  have hyj : Tendsto (fun k => y k j) atTop (𝓝 0) :=
    ((continuous_apply j).tendsto 0).comp hyt
  have hsum : Tendsto (fun k => x k j ^ 2 + y k j ^ 2) atTop (𝓝 0) := by
    simpa using (hxj.pow 2).add (hyj.pow 2)
  have hpos : 0 < Complex.normSq (v j) := Complex.normSq_pos.mpr (by simpa using hj)
  have hlow : ∀ k, Complex.normSq (v j) ≤ x k j ^ 2 + y k j ^ 2 := by
    intro k
    rw [eigenmodeSeq_sq_add_sq]
    have h1 : 1 ≤ Complex.normSq μ := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg μ]
    have h2 : 1 ≤ Complex.normSq μ ^ k := one_le_pow₀ h1
    nlinarith [Complex.normSq_nonneg (v j)]
  have hev := hsum.eventually (gt_mem_nhds hpos)
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (hlow k) (not_le.mpr hk)

/-- Convergence of every trajectory forces a Schur matrix. -/
@[tmio T, powerlib_foundation] theorem schurStable_of_asymptoticallyStable
    {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : (∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → Tendsto x atTop (𝓝 0))) :
    SchurStable Φ := by
  intro μ v hv heig
  by_contra hμ
  obtain ⟨x, hx, hnot⟩ := exists_trajectory_not_tendsto_zero hv heig (not_lt.mp hμ)
  exact hnot (h x hx)

/-- Uniform exponential decay of every trajectory implies convergence of every trajectory. -/
@[tmio T, powerlib_foundation] theorem asymptoticallyStable_of_exponentiallyStable
    {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ C > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → ∀ k, ‖x k‖ ≤ C * ρ ^ k * ‖x 0‖) :
    (∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → Tendsto x atTop (𝓝 0)) := by
  obtain ⟨C, -, ρ, hρ0, hρ1, hb⟩ := h
  intro x hx
  have hlim : Tendsto (fun k : ℕ => C * ρ ^ k * ‖x 0‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).mul_const ‖x 0‖
  exact squeeze_zero_norm (hb x hx) hlim

/-- Uniform exponential decay of every trajectory (`‖x k‖ ≤ C ρ^k ‖x 0‖`, `C > 0`,
`0 ≤ ρ < 1`) holds exactly for a Schur matrix. -/
@[tmio T, powerlib_foundation] theorem exponentiallyStable_iff_schurStable
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (∃ C > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → ∀ k, ‖x k‖ ≤ C * ρ ^ k * ‖x 0‖) ↔
      SchurStable Φ :=
  ⟨fun h => schurStable_of_asymptoticallyStable (asymptoticallyStable_of_exponentiallyStable h),
    exponentiallyStable_of_schurStable⟩

@[tmio T, powerlib_foundation] theorem asymptoticallyStable_iff_schurStable
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℕ → State n, (∀ k, x (k + 1) = Φ *ᵥ x k) → Tendsto x atTop (𝓝 0)) ↔
      SchurStable Φ :=
  ⟨schurStable_of_asymptoticallyStable,
    fun h => asymptoticallyStable_of_exponentiallyStable (exponentiallyStable_of_schurStable h)⟩

end Converse

section AffineRecursion

open Finset

/-- Closed form of the `j`-step prediction of the affine model `x⁺ = A x + B u + d`. -/
@[tmio T, powerlib_foundation] theorem prediction_closedForm {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (d : n → ℝ) (x : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k + d) (k j : ℕ) :
    x (k + j) = (A ^ j) *ᵥ x k +
      ∑ i ∈ range j, (A ^ (j - 1 - i)) *ᵥ (B *ᵥ u (k + i) + d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, hx, ih, sum_range_succ, Matrix.mulVec_add, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec, ← pow_succ']
    have hterm : ∀ i ∈ range j, A *ᵥ ((A ^ (j - 1 - i)) *ᵥ (B *ᵥ u (k + i) + d)) =
        (A ^ (j + 1 - 1 - i)) *ᵥ (B *ᵥ u (k + i) + d) := by
      intro i hi
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      congr 2
      have := mem_range.mp hi
      omega
    rw [sum_congr rfl hterm]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel

end AffineRecursion

end powerlib.LTI
