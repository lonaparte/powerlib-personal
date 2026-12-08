import theorem.ParametricResonance.Ringdown

/-! # Ringdown ratio for a defective dominant multiplier

The ratio estimator `y_{k+1}/y_k` of `ParametricResonance.Ringdown.ratio_floquet` converges
geometrically, with error `O((ρ/|μ|)ᵏ)`, to a strictly dominant multiplier of a diagonalizable
monodromy matrix. At a boundary of a resonance tongue the critical multiplier can be double
and defective (a Jordan block), and the samples carry a secular factor: `y_k = (a + bk)μᵏ`.
This module proves that the ratio estimator still converges to `μ`, but only at the rate
`1/k`.

* Sequences: for `y_k = (a + bk)μᵏ` the error is exactly `μb/(a + bk)`
  (`ratio_jordan_exact`), bounded below by `‖μ‖‖b‖/(‖a‖ + ‖b‖k)` (`ratio_jordan_lower`: the
  `1/k` rate is sharp). With a perturbation `‖y_k − (a + bk)μᵏ‖ ≤ Bρᵏ`, `ρ ≤ ‖μ‖`, the error is
  at most `2‖μ‖(‖b‖ + 2B)/(‖b‖k)` once `2(‖a‖ + B) ≤ ‖b‖k` (`ratio_jordan_error`), and the ratio
  converges to `μ` (`tendsto_ratio_jordan`).
* Matrices: `(M − μI)² = 0` gives `M^{k+1} = μ^{k+1} I + (k + 1)μᵏ(M − μI)`
  (`pow_succ_of_sq_sub_eq_zero`); a `2 × 2` matrix with trace `2μ` and determinant `μ²` has
  `(M − μI)² = 0` (`sq_sub_eq_zero_fin_two`).
* Floquet instance: a two-state periodic system with a double multiplier `μ` has stroboscopic
  samples `c·x(kT) = (a + bk)μᵏ` with explicit `a, b`, the exact ratio error `μb/(a + bk)` and
  convergence of the ratio to `μ` when `b ≠ 0` (`defective_floquet_ratio`).

Scope.
* Complex sequences, `μ ≠ 0`, `b ≠ 0` for the rate statements; perturbations bounded by `Bρᵏ`
  with `ρ ≤ |μ|` (a dominated remainder; `ρ = |μ|` allowed, the bound is then `O(1/k)` all the
  same). Matrices over a commutative ring for the power formula.
* Floquet instance: continuous `T`-periodic real `A` on `ℝ²`, `T > 0`, real double multiplier
  `μ ≠ 0`, free solutions forward from `0`, exact samples.
* Generic mathematics; no model family.

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.2 (ringdown growth
rates); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (estimating
damping from records); Jordan normal form and the power method with a defective dominant
eigenvalue (G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., §7.3).

Results.
* `ratio_jordan_exact`, `ratio_jordan_lower`, `ratio_jordan_error`, `tendsto_ratio_jordan`.
* `pow_succ_of_sq_sub_eq_zero`, `sq_sub_eq_zero_fin_two`.
* `defective_floquet_ratio`.

Corrections.
* `Ringdown.ratio_floquet` assumes a diagonalizable monodromy; for a defective dominant
  multiplier its geometric error bound does not hold: the error is exactly of order `1/k`
  (`ratio_jordan_exact`, `ratio_jordan_lower`), so a ringdown estimate near a tongue boundary
  converges slowly.
-/

noncomputable section
namespace powerlib.ParametricResonance.DefectiveRingdown

open Matrix Filter Function
open scoped Topology

/-! ## Sequences with a Jordan-block dominant term -/

/-- **Exact ratio of a Jordan-block record.** For `y_k = (a + bk) μᵏ` with `μ ≠ 0` and
`a + bk ≠ 0`: `y_{k+1}/y_k − μ = μb/(a + bk)`. The error decays like `1/k`, not geometrically. -/
@[tmio T, powerlib_foundation] theorem ratio_jordan_exact {a b μ : ℂ} (hμ : μ ≠ 0) {k : ℕ}
    (hk : a + b * k ≠ 0) :
    (a + b * (k + 1 : ℕ)) * μ ^ (k + 1) / ((a + b * k) * μ ^ k) - μ = μ * b / (a + b * k) := by
  have hμk : μ ^ k ≠ 0 := pow_ne_zero k hμ
  field_simp
  push_cast
  ring

/-- **The `1/k` rate is sharp.** In the exact Jordan-block record with `b ≠ 0`, the ratio error
is at least `‖μ‖‖b‖/(‖a‖ + ‖b‖k)`. -/
@[tmio T, powerlib_foundation] theorem ratio_jordan_lower {a b μ : ℂ} (hμ : μ ≠ 0) {k : ℕ}
    (hk : a + b * k ≠ 0) :
    ‖μ‖ * ‖b‖ / (‖a‖ + ‖b‖ * k) ≤
      ‖(a + b * (k + 1 : ℕ)) * μ ^ (k + 1) / ((a + b * k) * μ ^ k) - μ‖ := by
  rw [ratio_jordan_exact hμ hk, norm_div, norm_mul]
  have h0 : 0 < ‖a + b * k‖ := norm_pos_iff.2 hk
  have h1 : ‖a + b * k‖ ≤ ‖a‖ + ‖b‖ * k := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (by positivity) h0 h1

/-- **Ratio estimator for a defective dominant multiplier.** If the record is a Jordan-block term
plus a perturbation, `‖y_k − (a + bk)μᵏ‖ ≤ Bρᵏ` with `b ≠ 0`, `μ ≠ 0`, `0 ≤ ρ ≤ ‖μ‖`, then for
every `k ≥ 1` with `2(‖a‖ + B) ≤ ‖b‖k`: `y_k ≠ 0` and
`‖y_{k+1}/y_k − μ‖ ≤ 2‖μ‖(‖b‖ + 2B)/(‖b‖k)`. -/
@[tmio T, powerlib_foundation] theorem ratio_jordan_error {y : ℕ → ℂ} {a b μ : ℂ} {B ρ : ℝ}
    (hy : ∀ k, ‖y k - (a + b * k) * μ ^ k‖ ≤ B * ρ ^ k) (hb : b ≠ 0) (hμ : μ ≠ 0)
    (hρ : 0 ≤ ρ) (hρμ : ρ ≤ ‖μ‖) {k : ℕ} (hk1 : 0 < k) (hk : 2 * (‖a‖ + B) ≤ ‖b‖ * k) :
    y k ≠ 0 ∧ ‖y (k + 1) / y k - μ‖ ≤ 2 * ‖μ‖ * (‖b‖ + 2 * B) / (‖b‖ * k) := by
  have hμ0 : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hy 0)
    simpa using this
  -- normalized record `u_j = y_j / μʲ`
  set u : ℕ → ℂ := fun j => y j / μ ^ j with hu
  have hue : ∀ j, ‖u j - (a + b * j)‖ ≤ B := fun j => by
    have hμj : (0 : ℝ) < ‖μ‖ ^ j := pow_pos hμ0 j
    have e : u j - (a + b * j) = (y j - (a + b * j) * μ ^ j) / μ ^ j := by
      simp only [hu]; field_simp
    rw [e, norm_div, norm_pow, div_le_iff₀ hμj]
    calc _ ≤ B * ρ ^ j := hy j
      _ ≤ B * ‖μ‖ ^ j := by gcongr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hulow : ‖b‖ * k / 2 ≤ ‖u k‖ := by
    have h1 : ‖b * k‖ ≤ ‖u k‖ + ‖a‖ + B := by
      have : b * k = u k - a - (u k - (a + b * k)) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have := hue k
      have := norm_sub_le (u k) a
      linarith
    rw [norm_mul, Complex.norm_natCast] at h1
    linarith
  have hupos : 0 < ‖u k‖ := lt_of_lt_of_le (by positivity) hulow
  have hu0 : u k ≠ 0 := norm_pos_iff.1 hupos
  have hyk : y k ≠ 0 := by
    intro h; apply hu0; simp [hu, h]
  refine ⟨hyk, ?_⟩
  have hratio : y (k + 1) / y k - μ = μ * (u (k + 1) - u k) / u k := by
    simp only [hu]
    field_simp
    ring
  have hdiff : ‖u (k + 1) - u k‖ ≤ ‖b‖ + 2 * B := by
    have e : u (k + 1) - u k = b + (u (k + 1) - (a + b * (k + 1 : ℕ))) - (u k - (a + b * k)) := by
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le b (u (k + 1) - (a + b * (k + 1 : ℕ)))
    have := hue (k + 1)
    have := hue k
    linarith
  rw [hratio, norm_div, norm_mul]
  calc ‖μ‖ * ‖u (k + 1) - u k‖ / ‖u k‖ ≤ ‖μ‖ * (‖b‖ + 2 * B) / (‖b‖ * k / 2) := by
        gcongr
    _ = 2 * ‖μ‖ * (‖b‖ + 2 * B) / (‖b‖ * k) := by field_simp

/-- **Convergence.** Under the hypotheses of `ratio_jordan_error` (for all `k`), the ratio
estimator converges to the defective multiplier: `y_{k+1}/y_k → μ`. -/
@[tmio T, powerlib_foundation] theorem tendsto_ratio_jordan {y : ℕ → ℂ} {a b μ : ℂ} {B ρ : ℝ}
    (hy : ∀ k, ‖y k - (a + b * k) * μ ^ k‖ ≤ B * ρ ^ k) (hb : b ≠ 0) (hμ : μ ≠ 0)
    (hρ : 0 ≤ ρ) (hρμ : ρ ≤ ‖μ‖) :
    Tendsto (fun k => y (k + 1) / y k) atTop (𝓝 μ) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  set C := 2 * ‖μ‖ * (‖b‖ + 2 * B) / ‖b‖
  have hlim : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (‖a‖ + B) / ‖b‖)
  filter_upwards [eventually_ge_atTop (max N 1)] with k hk
  have hk' : 2 * (‖a‖ + B) ≤ ‖b‖ * k := by
    have : 2 * (‖a‖ + B) / ‖b‖ ≤ k := hN.trans (by exact_mod_cast (le_max_left _ _).trans hk)
    rw [div_le_iff₀ hb0] at this
    linarith
  calc _ ≤ 2 * ‖μ‖ * (‖b‖ + 2 * B) / (‖b‖ * k) :=
        (ratio_jordan_error hy hb hμ hρ hρμ ((le_max_right _ _).trans hk) hk').2
    _ = C / k := by simp only [C]; rw [div_div]

/-! ## Defective monodromy matrices -/

/-- **Powers of a matrix with a single nilpotent part.** If `(M − μI)² = 0` then
`M^{k+1} = μ^{k+1} I + (k + 1) μᵏ (M − μI)`. -/
@[tmio T, powerlib_foundation] theorem pow_succ_of_sq_sub_eq_zero {R : Type*} [CommRing R]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) R} {μ : R} (h : (M - μ • 1) ^ 2 = 0) (k : ℕ) :
    M ^ (k + 1) = μ ^ (k + 1) • (1 : Matrix (Fin n) (Fin n) R) +
      (((k : R) + 1) * μ ^ k) • (M - μ • 1) := by
  set N := M - μ • 1 with hN
  have hM : M = μ • 1 + N := by rw [hN]; abel
  have hNN : N * N = 0 := by rw [← sq]; exact h
  induction k with
  | zero => simp [hM]
  | succ k ih =>
    rw [pow_succ', ih, hM]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, hNN, add_zero, Matrix.one_mul]
    push_cast
    rw [show μ ^ (k + 1 + 1) = μ * μ ^ (k + 1) by ring]
    module

/-- A `2 × 2` matrix with trace `2μ` and determinant `μ²` (a double eigenvalue `μ`) satisfies
`(M − μI)² = 0` (Cayley–Hamilton). -/
@[tmio T, powerlib_foundation] theorem sq_sub_eq_zero_fin_two {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} {μ : R} (htr : M.trace = 2 * μ) (hdet : M.det = μ ^ 2) :
    (M - μ • 1) ^ 2 = 0 := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · linear_combination M 0 0 * htr - hdet
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet

/-! ## Ringdown of a periodic system with a defective double multiplier -/

section Floquet

variable {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T : ℝ}

/-- **Stroboscopic ringdown with a double Floquet multiplier.** For a continuous `T`-periodic
two-state system whose monodromy matrix `M` has trace `2μ` and determinant `μ²` (`μ ≠ 0`; the
defective case is `M ≠ μI`), every free solution `x` and output `c` give stroboscopic samples
`y_k = c·x(kT) = (a + bk) μᵏ`, `a = c·x(0)`, `b = c·(M − μI)x(0)/μ`; the ratio estimator has
the exact error `y_{k+1}/y_k − μ = μb/(a + bk)` (order `1/k`, not geometric) and, if `b ≠ 0`,
still converges to `μ`. -/
@[tmio T, powerlib_foundation] theorem defective_floquet_ratio (hA : Continuous A)
    (hP : Periodic A T) (hT : 0 < T) {μ : ℝ} (hμ : μ ≠ 0)
    (htr : (Periodic.monodromy A T 0).trace = 2 * μ)
    (hdet : (Periodic.monodromy A T 0).det = μ ^ 2) {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (Periodic.vecField A) (Set.Ici 0)) (c : Fin 2 → ℝ) {a b : ℝ}
    (ha : a = c ⬝ᵥ x 0) (hb : b = c ⬝ᵥ ((Periodic.monodromy A T 0 - μ • 1) *ᵥ x 0) / μ) :
    (∀ k : ℕ, c ⬝ᵥ x (k * T) = (a + b * k) * μ ^ k) ∧
    (∀ k : ℕ, a + b * k ≠ 0 →
      c ⬝ᵥ x ((k + 1 : ℕ) * T) / c ⬝ᵥ x (k * T) - μ = μ * b / (a + b * k)) ∧
    (b ≠ 0 → Tendsto (fun k : ℕ => c ⬝ᵥ x ((k + 1 : ℕ) * T) / c ⬝ᵥ x (k * T)) atTop (𝓝 μ)) := by
  set M := Periodic.monodromy A T 0 with hM
  have hsq := sq_sub_eq_zero_fin_two htr hdet
  have hsamp : ∀ k : ℕ, c ⬝ᵥ x (k * T) = (a + b * k) * μ ^ k := by
    intro k
    have h := Ringdown.strobe_eq_pow hA hP hT hx le_rfl k
    simp only [zero_add, Periodic.transition, LinearSystems.stateTransitionMatrix_self,
      one_mulVec] at h
    rw [h]
    cases k with
    | zero => simp [ha]
    | succ k =>
      rw [pow_succ_of_sq_sub_eq_zero hsq k, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← ha]
      have hbμ : c ⬝ᵥ ((M - μ • 1) *ᵥ x 0) = b * μ := by rw [hb]; field_simp
      rw [hbμ]
      push_cast
      ring
  refine ⟨hsamp, fun k hk => ?_, fun hb0 => ?_⟩
  · rw [hsamp, hsamp]
    have hμk : μ ^ k ≠ 0 := pow_ne_zero k hμ
    field_simp
    push_cast
    ring
  · have hy : ∀ k : ℕ, ‖((c ⬝ᵥ x (k * T) : ℝ) : ℂ) - ((a : ℂ) + (b : ℂ) * k) * (μ : ℂ) ^ k‖ ≤
        0 * 0 ^ k := fun k => by
      rw [hsamp]; push_cast; simp
    have hlim := tendsto_ratio_jordan hy (Complex.ofReal_ne_zero.2 hb0)
      (Complex.ofReal_ne_zero.2 hμ) le_rfl (norm_nonneg _)
    have hre := (Complex.continuous_re.tendsto _).comp hlim
    simp only [Function.comp_def, Complex.ofReal_re] at hre
    refine hre.congr fun k => ?_
    rw [← Complex.ofReal_div, Complex.ofReal_re]

end Floquet

end DefectiveRingdown
end powerlib.ParametricResonance
