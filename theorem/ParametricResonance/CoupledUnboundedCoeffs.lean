import theorem.ParametricResonance.GradedHarmonic
import Mathlib.Analysis.PSeries

/-! # The graded recursion with unbounded harmonic order: `ℓ²` estimates and convergence

`CoupledSecondCoeffs.coupled_bounded_tendsto` shows that the coefficients `a_j`, `b_j` of the
graded harmonic recursion (`GradedHarmonic.GData.aG`, `GradedHarmonic.GData.bG`) converge along
trigonometric approximations of the remainders whose harmonic order `Lₘ` stays bounded. From
`j = 4` on they contain sums `∑_{|h| ≤ L} K_h solve(m − 2h) K_{−h}` over all harmonics, so for
unbounded `Lₘ` the harmonic order does not stabilize. This file gives the estimates that control
these sums uniformly in the harmonic order, and the convergence they imply.

* `solve_decay`: the `1/|m|` decay of the harmonic solve, `(1 + |m|)‖solve m v‖ ≤ C‖v‖` for
  `ν ≠ 0` and every stable block.
* `exists_weight_bound`, `norm_conv_le`: the weights `1/(1 + |m|)` are square summable, so a
  kernel with `∑_h ‖K_h‖² ≤ κ²` acting on a sequence with `(1 + |m|)‖c(m)‖ ≤ W` gives
  `‖∑_h K_h c(m − 2h)‖ ≤ κWζ` (Cauchy–Schwarz).
* `kx`, `drive_bounds`: the forcing of the recursion through the kernels extended by `0`; it is
  bounded and Lipschitz in the kernels in `ℓ²`, uniformly in the harmonic orders.
* `cG_uniform`: for fixed `ν ≠ 0`, `A_s`, `κ` and order `n` there are `W`, `E` such that for all
  graded data with kernels of the grades `g ≤ n` in the `ℓ²` ball of radius `κ` and `ℓ²`
  distance `δ`, the harmonics satisfy `(1 + |m|)‖cᵢ(m)‖ ≤ W` and
  `(1 + |m|)‖cᵢ(m) − c'ᵢ(m)‖ ≤ Eδ` (`i ≤ n`), whatever the harmonic orders `L`, `L'`.
* `coeffs_uniform`: the same for `a_j`, `b_j`, `j ≤ n + 1`: bounded by `C` and Lipschitz with
  constant `C` in the `ℓ²` distance of the kernels.
* `coeffs_tendsto_of_l2`: a sequence of graded data with arbitrary (unbounded) harmonic orders
  whose kernels are bounded and Cauchy in `ℓ²` has convergent `a_j`, `b_j` for every
  `j ≤ n + 1`.

Scope.
* Generic graded data (`GradedHarmonic.GData`) on `Fin 2 ⊕ Y`, `Y` finite, `ν ≠ 0`, any real
  `A_s` (at the finitely many harmonics where `jmν − A_s` might be singular Lean's inverse is
  used), the sup norm on vectors and the `ℓ∞` operator norm on matrices.
* The hypothesis of `coeffs_tendsto_of_l2` is on the kernels. For the trigonometric
  approximations `Rᵐ` of `CoupledSecondCoeffs.coupled_bounded_tendsto` (bounded on `[0, T]`,
  pointwise convergent) it follows from Parseval's identity for trigonometric polynomials and
  dominated convergence in `L²`, with no bound on `Lₘ`: `CoupledUnboundedLimits.kernels_l2`, and
  the convergence of every `a_j(Gₘ)`, `b_j(Gₘ)` there is
  `CoupledUnboundedLimits.coupled_unbounded_tendsto`.
* No explicit limit here: the limits exist (`ℂ` is complete). Along bounded pointwise
  approximations they are identified with the recursion over all harmonics (tsums) for the
  Fourier coefficients of the limit remainders in
  `CoupledUnboundedLimits.coupled_unbounded_tendsto` (`CoupledUnboundedLimits.IData.trunc_tendsto`).
* Generic mathematics; no model family.

Source: the wave-14 question of this library (convergence of `Im a_j`, `b_j` for `j ≥ 4` with
unbounded harmonic order, left open in `theorem/ParametricResonance/CoupledSecondCoeffs.lean`,
Scope); `GradedHarmonic.GData.cG_succ`, `GradedHarmonic.GData.rhsG`,
`BlockThirdOrderClosedForm.HData.solve`, `BlockThirdOrderClosedForm.norm_cj_le`,
`BlockThirdOrderClosedForm.cj_sub` (`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`); Mathlib's
`Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz), `Real.summable_one_div_nat_pow` and
`Matrix.exists_mulVec_eq_zero_iff`; Katznelson, *An Introduction to Harmonic Analysis*, Ch. I
(Bessel and Parseval).

Results.
* `solve_decay` — the `1/|m|` decay of the harmonic solve.
* `exists_weight_bound` — square summability of `1/(1 + |m|)`.
* `norm_conv_le` — the convolution estimate.
* `kx` — the kernels extended by `0` (definition).
* `drive_bounds` — the forcing is bounded and `ℓ²`-Lipschitz in the kernels.
* `cG_uniform` — the harmonics, uniformly in the harmonic orders.
* `coeffs_uniform` — the coefficients `a_j`, `b_j`, uniformly in the harmonic orders.
* `coeffs_tendsto_of_l2` — convergence of every `a_j`, `b_j` with unbounded harmonic order.

Corrections.
None: it narrows the open item of `CoupledSecondCoeffs` (unbounded harmonic order) to Parseval's
identity for the approximants, which `CoupledUnboundedLimits` supplies together with the explicit
limits.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledUnboundedCoeffs

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData c0 cj)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A matrix `μ − A` with `|μ| ≥ 2‖A‖` is inverted with `‖(μ − A)⁻¹ v‖ ≤ 2‖v‖/|μ|`. -/
@[tmio T, powerlib_foundation] private theorem norm_inv_mulVec_le {A : Matrix Y Y ℂ} {μ : ℂ}
    (hμ : 2 * ‖A‖ ≤ ‖μ‖) (hμ0 : μ ≠ 0)
    (v : Y → ℂ) : ‖(μ • (1 : Matrix Y Y ℂ) - A)⁻¹ *ᵥ v‖ ≤ 2 / ‖μ‖ * ‖v‖ := by
  set X := μ • (1 : Matrix Y Y ℂ) - A
  have hlow : ∀ x, ‖μ‖ / 2 * ‖x‖ ≤ ‖X *ᵥ x‖ := by
    intro x
    have e : X *ᵥ x = μ • x - A *ᵥ x := by
      simp [X, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [e]
    have h1 := linfty_opNorm_mulVec A x
    have h2 : ‖μ • x‖ = ‖μ‖ * ‖x‖ := norm_smul μ x
    have h3 := norm_sub_norm_le (μ • x) (A *ᵥ x)
    nlinarith [norm_nonneg x, norm_nonneg A]
  have hdet : X.det ≠ 0 := by
    intro hd
    obtain ⟨x, hx, hx0⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hd
    have := hlow x
    rw [hx0, norm_zero] at this
    have hpos : 0 < ‖μ‖ / 2 * ‖x‖ := by
      have : 0 < ‖x‖ := norm_pos_iff.2 hx
      have : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
      positivity
    linarith
  have hX : X *ᵥ (X⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
  have := hlow (X⁻¹ *ᵥ v)
  rw [hX] at this
  have hμp : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
  rw [div_mul_eq_mul_div, le_div_iff₀ hμp]
  nlinarith

/-- `(1 + |m|)/|m − 1| ≤ 3` for integers `m ≠ 1`. -/
@[tmio T, powerlib_foundation] private theorem one_add_abs_le_three {m : ℤ} (hm : m ≠ 1) :
    1 + |(m : ℝ)| ≤ 3 * |(m : ℝ) - 1| := by
  have h : (m : ℝ) ≠ 1 := by exact_mod_cast hm
  rcases le_or_gt m 0 with h0 | h0
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [abs_of_nonpos this, abs_of_neg (by linarith)]; linarith
  · have h2 : (2 : ℝ) ≤ m := by
      have : (2 : ℤ) ≤ m := by omega
      exact_mod_cast this
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

/-- **The `1/|m|` decay of the harmonic solve**: for `ν ≠ 0` there is `C` with
`(1 + |m|) ‖solve m v‖ ≤ C ‖v‖` for every harmonic `m` and every `v` (any `A_s`; at the finitely
many `m` where `jmν − A_s` might be singular Lean's inverse is used). -/
@[tmio T, powerlib_foundation] theorem solve_decay (D : HData Y) (hν : D.ν ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (m : ℤ) (v : Fin 2 ⊕ Y → ℂ), (1 + |(m : ℝ)|) * ‖D.solve m v‖ ≤ C * ‖v‖ := by
  set A : Matrix Y Y ℂ := D.As.map (algebraMap ℝ ℂ)
  have hνp : 0 < |D.ν| := abs_pos.2 hν
  set M : ℕ := ⌈2 * ‖A‖ / |D.ν|⌉₊ + 1 with hM
  set S : ℝ := ∑ k ∈ hR M, ‖D.res k‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨7 / |D.ν| + (1 + M) * S, by positivity, fun m v => ?_⟩
  have hv0 := norm_nonneg v
  -- the stable part
  have hy : (1 + |(m : ℝ)|) * ‖D.res m *ᵥ fun y => v (Sum.inr y)‖ ≤
      (4 / |D.ν| + (1 + M) * S) * ‖v‖ := by
    have hvy : ‖fun y => v (Sum.inr y)‖ ≤ ‖v‖ :=
      (pi_norm_le_iff_of_nonneg hv0).2 fun y => norm_le_pi_norm v (Sum.inr y)
    by_cases hm : (M : ℤ) < |m|
    · have hm1 : (M : ℝ) < |(m : ℝ)| := by
        have := (Int.cast_lt (R := ℝ)).2 hm; rwa [Int.cast_abs] at this
      have hμ : 2 * ‖A‖ ≤ ‖I * (m : ℂ) * (D.ν : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs]
        have h1 : 2 * ‖A‖ / |D.ν| ≤ M := by
          rw [hM]; push_cast
          linarith [Nat.le_ceil (2 * ‖A‖ / |D.ν|)]
        rw [div_le_iff₀ hνp] at h1
        nlinarith
      have hμ0 : I * (m : ℂ) * (D.ν : ℂ) ≠ 0 := by
        have : (m : ℂ) ≠ 0 := by
          have : m ≠ 0 := by rintro rfl; simp at hm; omega
          exact_mod_cast this
        exact mul_ne_zero (mul_ne_zero I_ne_zero this) (by exact_mod_cast hν)
      have key := norm_inv_mulVec_le hμ hμ0 (fun y => v (Sum.inr y))
      have hnorm : ‖I * (m : ℂ) * (D.ν : ℂ)‖ = |(m : ℝ)| * |D.ν| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs]
      have hres : D.res m = ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) - A)⁻¹ := rfl
      rw [hres]
      rw [hnorm] at key
      have hm0 : 1 ≤ |(m : ℝ)| := by
        have : (1 : ℝ) ≤ M := by
          rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * ‖A‖ / |D.ν|⌉₊]
        linarith
      have hmpos : 0 < |(m : ℝ)| := by linarith
      calc (1 + |(m : ℝ)|) * ‖((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) - A)⁻¹ *ᵥ
            fun y => v (Sum.inr y)‖
          ≤ (1 + |(m : ℝ)|) * (2 / (|(m : ℝ)| * |D.ν|) * ‖v‖) := by
            gcongr; exact key.trans (by gcongr)
        _ = (2 * (1 + |(m : ℝ)|) / |(m : ℝ)|) / |D.ν| * ‖v‖ := by field_simp
        _ ≤ 4 / |D.ν| * ‖v‖ := by
            gcongr
            rw [div_le_iff₀ hmpos]; linarith
        _ ≤ (4 / |D.ν| + (1 + M) * S) * ‖v‖ := by
            gcongr; linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + M) hS0]
    · have hm' : m ∈ hR M := by
        simp only [hR, Finset.mem_Icc]
        constructor <;> [skip; skip] <;> cases abs_le.1 (not_lt.1 hm) <;> omega
      have hm1 : |(m : ℝ)| ≤ M := by
        have := (Int.cast_le (R := ℝ)).2 (not_lt.1 hm); rwa [Int.cast_abs] at this
      calc (1 + |(m : ℝ)|) * ‖D.res m *ᵥ fun y => v (Sum.inr y)‖
          ≤ (1 + M) * (S * ‖v‖) := by
            gcongr
            refine (linfty_opNorm_mulVec _ _).trans ?_
            exact mul_le_mul (Finset.single_le_sum (fun k _ => norm_nonneg (D.res k)) hm') hvy
              (norm_nonneg _) hS0
        _ ≤ (4 / |D.ν| + (1 + M) * S) * ‖v‖ := by
            rw [← mul_assoc]; gcongr; linarith [(by positivity : (0:ℝ) ≤ 4 / |D.ν|)]
  -- the critical part
  have hc : ∀ (k : ℂ) (s : ℤ), (k = (m : ℂ) - 1 ∧ s = 1) ∨ (k = (m : ℂ) + 1 ∧ s = -1) →
      ∀ x : ℂ, ‖x‖ ≤ ‖v‖ → (1 + |(m : ℝ)|) * ‖x / (I * k * (D.ν : ℂ))‖ ≤ 3 / |D.ν| * ‖v‖ := by
    intro k s hk x hx
    by_cases hk0 : k = 0
    · simp [hk0]; positivity
    · have hkn : (1 + |(m : ℝ)|) ≤ 3 * ‖k‖ := by
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · have hm : m ≠ 1 := by rintro rfl; simp at hk0
          have e : ‖(m : ℂ) - 1‖ = |(m : ℝ) - 1| := by
            rw [show (m : ℂ) - 1 = ((m - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs]
          rw [e]; exact one_add_abs_le_three hm
        · have hm : -m ≠ 1 := by rintro h; apply hk0; rw [show m = -1 by omega]; push_cast; ring
          have e : ‖(m : ℂ) + 1‖ = |((-m : ℤ) : ℝ) - 1| := by
            rw [show (m : ℂ) + 1 = ((-(((-m : ℤ) : ℝ) - 1)) : ℝ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_neg]
          rw [e]
          have := one_add_abs_le_three hm
          push_cast at this ⊢; rwa [abs_neg] at this
      have hkp : 0 < ‖k‖ := norm_pos_iff.2 hk0
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc (1 + |(m : ℝ)|) * (‖x‖ / (‖k‖ * |D.ν|)) ≤ 3 * ‖k‖ * (‖v‖ / (‖k‖ * |D.ν|)) := by
            gcongr
        _ = 3 / |D.ν| * ‖v‖ := by field_simp
  have hpos : 0 < 1 + |(m : ℝ)| := by positivity
  have hS1 : 0 ≤ (1 + (M : ℝ)) * S := by positivity
  rw [← le_div_iff₀' hpos]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [le_div_iff₀' hpos]
  rcases i with i | y
  · fin_cases i
    · simp only [HData.solve, Sum.elim_inl]
      refine (hc _ 1 (Or.inl ⟨rfl, rfl⟩) _ (norm_le_pi_norm v _)).trans ?_
      gcongr
      linarith [(by positivity : (0 : ℝ) ≤ 4 / |D.ν|), div_le_div_of_nonneg_right
        (by norm_num : (3 : ℝ) ≤ 7) hνp.le]
    · simp only [HData.solve, Sum.elim_inl]
      refine (hc _ (-1) (Or.inr ⟨rfl, rfl⟩) _ (norm_le_pi_norm v _)).trans ?_
      gcongr
      linarith [(by positivity : (0 : ℝ) ≤ 4 / |D.ν|), div_le_div_of_nonneg_right
        (by norm_num : (3 : ℝ) ≤ 7) hνp.le]
  · simp only [HData.solve, Sum.elim_inr]
    refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ y) hpos.le).trans (hy.trans ?_)
    gcongr
    linarith [div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 7) hνp.le]

/-- The weights `1/(1 + |m|)` are square summable over `ℤ`: their finite sums of squares are
bounded by `ζ²`. -/
@[tmio T, powerlib_foundation] theorem exists_weight_bound : ∃ ζ : ℝ, 0 ≤ ζ ∧ ∀ T : Finset ℤ,
    ∑ m ∈ T, (1 / (1 + |(m : ℝ)|)) ^ 2 ≤ ζ ^ 2 := by
  set f : ℤ → ℝ := fun m => (1 / (1 + |(m : ℝ)|)) ^ 2
  have hn : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine this.congr fun n => ?_
    push_cast; rw [div_pow, one_pow]
  have hs : Summable f := by
    refine Summable.of_nat_of_neg (hn.congr fun n => ?_) (hn.congr fun n => ?_)
    · simp only [f, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]; ring_nf
    · simp only [f, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]; ring_nf
  have hf0 : ∀ m, 0 ≤ f m := fun m => by positivity
  refine ⟨Real.sqrt (∑' m, f m), Real.sqrt_nonneg _, fun T => ?_⟩
  rw [Real.sq_sqrt (tsum_nonneg hf0)]
  exact hs.sum_le_tsum T fun m _ => hf0 m

/-- **The convolution of a square-summable kernel with a `1/|m|`-decaying sequence is
bounded**: if `∑_{h∈T} ‖K h‖² ≤ κ²` for every finite `T`, `(1 + |m|)‖c m‖ ≤ W` and the weights
`1/(1 + |m|)` have square sums `≤ ζ²`, then `‖∑_{h∈S} K h c(m − 2h)‖ ≤ κ W ζ` for every finite
`S` and every `m` (Cauchy–Schwarz). -/
@[tmio T, powerlib_foundation] theorem norm_conv_le {K : ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {c : ℤ → Fin 2 ⊕ Y → ℂ}
    {κ W ζ : ℝ} (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hζ0 : 0 ≤ ζ)
    (hK : ∀ T : Finset ℤ, ∑ h ∈ T, ‖K h‖ ^ 2 ≤ κ ^ 2)
    (hc : ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖c m‖ ≤ W)
    (hζ : ∀ T : Finset ℤ, ∑ m ∈ T, (1 / (1 + |(m : ℝ)|)) ^ 2 ≤ ζ ^ 2) (S : Finset ℤ) (m : ℤ) :
    ‖∑ h ∈ S, K h *ᵥ c (m - 2 * h)‖ ≤ κ * W * ζ := by
  have hcm : ∀ x : ℤ, ‖c x‖ ≤ W * (1 / (1 + |(x : ℝ)|)) := fun x => by
    have hp : 0 < 1 + |(x : ℝ)| := by positivity
    rw [mul_one_div, le_div_iff₀ hp, mul_comm]; exact hc x
  have h1 : ‖∑ h ∈ S, K h *ᵥ c (m - 2 * h)‖ ≤
      W * ∑ h ∈ S, ‖K h‖ * (1 / (1 + |((m - 2 * h : ℤ) : ℝ)|)) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
    refine (linfty_opNorm_mulVec _ _).trans ?_
    calc ‖K h‖ * ‖c (m - 2 * h)‖ ≤ ‖K h‖ * (W * (1 / (1 + |((m - 2 * h : ℤ) : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (hcm _) (norm_nonneg _)
      _ = _ := by ring
  have hinj : Set.InjOn (fun h : ℤ => m - 2 * h) S := fun a _ b _ e => by
    simp only at e; omega
  have h2 : ∑ h ∈ S, (1 / (1 + |((m - 2 * h : ℤ) : ℝ)|)) ^ 2 ≤ ζ ^ 2 := by
    have := hζ (S.image fun h => m - 2 * h)
    rwa [Finset.sum_image hinj] at this
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq S (fun h => ‖K h‖)
    (fun h => 1 / (1 + |((m - 2 * h : ℤ) : ℝ)|))
  have h4 : (∑ h ∈ S, ‖K h‖ * (1 / (1 + |((m - 2 * h : ℤ) : ℝ)|))) ^ 2 ≤ (κ * ζ) ^ 2 := by
    rw [mul_pow]
    exact h3.trans (mul_le_mul (hK S) h2 (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity))
  have h5 : ∑ h ∈ S, ‖K h‖ * (1 / (1 + |((m - 2 * h : ℤ) : ℝ)|)) ≤ κ * ζ :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).1 h4
  calc _ ≤ _ := h1
    _ ≤ W * (κ * ζ) := mul_le_mul_of_nonneg_left h5 hW
    _ = κ * W * ζ := by ring

/-- **The kernel of grade `g` extended by `0`**: `K g h` for `|h| ≤ L`, `0` otherwise. -/
def kx (G : GData Y) (g : ℕ) (h : ℤ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  if h ∈ hR G.L then G.K g h else 0

omit [DecidableEq Y] in
/-- The action of grade `g` through the extended kernel, over any range containing `|h| ≤ L`. -/
@[tmio T, powerlib_foundation] private theorem linG_kx (G : GData Y) (g : ℕ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) {U : Finset ℤ}
    (hU : hR G.L ⊆ U) : G.linG g c m = ∑ h ∈ U, kx G g h *ᵥ c (m - 2 * h) := by
  rw [GData.linG]
  refine (Finset.sum_congr rfl fun h hh => ?_).trans (Finset.sum_subset hU fun h _ hh => ?_)
  · rw [kx, ite_eq_left hh]
  · rw [kx, ite_eq_right hh, Matrix.zero_mulVec]

/-- The harmonic solve is linear. -/
@[tmio T, powerlib_foundation] private theorem solve_sub (D : HData Y) (m : ℤ)
    (v w : Fin 2 ⊕ Y → ℂ) :
    D.solve m (v - w) = D.solve m v - D.solve m w := by
  funext i
  rcases i with i | y
  · fin_cases i <;> simp [HData.solve, sub_div]
  · simp only [HData.solve, Sum.elim_inr, Pi.sub_apply]
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl

omit [DecidableEq Y] in
/-- A weighted bound `(1 + |m|)‖x‖ ≤ W` bounds `‖x‖`. -/
@[tmio T, powerlib_foundation] private theorem norm_le_of_weighted {x : Fin 2 ⊕ Y → ℂ} {m : ℤ}
    {W : ℝ}
    (h : (1 + |(m : ℝ)|) * ‖x‖ ≤ W) : ‖x‖ ≤ W :=
  (le_mul_of_one_le_left (norm_nonneg x) (by linarith [abs_nonneg (m : ℝ)])).trans h

/-- **The forcing of the graded recursion is bounded and Lipschitz in the kernels**, uniformly in
the harmonic orders: with kernel square sums `≤ κ²` (grades `g ≤ j`), kernel differences `≤ δ²`
and sequences `c`, `c'` with `(1 + |m|)‖cᵢ(m)‖ ≤ W` and `(1 + |m|)‖cᵢ(m) − c'ᵢ(m)‖ ≤ Eδ`
(`i ≤ j`): `‖drive c j m‖ ≤ (j + 1)κWζ` and
`‖drive c j m − drive' c' j m‖ ≤ (j + 1)(W + κE)ζδ`. -/
@[tmio T, powerlib_foundation] theorem drive_bounds (G G' : GData Y)
    (c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (j : ℕ)
    {κ δ W E ζ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hE : 0 ≤ E) (hζ0 : 0 ≤ ζ)
    (hζ : ∀ T : Finset ℤ, ∑ m ∈ T, (1 / (1 + |(m : ℝ)|)) ^ 2 ≤ ζ ^ 2)
    (hK : ∀ g ≤ j, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h‖ ^ 2 ≤ κ ^ 2)
    (hK' : ∀ g ≤ j, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G' g h‖ ^ 2 ≤ κ ^ 2)
    (hD : ∀ g ≤ j, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h - kx G' g h‖ ^ 2 ≤ δ ^ 2)
    (hc : ∀ i ≤ j, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖c i m‖ ≤ W)
    (hd : ∀ i ≤ j, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖c i m - c' i m‖ ≤ E * δ) (m : ℤ) :
    ‖driveL G.linG c j m‖ ≤ (j + 1) * (κ * W * ζ) ∧
      ‖driveL G.linG c j m - driveL G'.linG c' j m‖ ≤ (j + 1) * ((W + κ * E) * ζ * δ) := by
  set U := hR (max G.L G'.L)
  have hU : hR G.L ⊆ U := fun h hh => by
    simp only [U, hR, Finset.mem_Icc] at hh ⊢; constructor <;> omega
  have hU' : hR G'.L ⊆ U := fun h hh => by
    simp only [U, hR, Finset.mem_Icc] at hh ⊢; constructor <;> omega
  constructor
  · rw [driveL]
    refine (norm_sum_le _ _).trans ?_
    have : ∑ g ∈ range (j + 1), ‖G.linG g (c (j - g)) m‖ ≤ ∑ _g ∈ range (j + 1), κ * W * ζ :=
      Finset.sum_le_sum fun g hg => by
        have hg' : g ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hg)
        rw [linG_kx G g _ m hU]
        exact norm_conv_le hκ hW hζ0 (hK g hg') (hc (j - g) (Nat.sub_le _ _)) hζ U m
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  · rw [driveL, driveL, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∑ g ∈ range (j + 1), ‖G.linG g (c (j - g)) m - G'.linG g (c' (j - g)) m‖ ≤
        ∑ _g ∈ range (j + 1), (W + κ * E) * ζ * δ :=
      Finset.sum_le_sum fun g hg => by
        have hg' : g ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hg)
        rw [linG_kx G g _ m hU, linG_kx G' g _ m hU', ← Finset.sum_sub_distrib]
        have e : ∀ h ∈ U, kx G g h *ᵥ c (j - g) (m - 2 * h) - kx G' g h *ᵥ c' (j - g) (m - 2 * h) =
            (kx G g h - kx G' g h) *ᵥ c (j - g) (m - 2 * h) +
              kx G' g h *ᵥ (c (j - g) (m - 2 * h) - c' (j - g) (m - 2 * h)) := fun h _ => by
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
        refine (norm_add_le _ _).trans ?_
        have h1 := norm_conv_le (K := fun h => kx G g h - kx G' g h) hδ hW hζ0 (hD g hg')
          (hc (j - g) (Nat.sub_le _ _)) hζ U m
        have h2 := norm_conv_le (K := kx G' g) (c := fun x => c (j - g) x - c' (j - g) x) hκ
          (by positivity) hζ0 (hK' g hg') (hd (j - g) (Nat.sub_le _ _)) hζ U m
        calc _ ≤ δ * W * ζ + κ * (E * δ) * ζ := add_le_add h1 h2
          _ = (W + κ * E) * ζ * δ := by ring
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this

/-- The right-hand side of the graded recursion without its vanishing `j = 0` term. -/
@[tmio T, powerlib_foundation] private theorem rhsG_eq (G : GData Y) (n : ℕ) (m : ℤ) :
    G.rhsG n m = driveL G.linG G.cG n m - ∑ j ∈ range (n + 1),
      (driveL G.linG G.cG j 1 (Sum.inl 0) • G.cG (n - j) m +
        driveL G.linG G.cG j (-1) (Sum.inl 1) • cj (G.cG (n - j) (-m))) := by
  rw [GData.rhsG, rhsL, Finset.sum_range_succ']
  simp only [aL, bL, zero_smul, add_zero, Nat.add_sub_add_right]

/-- **The graded harmonics are bounded and Lipschitz in the kernels, uniformly in the harmonic
orders.** Fix `ν ≠ 0`, `A_s` and `κ ≥ 0`. For every order `n` there are `W`, `E` such that for
all graded data `G`, `G'` with these `ν`, `A_s`, any harmonic orders `L`, `L'`, kernels of
grades `g ≤ n` with square sums `∑_h ‖K_{g,h}‖² ≤ κ²` and differences
`∑_h ‖K_{g,h} − K'_{g,h}‖² ≤ δ²` (extended by `0`, `kx`): `(1 + |m|)‖cᵢ(m)‖ ≤ W`,
`(1 + |m|)‖c'ᵢ(m)‖ ≤ W` and `(1 + |m|)‖cᵢ(m) − c'ᵢ(m)‖ ≤ Eδ` for `i ≤ n` and every `m`
(`solve_decay`, `norm_conv_le`: the `ℓ²` estimates of the recursion). -/
@[tmio T, powerlib_foundation] theorem cG_uniform {ν : ℝ} (hν : ν ≠ 0) (As : Matrix Y Y ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ W E : ℝ, 0 ≤ W ∧ 0 ≤ E ∧ ∀ G G' : GData Y, G.ν = ν → G.As = As → G'.ν = ν →
      G'.As = As → (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h‖ ^ 2 ≤ κ ^ 2) →
      (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G' g h‖ ^ 2 ≤ κ ^ 2) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h - kx G' g h‖ ^ 2 ≤ δ ^ 2) →
      ∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G.cG i m‖ ≤ W ∧
        (1 + |(m : ℝ)|) * ‖G'.cG i m‖ ≤ W ∧ (1 + |(m : ℝ)|) * ‖G.cG i m - G'.cG i m‖ ≤ E * δ := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_weight_bound
  obtain ⟨Cs, hCs0, hCs⟩ := solve_decay (⟨ν, As, 0, 0, 0⟩ : HData Y) hν
  induction n with
  | zero =>
    refine ⟨2, 0, by norm_num, le_rfl, fun G G' _ _ _ _ _ _ δ _ _ i hi m => ?_⟩
    obtain rfl : i = 0 := by omega
    have hc0 : (1 + |(m : ℝ)|) * ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖ ≤ 2 := by
      by_cases hm : m = 1
      · subst hm
        have : ‖(Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
            by_cases h : i = Sum.inl 0 <;> simp [h]
        simp only [c0, ite_true, Int.cast_one, abs_one]
        linarith
      · simp [c0, hm]
    simp only [GData.cG_zero, sub_self, norm_zero, mul_zero, zero_mul, le_refl, and_true]
    exact ⟨hc0, hc0⟩
  | succ n ih =>
    obtain ⟨W, E, hW, hE, hb⟩ := ih
    set Dd : ℝ := (n + 1) * (κ * W * ζ) with hDd
    set Dd' : ℝ := (n + 1) * ((W + κ * E) * ζ) with hDd'
    have hDd0 : 0 ≤ Dd := by positivity
    have hDd0' : 0 ≤ Dd' := by positivity
    set Rb : ℝ := Dd + (n + 1) * (Dd * W + Dd * W) with hRb
    set Rd : ℝ := Dd' + (n + 1) * ((Dd' * W + Dd * E) + (Dd' * W + Dd * E)) with hRd
    refine ⟨max W (Cs * Rb), max E (Cs * Rd), le_max_of_le_left hW, le_max_of_le_left hE,
      fun G G' hGν hGA hGν' hGA' hK hK' δ hδ hD i hi m => ?_⟩
    have hK0 : ∀ g ≤ n, _ := fun g hg => hK g (by omega)
    have hK0' : ∀ g ≤ n, _ := fun g hg => hK' g (by omega)
    have hD0 : ∀ g ≤ n, _ := fun g hg => hD g (by omega)
    have hB := hb G G' hGν hGA hGν' hGA' hK0 hK0' δ hδ hD0
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · obtain ⟨h1, h2, h3⟩ := hB i (by omega) m
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _),
        h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)⟩
    obtain rfl : i = n + 1 := by omega
    -- the forcing of orders `j ≤ n`
    have hc : ∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G.cG i m‖ ≤ W := fun i hi m => (hB i hi m).1
    have hc' : ∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G'.cG i m‖ ≤ W :=
      fun i hi m => (hB i hi m).2.1
    have hd : ∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G.cG i m - G'.cG i m‖ ≤ E * δ :=
      fun i hi m => (hB i hi m).2.2
    have hdr : ∀ j ≤ n, ∀ m, ‖driveL G.linG G.cG j m‖ ≤ Dd ∧ ‖driveL G'.linG G'.cG j m‖ ≤ Dd ∧
        ‖driveL G.linG G.cG j m - driveL G'.linG G'.cG j m‖ ≤ Dd' * δ := by
      intro j hj m
      have hjn : ((j : ℝ) + 1) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hj
      have e1 := drive_bounds G G' G.cG G'.cG j hκ hδ hW hE hζ0 hζ (fun g hg => hK0 g (by omega))
        (fun g hg => hK0' g (by omega)) (fun g hg => hD0 g (by omega))
        (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega)) m
      have hd' : ∀ i ≤ j, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G'.cG i m - G.cG i m‖ ≤ E * δ :=
        fun i hi m => by rw [norm_sub_rev]; exact hd i (by omega) m
      have e2 := drive_bounds G' G G'.cG G.cG j hκ hδ hW hE hζ0 hζ
        (fun g hg => hK0' g (by omega)) (fun g hg => hK0 g (by omega))
        (fun g hg T => by simp_rw [norm_sub_rev]; exact hD0 g (by omega) T)
        (fun i hi => hc' i (by omega)) hd' m
      refine ⟨e1.1.trans ?_, e2.1.trans ?_, e1.2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right hjn (by positivity)
      · exact mul_le_mul_of_nonneg_right hjn (by positivity)
      · calc _ ≤ ((n : ℝ) + 1) * ((W + κ * E) * ζ * δ) := mul_le_mul_of_nonneg_right hjn
              (mul_nonneg (mul_nonneg (add_nonneg hW (mul_nonneg hκ hE)) hζ0) hδ)
          _ = Dd' * δ := by rw [hDd']; ring
    -- the right-hand side of order `n + 1`
    have hrhs : ∀ m, ‖G.rhsG n m‖ ≤ Rb ∧ ‖G'.rhsG n m‖ ≤ Rb ∧
        ‖G.rhsG n m - G'.rhsG n m‖ ≤ Rd * δ := by
      intro m
      have term : ∀ (H : GData Y) (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ), (∀ j ≤ n, ∀ m,
          ‖driveL H.linG c j m‖ ≤ Dd) → (∀ i ≤ n, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖c i m‖ ≤ W) →
          ‖driveL H.linG c n m - ∑ j ∈ range (n + 1),
            (driveL H.linG c j 1 (Sum.inl 0) • c (n - j) m +
              driveL H.linG c j (-1) (Sum.inl 1) • cj (c (n - j) (-m)))‖ ≤ Rb := by
        intro H c hdc hcc
        have : ∑ j ∈ range (n + 1), ‖driveL H.linG c j 1 (Sum.inl 0) • c (n - j) m +
            driveL H.linG c j (-1) (Sum.inl 1) • cj (c (n - j) (-m))‖ ≤
            ∑ _j ∈ range (n + 1), (Dd * W + Dd * W) := Finset.sum_le_sum fun j hj => by
          have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul ((norm_le_pi_norm _ _).trans (hdc j hj' 1))
              (norm_le_of_weighted (hcc (n - j) (Nat.sub_le _ _) m)) (norm_nonneg _) hDd0
          · rw [norm_smul]
            exact mul_le_mul ((norm_le_pi_norm _ _).trans (hdc j hj' (-1)))
              ((BlockThirdOrderClosedForm.norm_cj_le _).trans
                (norm_le_of_weighted (hcc (n - j) (Nat.sub_le _ _) (-m)))) (norm_nonneg _) hDd0
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        push_cast at this
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ Dd + ((n : ℝ) + 1) * (Dd * W + Dd * W) :=
            add_le_add (hdc n le_rfl m) ((norm_sum_le _ _).trans this)
          _ = Rb := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [rhsG_eq]; exact term G G.cG (fun j hj m => (hdr j hj m).1) hc
      · rw [rhsG_eq]; exact term G' G'.cG (fun j hj m => (hdr j hj m).2.1) hc'
      · rw [rhsG_eq, rhsG_eq]
        have e : ∀ (a b : Fin 2 ⊕ Y → ℂ) (s t : ℕ → Fin 2 ⊕ Y → ℂ), (a - ∑ j ∈ range (n + 1), s j) -
            (b - ∑ j ∈ range (n + 1), t j) = (a - b) - ∑ j ∈ range (n + 1), (s j - t j) := by
          intro a b s t; rw [Finset.sum_sub_distrib]; abel
        rw [e]
        have hsm : ∀ (a a' : ℂ) (x x' : Fin 2 ⊕ Y → ℂ), ‖a - a'‖ ≤ Dd' * δ → ‖a'‖ ≤ Dd →
            ‖x‖ ≤ W → ‖x - x'‖ ≤ E * δ → ‖a • x - a' • x'‖ ≤ Dd' * W * δ + Dd * E * δ := by
          intro a a' x x' h1 h2 h3 h4
          have : a • x - a' • x' = (a - a') • x + a' • (x - x') := by
            rw [sub_smul, smul_sub]; abel
          rw [this]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
          have := mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
          have := mul_le_mul h2 h4 (norm_nonneg _) hDd0
          nlinarith
        have : ∑ j ∈ range (n + 1), ‖(driveL G.linG G.cG j 1 (Sum.inl 0) • G.cG (n - j) m +
            driveL G.linG G.cG j (-1) (Sum.inl 1) • cj (G.cG (n - j) (-m))) -
            (driveL G'.linG G'.cG j 1 (Sum.inl 0) • G'.cG (n - j) m +
            driveL G'.linG G'.cG j (-1) (Sum.inl 1) • cj (G'.cG (n - j) (-m)))‖ ≤
            ∑ _j ∈ range (n + 1), ((Dd' * W + Dd * E) + (Dd' * W + Dd * E)) * δ :=
          Finset.sum_le_sum fun j hj => by
            have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have e' : ∀ (x y z w : Fin 2 ⊕ Y → ℂ), (x + y) - (z + w) = (x - z) + (y - w) :=
              fun x y z w => by abel
            rw [e']
            refine (norm_add_le _ _).trans ?_
            have hA : ∀ r : ℤ, ∀ i,
                ‖driveL G.linG G.cG j r i - driveL G'.linG G'.cG j r i‖ ≤ Dd' * δ :=
              fun r i => (norm_le_pi_norm
                (driveL G.linG G.cG j r - driveL G'.linG G'.cG j r) i).trans (hdr j hj' r).2.2
            have h1 := hsm _ _ _ _ (hA 1 (Sum.inl 0))
              ((norm_le_pi_norm _ (Sum.inl 0)).trans (hdr j hj' 1).2.1)
              (norm_le_of_weighted (hc (n - j) (Nat.sub_le _ _) m))
              (norm_le_of_weighted (hd (n - j) (Nat.sub_le _ _) m))
            have h2 := hsm _ _ (cj (G.cG (n - j) (-m))) (cj (G'.cG (n - j) (-m)))
              (hA (-1) (Sum.inl 1)) ((norm_le_pi_norm _ (Sum.inl 1)).trans (hdr j hj' (-1)).2.1)
              ((BlockThirdOrderClosedForm.norm_cj_le _).trans
                (norm_le_of_weighted (hc (n - j) (Nat.sub_le _ _) (-m))))
              (by rw [← BlockThirdOrderClosedForm.cj_sub]
                  exact (BlockThirdOrderClosedForm.norm_cj_le _).trans
                    (norm_le_of_weighted (hd (n - j) (Nat.sub_le _ _) (-m))))
            linarith
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        push_cast at this
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ Dd' * δ + ((n : ℝ) + 1) * (((Dd' * W + Dd * E) + (Dd' * W + Dd * E)) * δ) :=
            add_le_add (hdr n le_rfl m).2.2 ((norm_sum_le _ _).trans this)
          _ = Rd * δ := by rw [hRd]; ring
    -- the solve
    have hbase : ∀ H : GData Y, H.ν = ν → H.As = As → H.base = (⟨ν, As, 0, 0, 0⟩ : HData Y) := by
      intro H h1 h2; unfold GData.base; rw [h1, h2]
    have hRb0 : 0 ≤ Rb := le_trans (norm_nonneg _) (hrhs 0).1
    refine ⟨?_, ?_, ?_⟩
    · rw [GData.cG_succ, hbase G hGν hGA]
      exact (hCs m _).trans ((mul_le_mul_of_nonneg_left (hrhs m).1 hCs0).trans (le_max_right _ _))
    · rw [GData.cG_succ, hbase G' hGν' hGA']
      exact (hCs m _).trans ((mul_le_mul_of_nonneg_left (hrhs m).2.1 hCs0).trans
        (le_max_right _ _))
    · rw [GData.cG_succ, GData.cG_succ, hbase G hGν hGA, hbase G' hGν' hGA', ← solve_sub]
      refine (hCs m _).trans ((mul_le_mul_of_nonneg_left (hrhs m).2.2 hCs0).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- **The coefficients `a_j`, `b_j` are bounded and Lipschitz in the kernels, uniformly in the
harmonic orders.** Fix `ν ≠ 0`, `A_s`, `κ ≥ 0` and `n`. There is `C` such that for all graded
data `G`, `G'` with these `ν`, `A_s`, any harmonic orders, kernel square sums `≤ κ²` and
kernel differences `≤ δ²` in the grades `g ≤ n`: `‖a_j‖, ‖a'_j‖, ‖b_j‖, ‖b'_j‖ ≤ C` and
`‖a_j − a'_j‖, ‖b_j − b'_j‖ ≤ Cδ` for every `j ≤ n + 1` (`cG_uniform`, `drive_bounds`). -/
@[tmio T, powerlib_foundation] theorem coeffs_uniform {ν : ℝ} (hν : ν ≠ 0) (As : Matrix Y Y ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G G' : GData Y, G.ν = ν → G.As = As → G'.ν = ν →
      G'.As = As → (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h‖ ^ 2 ≤ κ ^ 2) →
      (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G' g h‖ ^ 2 ≤ κ ^ 2) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx G g h - kx G' g h‖ ^ 2 ≤ δ ^ 2) →
      ∀ j ≤ n + 1, ‖G.aG j‖ ≤ C ∧ ‖G'.aG j‖ ≤ C ∧ ‖G.aG j - G'.aG j‖ ≤ C * δ ∧
        ‖G.bG j‖ ≤ C ∧ ‖G'.bG j‖ ≤ C ∧ ‖G.bG j - G'.bG j‖ ≤ C * δ := by
  obtain ⟨ζ, hζ0, hζ⟩ := exists_weight_bound
  obtain ⟨W, E, hW, hE, hb⟩ := cG_uniform hν As hκ n
  set C : ℝ := max ((n + 1) * (κ * W * ζ)) ((n + 1) * ((W + κ * E) * ζ))
  refine ⟨C, le_max_of_le_left (by positivity),
    fun G G' hGν hGA hGν' hGA' hK hK' δ hδ hD j hj => ?_⟩
  have hB := hb G G' hGν hGA hGν' hGA' hK hK' δ hδ hD
  have hC0 : 0 ≤ C := le_max_of_le_left (by positivity)
  rcases j with _ | k
  · simp only [GData.aG, GData.bG, aL, bL, norm_zero, sub_self]
    exact ⟨hC0, hC0, mul_nonneg hC0 hδ, hC0, hC0, mul_nonneg hC0 hδ⟩
  have hk : k ≤ n := by omega
  have hkn : ((k : ℝ) + 1) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hd' : ∀ i ≤ k, ∀ m : ℤ, (1 + |(m : ℝ)|) * ‖G'.cG i m - G.cG i m‖ ≤ E * δ :=
    fun i hi m => by rw [norm_sub_rev]; exact (hB i (by omega) m).2.2
  have bnd : ∀ r : ℤ, ‖driveL G.linG G.cG k r‖ ≤ C ∧ ‖driveL G'.linG G'.cG k r‖ ≤ C ∧
      ‖driveL G.linG G.cG k r - driveL G'.linG G'.cG k r‖ ≤ C * δ := by
    intro r
    have e1 := drive_bounds G G' G.cG G'.cG k hκ hδ hW hE hζ0 hζ (fun g hg => hK g (by omega))
      (fun g hg => hK' g (by omega)) (fun g hg => hD g (by omega))
      (fun i hi m => (hB i (by omega) m).1) (fun i hi m => (hB i (by omega) m).2.2) r
    have e2 := drive_bounds G' G G'.cG G.cG k hκ hδ hW hE hζ0 hζ (fun g hg => hK' g (by omega))
      (fun g hg => hK g (by omega))
      (fun g hg T => by simp_rw [norm_sub_rev]; exact hD g (by omega) T)
      (fun i hi m => (hB i (by omega) m).2.1) hd' r
    refine ⟨e1.1.trans ((mul_le_mul_of_nonneg_right hkn (by positivity)).trans
      (le_max_left _ _)), e2.1.trans ((mul_le_mul_of_nonneg_right hkn (by positivity)).trans
      (le_max_left _ _)), e1.2.trans ?_⟩
    calc _ ≤ ((n : ℝ) + 1) * ((W + κ * E) * ζ * δ) := mul_le_mul_of_nonneg_right hkn
          (mul_nonneg (mul_nonneg (add_nonneg hW (mul_nonneg hκ hE)) hζ0) hδ)
      _ = ((n : ℝ) + 1) * ((W + κ * E) * ζ) * δ := by ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have comp : ∀ (r : ℤ) (i : Fin 2 ⊕ Y), ‖driveL G.linG G.cG k r i‖ ≤ C ∧
      ‖driveL G'.linG G'.cG k r i‖ ≤ C ∧
        ‖driveL G.linG G.cG k r i - driveL G'.linG G'.cG k r i‖ ≤ C * δ :=
    fun r i => ⟨(norm_le_pi_norm _ i).trans (bnd r).1, (norm_le_pi_norm _ i).trans (bnd r).2.1,
      (norm_le_pi_norm (driveL G.linG G.cG k r - driveL G'.linG G'.cG k r) i).trans (bnd r).2.2⟩
  simp only [GData.aG, GData.bG, aL, bL]
  exact ⟨(comp 1 _).1, (comp 1 _).2.1, (comp 1 _).2.2, (comp (-1) _).1, (comp (-1) _).2.1,
    (comp (-1) _).2.2⟩

/-- **Unbounded harmonic order: every coefficient converges along kernels that are bounded and
Cauchy in `ℓ²`.** Let `Gₘ` be graded data with a fixed `ν ≠ 0` and `A_s`, arbitrary harmonic
orders `Lₘ` (unbounded allowed), kernels of the grades `g ≤ n` with square sums
`∑_h ‖K^m_{g,h}‖² ≤ κ²` (extended by `0`, `kx`), Cauchy in `ℓ²`: for every `ε > 0` there is `M`
with `∑_h ‖K^m_{g,h} − K^{m'}_{g,h}‖² ≤ ε²` for `m, m' ≥ M`, `g ≤ n`. Then `a_j(Gₘ)` and
`b_j(Gₘ)` converge for every `j ≤ n + 1` (`coeffs_uniform`: they are Cauchy). -/
@[tmio T, powerlib_foundation] theorem coeffs_tendsto_of_l2 {ν : ℝ} (hν : ν ≠ 0)
    (As : Matrix Y Y ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (n : ℕ) {G : ℕ → GData Y} (hGν : ∀ m, (G m).ν = ν) (hGA : ∀ m, (G m).As = As)
    (hK : ∀ m, ∀ g ≤ n, ∀ T : Finset ℤ, ∑ h ∈ T, ‖kx (G m) g h‖ ^ 2 ≤ κ ^ 2)
    (hC : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ m' ≥ M, ∀ g ≤ n, ∀ T : Finset ℤ,
      ∑ h ∈ T, ‖kx (G m) g h - kx (G m') g h‖ ^ 2 ≤ ε ^ 2) :
    ∀ j ≤ n + 1, (∃ a, Tendsto (fun m => (G m).aG j) atTop (𝓝 a)) ∧
      ∃ b, Tendsto (fun m => (G m).bG j) atTop (𝓝 b) := by
  intro j hj
  obtain ⟨C, hC0, hb⟩ := coeffs_uniform hν As hκ n
  have cauchy : ∀ f : GData Y → ℂ, (∀ m m' δ, 0 ≤ δ → (∀ g ≤ n, ∀ T : Finset ℤ,
      ∑ h ∈ T, ‖kx (G m) g h - kx (G m') g h‖ ^ 2 ≤ δ ^ 2) → ‖f (G m) - f (G m')‖ ≤ C * δ) →
      ∃ a, Tendsto (fun m => f (G m)) atTop (𝓝 a) := by
    intro f hf
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨M, hM⟩ := hC (ε / (C + 1)) (by positivity)
    refine ⟨M, fun m hm m' hm' => ?_⟩
    rw [dist_eq_norm]
    refine (hf m m' _ (by positivity) (hM m hm m' hm')).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨cauchy (fun H => H.aG j) fun m m' δ hδ hD => ?_,
    cauchy (fun H => H.bG j) fun m m' δ hδ hD => ?_⟩
  · exact (hb (G m) (G m') (hGν m) (hGA m) (hGν m') (hGA m') (hK m) (hK m') δ hδ hD j hj).2.2.1
  · exact (hb (G m) (G m') (hGν m) (hGA m) (hGν m') (hGA m') (hK m) (hK m') δ hδ hD j hj).2.2.2.2.2

end powerlib.ParametricResonance.CoupledUnboundedCoeffs
