import theorem.ParametricResonance.SecondOrderShift
import theorem.ParametricResonance.CombinationAveraging

/-! # Roots of a `2 × 2` slow flow and the multipliers of a perturbed two-mode cluster

`SecondOrderAveraging` reduces the monodromy at a two-mode cluster to a `2 × 2` matrix within
`O(ε³)` of `c(I + TB + (T²/2)B²)`, `B = εS₁ + ε²S₂` the slow flow. This module holds the `2 × 2`
algebra of that step: the two roots of a `2 × 2` characteristic polynomial, the modulus of
`1 + z + z²/2` for small `z` on either side of the imaginary axis, and the location of the
eigenvalues of a perturbation of `I + TB + (T²/2)B²` near the images of the roots of `B` when
the roots are separated.

Model boundary.
* `2 × 2` complex matrices with the operator norm, scalar estimates on `ℂ`; all constants are
  explicit. The cluster statements that use them (`Data.stable2_of`, `Data.unstable2_of`,
  `Data.modal_stable2`, `Data.modal_unstable2`) are in `SecondOrderAveraging`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3,
§2 conclusion 4 (the second-order threshold at a two-mode cluster); split from
`SecondOrderAveraging` to keep that module below 2000 lines.

Results.
* `exists_roots_two`, `roots_two_spec`, `det_quad` — the roots of a `2 × 2` characteristic
  polynomial and of `I + TB + (T²/2)B²`.
* `norm_quad_sq`, `norm_quad_le`, `norm_quad_ge`, `norm_quad_sub_ge`, `min_le_of_mul_le` —
  `|1 + z + z²/2|` below `1` for `Re z ≤ −a`, above `1` for `Re z ≥ a`, and separation.
* `cluster_lower`, `exists_eig_near_sep` — eigenvalues of a perturbed cluster matrix lie near the
  images of separated roots.

Corrections.
None.

Family and connection conclusions.
None: generic `2 × 2` matrix estimates.
-/

noncomputable section

namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator

/-! ### `2 × 2` second-order clusters -/

/-- The characteristic polynomial of a `2 × 2` complex matrix splits. -/
@[tmio T, powerlib_foundation] theorem exists_roots_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ y₁ y₂ : ℂ, ∀ z : ℂ,
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z - y₁) * (z - y₂) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (A.trace ^ 2 - 4 * A.det)
  refine ⟨(A.trace + s) / 2, (A.trace - s) / 2, fun z => ?_⟩
  rw [trace_fin_two, det_fin_two A] at hs
  rw [det_fin_two, trace_fin_two]
  simp [one_apply]
  linear_combination (-1 / 4 : ℂ) * hs

/-- The roots of `det(z − A)` have sum `tr A` and product `det A`. -/
@[tmio T, powerlib_foundation] theorem roots_two_spec {A : Matrix (Fin 2) (Fin 2) ℂ} {y₁ y₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z - y₁) * (z - y₂)) :
    A.trace = y₁ + y₂ ∧ A.det = y₁ * y₂ := by
  have h0 := h 0
  have h1 := h 1
  rw [det_fin_two] at h0 h1
  simp [one_apply] at h0 h1
  rw [trace_fin_two, det_fin_two]
  constructor
  · linear_combination h0 - h1
  · linear_combination h0

/-- **The eigenvalues of `c q(τB)`**, `q(x) = 1 + x + x²/2`, are `c q(τν₁)`, `c q(τν₂)` for the
eigenvalues `ν₁`, `ν₂` of a `2 × 2` matrix `B` (Cayley–Hamilton). -/
@[tmio T, powerlib_foundation] theorem det_quad {B : Matrix (Fin 2) (Fin 2) ℂ} {ν₁ ν₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = (z - ν₁) * (z - ν₂))
    (μ c τ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B))).det =
      (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)) * (μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) := by
  obtain ⟨ht, hd⟩ := roots_two_spec h
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  have e : (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)) * (μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) =
      μ ^ 2 - c * μ * (2 + τ * (ν₁ + ν₂) + ((τ * (ν₁ + ν₂)) ^ 2 - 2 * τ ^ 2 * (ν₁ * ν₂)) / 2) +
        c ^ 2 * (1 + τ * (ν₁ + ν₂) + (τ * (ν₁ + ν₂)) ^ 2 / 2 +
          τ ^ 2 * (ν₁ * ν₂) * (τ * (ν₁ + ν₂)) / 2 + (τ ^ 2 * (ν₁ * ν₂)) ^ 2 / 4) := by ring
  rw [e, ← ht, ← hd, det_fin_two]
  simp [one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `|1 + z + z²/2|² = 1 + 2x + 2x² + x|z|² + |z|⁴/4`, `x = Re z`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_sq (z : ℂ) :
    ‖1 + z + z ^ 2 / 2‖ ^ 2 =
      1 + 2 * z.re + 2 * z.re ^ 2 + z.re * ‖z‖ ^ 2 + ‖z‖ ^ 4 / 4 := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← h2]; ring
  rw [h4, h2, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]
  ring

/-- A slow-flow root with `Re z ≤ −a` gives `|q(z)| ≤ 1 − a/4` when `|z| ≤ 1/2`, `|z|⁴ ≤ 2a`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_le {z : ℂ} {a : ℝ} (hx : z.re ≤ -a)
    (hr : ‖z‖ ≤ 1 / 2) (hr4 : ‖z‖ ^ 4 ≤ 2 * a) : ‖1 + z + z ^ 2 / 2‖ ≤ 1 - a / 4 := by
  have hsq := norm_quad_sq z
  have hxr : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hx0 : z.re ≤ 0 := by nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg z) 4]
  have hxa : a ≤ 1 / 2 := by
    have := neg_abs_le z.re
    linarith
  have hr2 : z.re * ‖z‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (sq_nonneg _)
  have hxx : 2 * z.re ^ 2 ≤ -z.re := by
    rw [abs_le] at hxr
    nlinarith
  have h1 : ‖1 + z + z ^ 2 / 2‖ ^ 2 ≤ (1 - a / 4) ^ 2 := by
    rw [hsq]; nlinarith
  nlinarith [norm_nonneg (1 + z + z ^ 2 / 2)]

/-- A slow-flow root with `Re z ≥ a ≥ 0` gives `|q(z)| ≥ 1 + a/2` when `|z| ≤ 1/2`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_ge {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (hx : a ≤ z.re)
    (hr : ‖z‖ ≤ 1 / 2) : 1 + a / 2 ≤ ‖1 + z + z ^ 2 / 2‖ := by
  have hsq := norm_quad_sq z
  have hxr : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hx1 : z.re ≤ 1 / 2 := (le_abs_self _).trans (hxr.trans hr)
  have h1 : (1 + a / 2) ^ 2 ≤ ‖1 + z + z ^ 2 / 2‖ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg z.re, mul_nonneg (by linarith : (0 : ℝ) ≤ z.re) (sq_nonneg ‖z‖),
      pow_nonneg (norm_nonneg z) 4]
  nlinarith [norm_nonneg (1 + z + z ^ 2 / 2)]

/-- `q` separates: `|q(z₁) − q(z₂)| ≥ |z₁ − z₂|/2` for `|z₁|, |z₂| ≤ 1/2`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_sub_ge {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ ≤ 1 / 2)
    (h₂ : ‖z₂‖ ≤ 1 / 2) :
    ‖z₁ - z₂‖ / 2 ≤ ‖(1 + z₁ + z₁ ^ 2 / 2) - (1 + z₂ + z₂ ^ 2 / 2)‖ := by
  have e : (1 + z₁ + z₁ ^ 2 / 2) - (1 + z₂ + z₂ ^ 2 / 2) = (z₁ - z₂) * (1 + (z₁ + z₂) / 2) := by
    ring
  have hb : 1 / 2 ≤ ‖1 + (z₁ + z₂) / 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-((z₁ + z₂) / 2))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_div, Complex.norm_two] at h
    have := norm_add_le z₁ z₂
    linarith
  rw [e, norm_mul]
  nlinarith [norm_nonneg (z₁ - z₂)]

/-- If `|a − x₁| + |a − x₂| ≥ s > 0` and `|a − x₁||a − x₂| ≤ η`, one of the distances is at most
`2η/s`. -/
@[tmio T, powerlib_foundation] theorem min_le_of_mul_le {a x₁ x₂ : ℂ} {η s : ℝ} (hs : 0 < s)
    (hsum : s ≤ ‖a - x₁‖ + ‖a - x₂‖) (h : ‖(a - x₁) * (a - x₂)‖ ≤ η) :
    ‖a - x₁‖ ≤ 2 * η / s ∨ ‖a - x₂‖ ≤ 2 * η / s := by
  rw [norm_mul] at h
  rw [le_div_iff₀ hs, le_div_iff₀ hs]
  rcases le_total ‖a - x₁‖ ‖a - x₂‖ with h12 | h12
  · left; nlinarith [norm_nonneg (a - x₁)]
  · right; nlinarith [norm_nonneg (a - x₂)]


/-- **No eigenvalue outside the unit circle near a contracting second-order cluster.** For a
`2 × 2` matrix `B` with eigenvalues `ν₁`, `ν₂`, `|c| = 1`, `|q(τν_i)| ≤ 1 − κ`,
`|q(τν₁) − q(τν₂)| ≥ s` and `‖τB + (τ²/2)B²‖ ≤ Q`: every `|μ| ≥ 1` has
`‖(μ − c q(τB)) w‖ > η‖w‖` once `4(η + 2Q)η < κ s` (`det_norm_le`, `det_quad`,
`min_le_of_mul_le`). -/
@[tmio T, powerlib_foundation] theorem cluster_lower {B : Matrix (Fin 2) (Fin 2) ℂ}
    {ν₁ ν₂ c μ τ : ℂ} {κ s η Q : ℝ}
    (hB : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = (z - ν₁) * (z - ν₂))
    (hc : ‖c‖ = 1) (h₁ : ‖1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2‖ ≤ 1 - κ)
    (h₂ : ‖1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2‖ ≤ 1 - κ) (hs : 0 < s)
    (hsep : s ≤ ‖(1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2) - (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)‖)
    (hQ : ‖τ • B + (τ ^ 2 / 2) • (B * B)‖ ≤ Q) (hη : 0 ≤ η)
    (hsmall : 4 * (η + 2 * Q) * η < κ * s) (hμ : 1 ≤ ‖μ‖) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    η * ‖w‖ <
      ‖(μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B))) *ᵥ w‖ := by
  set X := τ • B + (τ ^ 2 / 2) • (B * B) with hX
  set G := μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B)) with hG
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  by_contra hcon
  rw [not_lt] at hcon
  have hGX : G = (μ - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • X := by
    rw [hG, hX, sub_smul, add_assoc, smul_add]; abel
  have hmc : ‖μ - c‖ ≤ η + Q := by
    have e : (μ - c) • w = G *ᵥ w + c • (X *ᵥ w) := by
      rw [hGX, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]; abel
    have h1 : ‖μ - c‖ * ‖w‖ ≤ (η + Q) * ‖w‖ := by
      rw [← norm_smul, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hc, one_mul, add_mul]
      exact add_le_add hcon ((linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
    exact le_of_mul_le_mul_right h1 hw0
  have hentry : ∀ i j, ‖G i j‖ ≤ η + 2 * Q := fun i j => by
    rw [hGX, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(μ - c) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ η + Q := by
      rw [norm_mul]
      have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp
      nlinarith [norm_nonneg (μ - c), norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)]
    have h2 : ‖c * X i j‖ ≤ Q := by
      rw [norm_mul, hc, one_mul]; exact (LTI.entry_le_opNorm X i j).trans hQ
    linarith
  have hdet : ‖G.det‖ ≤ 2 * (η + 2 * Q) * η := by
    have h := BlockAveraging.det_norm_le G w hentry
    have h2 : ‖G.det‖ * ‖w‖ ≤ 2 * (η + 2 * Q) * η * ‖w‖ := by
      calc ‖G.det‖ * ‖w‖ ≤ 2 * (η + 2 * Q) * ‖G *ᵥ w‖ := h
        _ ≤ 2 * (η + 2 * Q) * (η * ‖w‖) := mul_le_mul_of_nonneg_left hcon (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hw0
  rw [hG, det_quad hB] at hdet
  have hsum : s ≤ ‖μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)‖ +
      ‖μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)‖ := by
    refine hsep.trans ?_
    have e : (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2) - (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2) =
        c⁻¹ * ((μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) -
          (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2))) := by
      have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero
      field_simp; ring
    rw [e, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hfin : ∀ q : ℂ, ‖q‖ ≤ 1 - κ → ‖μ - c * q‖ ≤ 2 * (2 * (η + 2 * Q) * η) / s → False :=
    fun q hq hd => by
      have h1 : ‖μ‖ ≤ ‖c * q‖ + ‖μ - c * q‖ := by
        have := norm_add_le (c * q) (μ - c * q)
        rwa [add_sub_cancel] at this
      rw [norm_mul, hc, one_mul] at h1
      have h2 : 2 * (2 * (η + 2 * Q) * η) / s < κ := by
        rw [div_lt_iff₀ hs]; linarith
      linarith
  rcases min_le_of_mul_le hs hsum hdet with h | h
  · exact hfin _ h₁ h
  · exact hfin _ h₂ h

/-- **An eigenvalue near a separated root.** If `det(z − P₀) = (z − x₁)(z − x₂)`,
`|x₁ − x₂| ≥ s`, the entries of `x₁ − P₀` are at most `a` and those of `P − P₀` at most `e`
with `4e ≤ s`, then `P` has an eigenvalue `y` with `|x₁ − y| ≤ 4(4ae + 2e²)/s`
(`Averaging.det_add_sub_le`, the trace, `min_le_of_mul_le`). -/
@[tmio T, powerlib_foundation] theorem exists_eig_near_sep {P P₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {x₁ x₂ : ℂ} {a e s : ℝ}
    (h0 : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀).det = (z - x₁) * (z - x₂))
    (ha : ∀ i j, ‖(x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀) i j‖ ≤ a)
    (he : ∀ i j, ‖(P - P₀) i j‖ ≤ e) (hs : 0 < s) (hsep : s ≤ ‖x₁ - x₂‖) (hse : 4 * e ≤ s) :
    ∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det = 0 ∧
      ‖x₁ - y‖ ≤ 4 * (4 * a * e + 2 * e ^ 2) / s := by
  obtain ⟨y₁, y₂, hy⟩ := exists_roots_two P
  obtain ⟨htP, -⟩ := roots_two_spec hy
  obtain ⟨htP₀, -⟩ := roots_two_spec h0
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he 0 0)
  have hdet : ‖(x₁ - y₁) * (x₁ - y₂)‖ ≤ 4 * a * e + 2 * e ^ 2 := by
    rw [← hy]
    have h := Averaging.det_add_sub_le (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀) (-(P - P₀)) ha
      (fun i j => by rw [Matrix.neg_apply, norm_neg]; exact he i j)
    rw [h0, sub_self, zero_mul, sub_zero] at h
    rwa [show x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀ + -(P - P₀) =
      x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P by abel] at h
  have htr : ‖P.trace - P₀.trace‖ ≤ 2 * e := by
    rw [trace_fin_two, trace_fin_two]
    have e1 := he 0 0
    have e2 := he 1 1
    rw [Matrix.sub_apply] at e1 e2
    calc ‖P 0 0 + P 1 1 - (P₀ 0 0 + P₀ 1 1)‖ = ‖(P 0 0 - P₀ 0 0) + (P 1 1 - P₀ 1 1)‖ := by
          congr 1; ring
      _ ≤ ‖P 0 0 - P₀ 0 0‖ + ‖P 1 1 - P₀ 1 1‖ := norm_add_le _ _
      _ ≤ 2 * e := by linarith
  have hsum : s / 2 ≤ ‖x₁ - y₁‖ + ‖x₁ - y₂‖ := by
    have e1 : x₁ - x₂ = (x₁ - y₁) + (x₁ - y₂) + (P.trace - P₀.trace) := by
      rw [htP, htP₀]; ring
    have h1 : ‖x₁ - x₂‖ ≤ ‖x₁ - y₁‖ + ‖x₁ - y₂‖ + 2 * e := by
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) htr)
    linarith
  have hdy : ∀ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det = 0 ↔ y = y₁ ∨ y = y₂ :=
    fun y => by rw [hy, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rcases min_le_of_mul_le (by positivity) hsum hdet with h | h
  · refine ⟨y₁, (hdy y₁).2 (Or.inl rfl), h.trans_eq ?_⟩
    field_simp; ring
  · refine ⟨y₂, (hdy y₂).2 (Or.inr rfl), h.trans_eq ?_⟩
    field_simp; ring

end powerlib.ParametricResonance.SecondOrderAveraging
