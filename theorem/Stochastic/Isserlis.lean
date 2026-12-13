import theorem.Stochastic.QuadVariation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance

/-! # Gaussian fourth moments: the Isserlis (Wick) formula

For a centred Gaussian process `X` (every finite family `(X_s)` jointly Gaussian, `E X_s = 0`)
with covariances `C_{st} = Cov(X_s, X_t)`, the fourth moments are determined by the covariances:
`E[X_a X_b X_c X_d] = C_{ab} C_{cd} + C_{ac} C_{bd} + C_{ad} C_{bc}` (`isserlis`). Hence the
covariance of two products is `Cov(X_a X_b, X_c X_d) = C_{ac} C_{bd} + C_{ad} C_{bc}`
(`covariance_mul_mul`), and a quadratic form `Σ A_{ij} X_i X_j` of a centred Gaussian vector with
symmetric `A` has variance `2 tr((A C)²)` (`variance_quadForm`). These identities are what turns
covariance decay into the short-memory bounds of record estimators (products of samples).

Scope.
* Real Gaussian processes in Mathlib's sense (`IsGaussianProcess`: all finite-dimensional laws
  Gaussian, degenerate laws included), on an arbitrary index type, centred; a Gaussian vector is
  the case of a finite index type. Third moments vanish (`integral_mul_mul_eq_zero`), so the
  product covariances of an uncentred process `μ + X` carry the explicit mean terms of
  `covariance_mul_mul_add`.
* Route: every linear combination `Y = Σ_r c_r X_{s_r}` is a centred real Gaussian, so
  `E Y⁴ = 3 (Var Y)²` (`QV.integral_pow_four_of_hasLaw`); the polarization identity
  `192 y₀y₁y₂y₃ = Σ_{b,c,d = ±1} b c d (y₀ + b y₁ + c y₂ + d y₃)⁴` then recovers the mixed moment
  from eight such fourth powers. No characteristic-function expansion is needed.
* Generic probability; no model.

Source: L. Isserlis, "On a formula for the product-moment coefficient of any order of a normal
frequency distribution in any number of variables", Biometrika 12 (1918); G. C. Wick, Phys. Rev.
80 (1950); S. Janson, *Gaussian Hilbert Spaces* (1997), Thm. 1.28. Used for the record estimators
of ambient (noise-driven) data, IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023)
§3.6, and the ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026).

Results.
* `integral_pow_four_linComb` — `E (Σ_r c_r X_{s_r})⁴ = 3 (Σ_{r,q} c_r c_q C_{s_r s_q})²`.
* `isserlis` — `E[X_a X_b X_c X_d] = C_{ab} C_{cd} + C_{ac} C_{bd} + C_{ad} C_{bc}`.
* `memLp_mul` — products of two values are square integrable.
* `covariance_mul_mul` — `Cov(X_a X_b, X_c X_d) = C_{ac} C_{bd} + C_{ad} C_{bc}`;
  `variance_mul` — `Var(X_a X_b) = C_{aa} C_{bb} + C_{ab}²`.
* `variance_quadForm` — `Var(Σ_{i,j} A_{ij} X_i X_j) = 2 tr((A C)²)` for symmetric `A`.
* `integral_pow_three_of_hasLaw`, `integral_mul_mul_eq_zero`, `covariance_mul_eval_eq_zero` —
  odd (third) moments vanish.
* `covariance_mul_mul_add` — `Cov((μ_a + X_a)(μ_b + X_b), (μ_c + X_c)(μ_d + X_d))` with the mean
  terms.
-/

noncomputable section
namespace powerlib.Stochastic.Isserlis

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : S → Ω → ℝ}

/-- A centred real Gaussian has the law `N(0, Var Y)`. -/
@[tmio T, powerlib_foundation] private theorem hasLaw_of_hasGaussianLaw {Y : Ω → ℝ}
    (hY : HasGaussianLaw Y P) (h0 : P[Y] = 0) :
    HasLaw Y (gaussianReal 0 Var[Y; P].toNNReal) P :=
  ⟨hY.aemeasurable, by rw [hY.map_eq_gaussianReal, h0]⟩

/-- A finite linear combination of values of a centred Gaussian process is a centred Gaussian. -/
@[tmio T, powerlib_foundation] private theorem hasLaw_linComb {ι : Type*} [Fintype ι]
    (hX : IsGaussianProcess X P) (h0 : ∀ s, P[X s] = 0) (s : ι → S) (c : ι → ℝ) :
    HasLaw (fun ω => ∑ r, c r * X (s r) ω)
      (gaussianReal 0 Var[fun ω => ∑ r, c r * X (s r) ω; P].toNNReal) P := by
  have := hX.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω => ∑ r, c r * X (s r) ω) P := by
    have h := ((hX.comp_right s).smul c).hasGaussianLaw_fun_sum (I := Finset.univ)
    simpa [smul_eq_mul] using h
  refine hasLaw_of_hasGaussianLaw hG ?_
  have hint : ∀ r, Integrable (fun ω => c r * X (s r) ω) P := fun r =>
    ((hX.hasGaussianLaw_eval (s r)).integrable).const_mul (c r)
  rw [integral_finsetSum _ fun r _ => hint r]
  simp [integral_const_mul, h0]

/-- **Fourth moment of a linear combination**: for a centred Gaussian process,
`E (Σ_r c_r X_{s_r})⁴ = 3 (Σ_{r,q} c_r c_q Cov(X_{s_r}, X_{s_q}))²`. -/
@[tmio T, powerlib_foundation] theorem integral_pow_four_linComb {ι : Type*} [Fintype ι]
    (hX : IsGaussianProcess X P) (h0 : ∀ s, P[X s] = 0) (s : ι → S) (c : ι → ℝ) :
    ∫ ω, (∑ r, c r * X (s r) ω) ^ 4 ∂P =
      3 * (∑ r, ∑ q, c r * c q * cov[X (s r), X (s q); P]) ^ 2 := by
  have := hX.isProbabilityMeasure
  rw [QV.integral_pow_four_of_hasLaw (hasLaw_linComb hX h0 s c),
    Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hm : ∀ r, MemLp (fun ω => c r * X (s r) ω) 2 P := fun r =>
    (hX.hasGaussianLaw_eval (s r)).memLp_two.const_mul (c r)
  rw [variance_fun_sum' fun r _ => hm r]
  congr 2
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The polarization identity `192 y₀y₁y₂y₃ = Σ_{b,c,d = ±1} b c d (y₀ + b y₁ + c y₂ + d y₃)⁴`. -/
@[tmio T, powerlib_foundation] private theorem polarization (y : Fin 4 → ℝ) :
    y 0 * y 1 * y 2 * y 3 = 192⁻¹ * ∑ b ∈ ({1, -1} : Finset ℝ), ∑ c ∈ ({1, -1} : Finset ℝ),
      ∑ d ∈ ({1, -1} : Finset ℝ), b * c * d * (∑ r, ![1, b, c, d] r * y r) ^ 4 := by
  have h : (1 : ℝ) ≠ -1 := by norm_num
  simp only [Finset.sum_pair h, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Isserlis' (Wick's) theorem** for four values of a centred Gaussian process:
`E[X_a X_b X_c X_d] = C_{ab} C_{cd} + C_{ac} C_{bd} + C_{ad} C_{bc}`, `C_{st} = Cov(X_s, X_t)`. -/
@[tmio T, powerlib_foundation] theorem isserlis (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b c d : S) :
    ∫ ω, X a ω * X b ω * X c ω * X d ω ∂P =
      cov[X a, X b; P] * cov[X c, X d; P] + cov[X a, X c; P] * cov[X b, X d; P] +
        cov[X a, X d; P] * cov[X b, X c; P] := by
  have := hX.isProbabilityMeasure
  set s : Fin 4 → S := ![a, b, c, d] with hs
  have hpt : ∀ ω, X a ω * X b ω * X c ω * X d ω = 192⁻¹ * ∑ e ∈ ({1, -1} : Finset ℝ),
      ∑ f ∈ ({1, -1} : Finset ℝ), ∑ g ∈ ({1, -1} : Finset ℝ),
        e * f * g * (∑ r, ![1, e, f, g] r * X (s r) ω) ^ 4 := fun ω =>
    polarization fun r => X (s r) ω
  have hint : ∀ e f g : ℝ, Integrable (fun ω => e * f * g * (∑ r, ![1, e, f, g] r *
      X (s r) ω) ^ 4) P := fun e f g =>
    (QV.integrable_pow_of_hasLaw (hasLaw_linComb hX h0 s ![1, e, f, g]) 4).const_mul _
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ =>
    integrable_finsetSum _ fun g _ => hint e f g]
  simp_rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => hint _ f g]
  simp_rw [integral_finsetSum _ fun g _ => hint _ _ g, integral_const_mul,
    integral_pow_four_linComb hX h0 s]
  have h : (1 : ℝ) ≠ -1 := by norm_num
  have hba : cov[X b, X a; P] = cov[X a, X b; P] := covariance_comm _ _
  have hca : cov[X c, X a; P] = cov[X a, X c; P] := covariance_comm _ _
  have hda : cov[X d, X a; P] = cov[X a, X d; P] := covariance_comm _ _
  have hcb : cov[X c, X b; P] = cov[X b, X c; P] := covariance_comm _ _
  have hdb : cov[X d, X b; P] = cov[X b, X d; P] := covariance_comm _ _
  have hdc : cov[X d, X c; P] = cov[X c, X d; P] := covariance_comm _ _
  simp only [Finset.sum_pair h, Fin.sum_univ_four, hs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hba, hca, hda,
    hcb, hdb, hdc]
  ring

/-- **Products of two values are square integrable**: `X_a X_b ∈ L²` (from
`X_a X_b = ((X_a + X_b)² − (X_a − X_b)²)/4` and Gaussian fourth moments). -/
@[tmio T, powerlib_foundation] theorem memLp_mul (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b : S) : MemLp (fun ω => X a ω * X b ω) 2 P := by
  have hp := QV.memLp_sq_of_hasLaw (hasLaw_linComb hX h0 ![a, b] ![1, 1])
  have hm := QV.memLp_sq_of_hasLaw (hasLaw_linComb hX h0 ![a, b] ![1, -1])
  refine ((hp.sub hm).const_mul 4⁻¹).congr_norm
    ((hX.aemeasurable a).mul (hX.aemeasurable b)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- The mean of a product of two values is their covariance: `E[X_a X_b] = C_{ab}`. -/
@[tmio T, powerlib_foundation] private theorem integral_mul_eq_cov (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b : S) : ∫ ω, X a ω * X b ω ∂P = cov[X a, X b; P] := by
  have := hX.isProbabilityMeasure
  rw [covariance_eq_sub (hX.hasGaussianLaw_eval a).memLp_two (hX.hasGaussianLaw_eval b).memLp_two,
    h0, h0, mul_zero, sub_zero]
  rfl

/-- **Covariance of two products** of a centred Gaussian process:
`Cov(X_a X_b, X_c X_d) = C_{ac} C_{bd} + C_{ad} C_{bc}`. -/
@[tmio T, powerlib_foundation] theorem covariance_mul_mul (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b c d : S) :
    cov[fun ω => X a ω * X b ω, fun ω => X c ω * X d ω; P] =
      cov[X a, X c; P] * cov[X b, X d; P] + cov[X a, X d; P] * cov[X b, X c; P] := by
  have := hX.isProbabilityMeasure
  rw [covariance_eq_sub (memLp_mul hX h0 a b) (memLp_mul hX h0 c d)]
  have e : (fun ω => X a ω * X b ω) * (fun ω => X c ω * X d ω) =
      fun ω => X a ω * X b ω * X c ω * X d ω := by
    funext ω; simp only [Pi.mul_apply]; ring
  rw [e, isserlis hX h0, integral_mul_eq_cov hX h0, integral_mul_eq_cov hX h0]
  ring

/-- `Var(X_a X_b) = C_{aa} C_{bb} + C_{ab}²` for a centred Gaussian process. -/
@[tmio T, powerlib_foundation] theorem variance_mul (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b : S) :
    Var[fun ω => X a ω * X b ω; P] =
      cov[X a, X a; P] * cov[X b, X b; P] + cov[X a, X b; P] ^ 2 := by
  rw [← covariance_self (X := fun ω => X a ω * X b ω)
    ((hX.aemeasurable a).mul (hX.aemeasurable b)), covariance_mul_mul hX h0,
    covariance_comm (X b) (X a)]
  ring

/-- **Variance of a Gaussian quadratic form.** For a centred Gaussian vector `X = (X_i)_{i ∈ ι}`
with covariance matrix `C_{ij} = Cov(X_i, X_j)` and a symmetric matrix `A`,
`Var(Σ_{i,j} A_{ij} X_i X_j) = 2 tr((A C)²)`. -/
@[tmio T, powerlib_foundation] theorem variance_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) (h0 : ∀ i, P[X i] = 0) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    Var[fun ω => ∑ i, ∑ j, A i j * X i ω * X j ω; P] =
      2 * Matrix.trace ((A * Matrix.of fun i j => cov[X i, X j; P]) ^ 2) := by
  have := hX.isProbabilityMeasure
  set C : ι → ι → ℝ := fun i j => cov[X i, X j; P] with hCdef
  have hC : ∀ i j, C j i = C i j := fun i j => covariance_comm _ _
  have hAs : ∀ i j, A j i = A i j := fun i j => by
    conv_rhs => rw [← hA]
    rfl
  have e : (fun ω => ∑ i, ∑ j, A i j * X i ω * X j ω) =
      fun ω => ∑ p ∈ (Finset.univ : Finset (ι × ι)), A p.1 p.2 * (X p.1 ω * X p.2 ω) := by
    funext ω
    rw [Finset.univ_product_univ.symm, Finset.sum_product]
    simp only [mul_assoc]
  have hm : ∀ p ∈ (Finset.univ : Finset (ι × ι)),
      MemLp (fun ω => A p.1 p.2 * (X p.1 ω * X p.2 ω)) 2 P := fun p _ =>
    (memLp_mul hX h0 p.1 p.2).const_mul _
  have hcov : ∀ p q : ι × ι, cov[fun ω => A p.1 p.2 * (X p.1 ω * X p.2 ω),
      fun ω => A q.1 q.2 * (X q.1 ω * X q.2 ω); P] =
      A q.1 q.2 * (A p.1 p.2 * (C p.1 q.1 * C p.2 q.2 + C p.1 q.2 * C p.2 q.1)) := fun p q => by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_mul_mul hX h0]
    ring
  rw [e, variance_fun_sum' hm]
  simp only [hcov]
  rw [Finset.univ_product_univ.symm, Finset.sum_product]
  simp only [Finset.sum_product]
  have htr : Matrix.trace ((A * Matrix.of C) ^ 2) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * C j k * (A k l * C l i) := by
    simp only [Matrix.trace, sq, Matrix.mul_apply, Matrix.diag_apply, Matrix.of_apply,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, A k l * (A i j * (C i l * C j k)) =
      Matrix.trace ((A * Matrix.of C) ^ 2) := by
    rw [htr]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hC l i]; ring
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, A k l * (A i j * (C i k * C j l)) =
      Matrix.trace ((A * Matrix.of C) ^ 2) := by
    rw [htr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hAs j i, hC i l]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  ring

/-! ## Odd moments and uncentred products -/

/-- **Odd moment of a centred Gaussian**: `E Y³ = 0` for `Y ~ N(0, v)` (the law is symmetric,
`gaussianReal_map_neg`). -/
@[tmio T, powerlib_foundation] theorem integral_pow_three_of_hasLaw {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) : ∫ ω, Y ω ^ 3 ∂P = 0 := by
  have := hY.integral_comp (f := fun x : ℝ => x ^ 3) (by fun_prop)
  simp only [Function.comp_def] at this
  rw [this]
  have hneg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : ∫ x, x ^ 3 ∂(gaussianReal 0 v) = ∫ x, (-x) ^ 3 ∂(gaussianReal 0 v) := by
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h3 : ∫ x, (-x) ^ 3 ∂(gaussianReal 0 v) = -∫ x, x ^ 3 ∂(gaussianReal 0 v) := by
    rw [← integral_neg]; congr 1; funext x; ring
  linarith

/-- The polarization identity `24 y₀y₁y₂ = Σ_{b,c = ±1} b c (y₀ + b y₁ + c y₂)³`. -/
@[tmio T, powerlib_foundation] private theorem polarization_three (y : Fin 3 → ℝ) :
    y 0 * y 1 * y 2 = 24⁻¹ * ∑ b ∈ ({1, -1} : Finset ℝ), ∑ c ∈ ({1, -1} : Finset ℝ),
      b * c * (∑ r, ![1, b, c] r * y r) ^ 3 := by
  have h : (1 : ℝ) ≠ -1 := by norm_num
  simp only [Finset.sum_pair h, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Third moments of a centred Gaussian process vanish**: `E[X_a X_b X_c] = 0`. -/
@[tmio T, powerlib_foundation] theorem integral_mul_mul_eq_zero (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b c : S) : ∫ ω, X a ω * X b ω * X c ω ∂P = 0 := by
  have := hX.isProbabilityMeasure
  set s : Fin 3 → S := ![a, b, c] with hs
  have hpt : ∀ ω, X a ω * X b ω * X c ω = 24⁻¹ * ∑ e ∈ ({1, -1} : Finset ℝ),
      ∑ f ∈ ({1, -1} : Finset ℝ), e * f * (∑ r, ![1, e, f] r * X (s r) ω) ^ 3 := fun ω =>
    polarization_three fun r => X (s r) ω
  have hint : ∀ e f : ℝ, Integrable (fun ω => e * f * (∑ r, ![1, e, f] r *
      X (s r) ω) ^ 3) P := fun e f =>
    (QV.integrable_pow_of_hasLaw (hasLaw_linComb hX h0 s ![1, e, f]) 3).const_mul _
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ =>
    hint e f]
  simp_rw [integral_finsetSum _ fun f _ => hint _ f, integral_const_mul,
    integral_pow_three_of_hasLaw (hasLaw_linComb hX h0 s _)]
  simp


/-- `Cov(X_a X_b, X_c) = 0` for a centred Gaussian process. -/
@[tmio T, powerlib_foundation] theorem covariance_mul_eval_eq_zero (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (a b c : S) : cov[fun ω => X a ω * X b ω, X c; P] = 0 := by
  have := hX.isProbabilityMeasure
  rw [covariance_eq_sub (memLp_mul hX h0 a b) (hX.hasGaussianLaw_eval c).memLp_two]
  have e : (fun ω => X a ω * X b ω) * X c = fun ω => X a ω * X b ω * X c ω := rfl
  rw [e, integral_mul_mul_eq_zero hX h0, h0, mul_zero, sub_zero]

/-- **Covariance of two uncentred products.** For `Y_s = μ_s + X_s` with `X` a centred Gaussian
process and a deterministic mean `μ`:
`Cov(Y_a Y_b, Y_c Y_d) = C_ac C_bd + C_ad C_bc + μ_a μ_c C_bd + μ_a μ_d C_bc + μ_b μ_c C_ad
+ μ_b μ_d C_ac`. -/
@[tmio T, powerlib_foundation] theorem covariance_mul_mul_add (hX : IsGaussianProcess X P)
    (h0 : ∀ s, P[X s] = 0) (μ : S → ℝ) (a b c d : S) :
    cov[fun ω => (μ a + X a ω) * (μ b + X b ω), fun ω => (μ c + X c ω) * (μ d + X d ω); P] =
      cov[X a, X c; P] * cov[X b, X d; P] + cov[X a, X d; P] * cov[X b, X c; P] +
        μ a * μ c * cov[X b, X d; P] + μ a * μ d * cov[X b, X c; P] +
        μ b * μ c * cov[X a, X d; P] + μ b * μ d * cov[X a, X c; P] := by
  have := hX.isProbabilityMeasure
  have hL : ∀ s, MemLp (X s) 2 P := fun s => (hX.hasGaussianLaw_eval s).memLp_two
  have hcL : ∀ (k : ℝ) s, MemLp (fun ω => k * X s ω) 2 P := fun k s => (hL s).const_mul k
  set U : Ω → ℝ := fun ω => X a ω * X b ω
  set V : Ω → ℝ := fun ω => X c ω * X d ω
  have hU : MemLp U 2 P := memLp_mul hX h0 a b
  have hV : MemLp V 2 P := memLp_mul hX h0 c d
  have e1 : (fun ω => (μ a + X a ω) * (μ b + X b ω)) = fun ω =>
      (U + ((fun ω => μ a * X b ω) + fun ω => μ b * X a ω)) ω + μ a * μ b := by
    funext ω; simp only [U, Pi.add_apply]; ring
  have e2 : (fun ω => (μ c + X c ω) * (μ d + X d ω)) = fun ω =>
      (V + ((fun ω => μ c * X d ω) + fun ω => μ d * X c ω)) ω + μ c * μ d := by
    funext ω; simp only [V, Pi.add_apply]; ring
  have hA := (hcL (μ a) b).add (hcL (μ b) a)
  have hB := (hcL (μ c) d).add (hcL (μ d) c)
  rw [e1, e2, covariance_add_const_left ((hU.add hA).integrable one_le_two),
    covariance_add_const_right ((hV.add hB).integrable one_le_two),
    covariance_add_left hU hA (hV.add hB), covariance_add_right hU hV hB,
    covariance_add_right hU (hcL _ d) (hcL _ c),
    covariance_add_left (hcL _ b) (hcL _ a) (hV.add hB),
    covariance_add_right (hcL _ b) hV hB, covariance_add_right (hcL _ a) hV hB,
    covariance_add_right (hcL _ b) (hcL _ d) (hcL _ c),
    covariance_add_right (hcL _ a) (hcL _ d) (hcL _ c)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  have z1 := covariance_mul_eval_eq_zero hX h0 a b c
  have z2 := covariance_mul_eval_eq_zero hX h0 a b d
  have z3 := covariance_mul_eval_eq_zero hX h0 c d a
  have z4 := covariance_mul_eval_eq_zero hX h0 c d b
  rw [covariance_comm (X b) V, covariance_comm (X a) V]
  simp only [U, V] at *
  rw [z1, z2, z3, z4, covariance_mul_mul hX h0]
  ring

end Isserlis
end powerlib.Stochastic
