import theorem.ParametricResonance.BlockMargin

/-! # The eigenprojection of the critical multiplier in the block setting

`BlockMargin.block_margin` locates the critical multiplier `μ_c` of a block monodromy
`Φ = [[P, Q], [R, S]]` (`P = −(I + εT M_s) + O(ε²)`, `Q, R = O(ε)`, `S = E + O(ε)`, `ρ(E) < 1`)
within `Kε²` of `−1 − εTλ`, `λ` the larger real eigenvalue of the slow matrix `M_s`. This file
proves the eigenvector statement behind it: the spectral projection `v w/(w v)` of a multiplier
`μ` with `|μ − (−1 − εTλ)| ≤ K₀ε²` is `O(ε)`-close to the projection on the slow eigenvector of
`M_s` in the critical plane, tested against every bounded matrix `G`:
`|(w G v)/(w v) − tr(G₁₁ (M_s − λ₂ I))/(λ − λ₂)| ≤ Kε`, `λ₂ = tr M_s − λ`
(`block_eigenprojection`). `(M_s − λ₂ I)/(λ − λ₂)` is the eigenprojection of `M_s` for `λ`, so
the right and left eigenvectors of `μ` are, to `O(ε)`, the slow eigenvectors of `M_s` padded by
zero; the internal gap of the cluster at `−1` is only `εT(λ − λ₂)`, and the bound holds with one
constant for all `M_s`, `λ` with `‖M_s‖, |λ| ≤ B` and gap `2λ − tr M_s ≥ g`.

The proof: the stable components satisfy `v₂ = (μ − S)⁻¹ R v₁`, `w₂ = w₁ Q (μ − S)⁻¹` with
`‖(μ − S)⁻¹‖` bounded uniformly for `|μ|` near `1` (`BlockBoundary.inv_bound_of_pow` after
rescaling by `|μ|`), so `v₂, w₂ = O(ε)`; then `N = P − μ I = εT(λ − M_s) + O(ε²)` has
`N v₁, w₁ N = O(ε²)`, and the `2 × 2` identity
`(w₁ G v₁) tr N − (w₁ v₁)(tr G tr N − tr(G N)) = Σ g_ij(…)`, linear in `N v₁` and `w₁ N`, gives
both the lower bound `|w₁ v₁| ≥ c (Σ|w₁ᵢ|) ‖v₁‖` and the projection formula with
`tr G − tr(G N)/tr N = tr(G₁₁(M_s − λ₂))/(λ − λ₂) + O(ε)`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` with the operator `L∞` norm; complex right and left
  eigenvectors `v`, `w` of the complexified `Φ` for a real eigenvalue `μ`, `w v ≠ 0`; right
  vectors in the sup norm, left vectors in `ℓ¹`; for all small `ε > 0` with an existential `K`
  (depending on `T, B, g, C, K₀` and, through the stable-block constants, on `E`).
* The multiplier is any real eigenvalue within `K₀ε²` of `−1 − εTλ`, in particular the critical
  multiplier of `BlockMargin.block_margin`; its simplicity is not used. The regime is that of
  `block_margin`: real, distinct slow exponents with gap `≥ g`.
* No model family.

Source: wave-14 brief H4b, item 2 (the eigenvector bound named open in
`MarginDerivative`); Kato, *Perturbation Theory for Linear Operators*, Ch. II §1–2 (eigenprojections
and the reduction process); Stewart–Sun, *Matrix Perturbation Theory*, Ch. V;
`BlockMargin.block_margin`, `BlockBoundary.stable_block_data`, `BlockBoundary.inv_bound_of_pow`,
`BlockAveraging.norm_toBlocks_le`.

Results.
* `block_eigenprojection` — `(w G v)/(w v) = tr(G₁₁(M_s − λ₂ I))/(λ − λ₂) + O(ε)`, uniformly.
* `abs_trace_proj_le` — the bound `|tr(G(M_s − λ₂ I))/(λ − λ₂)| ≤ 2B + 8B²/g` on the slow
  eigenprojection.

Corrections.
None: an extension (the eigenvector companion of `BlockMargin.block_margin`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockEigenprojection

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator

/-- `|u ⬝ᵥ y| ≤ (Σᵢ |uᵢ|) ‖y‖`. -/
@[tmio T, powerlib_foundation] private theorem norm_dotProduct_le_sum' {ι : Type*} [Fintype ι]
    (u y : ι → ℂ) :
    ‖u ⬝ᵥ y‖ ≤ (∑ i, ‖u i‖) * ‖y‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _)

/-- `Σⱼ |(u M)ⱼ| ≤ (Σᵢ |uᵢ|) ‖M‖` (operator `L∞` norm, rectangular `M`). -/
@[tmio T, powerlib_foundation] private theorem sum_norm_vecMul_le' {m n : Type*} [Fintype m]
    [Fintype n] (u : m → ℂ)
    (M : Matrix m n ℂ) : ∑ j, ‖(u ᵥ* M) j‖ ≤ (∑ i, ‖u i‖) * ‖M‖ := by
  have hrow : ∀ i, ∑ j, ‖M i j‖ ≤ ‖M‖ := by
    intro i
    have h := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
    rw [Matrix.linfty_opNorm_def]
    have h' := NNReal.coe_le_coe.2 h
    push_cast at h'
    exact h'
  calc ∑ j, ‖(u ᵥ* M) j‖ ≤ ∑ j, ∑ i, ‖u i‖ * ‖M i j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [vecMul, dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp
    _ = ∑ i, ‖u i‖ * ∑ j, ‖M i j‖ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, ‖u i‖ * ‖M‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- The entry defects of the `2 × 2` adjugate identity are linear in `N v` and `w N`:
`|wᵢ vⱼ tr N − (w v) adj(N)ⱼᵢ| ≤ ‖v‖ Σ|(w N)ₖ| + (Σ|wₖ|) ‖N v‖`. -/
@[tmio T, powerlib_foundation] private theorem two_entry (N : Matrix (Fin 2) (Fin 2) ℂ)
    (v w : Fin 2 → ℂ) (i j : Fin 2) :
    ‖w i * v j * N.trace - (w ⬝ᵥ v) * ((if i = j then N.trace else 0) - N j i)‖ ≤
      ‖v‖ * (‖(w ᵥ* N) 0‖ + ‖(w ᵥ* N) 1‖) + (‖w 0‖ + ‖w 1‖) * ‖N *ᵥ v‖ := by
  set r := N *ᵥ v with hr
  set s := w ᵥ* N with hs
  have hr0 : r 0 = N 0 0 * v 0 + N 0 1 * v 1 := by simp [hr, mulVec, dotProduct, Fin.sum_univ_two]
  have hr1 : r 1 = N 1 0 * v 0 + N 1 1 * v 1 := by simp [hr, mulVec, dotProduct, Fin.sum_univ_two]
  have hs0 : s 0 = w 0 * N 0 0 + w 1 * N 1 0 := by simp [hs, vecMul, dotProduct, Fin.sum_univ_two]
  have hs1 : s 1 = w 0 * N 0 1 + w 1 * N 1 1 := by simp [hs, vecMul, dotProduct, Fin.sum_univ_two]
  have htr : N.trace = N 0 0 + N 1 1 := Matrix.trace_fin_two N
  have hwv : w ⬝ᵥ v = w 0 * v 0 + w 1 * v 1 := by simp [dotProduct, Fin.sum_univ_two]
  have bv := norm_le_pi_norm v
  have br := norm_le_pi_norm r
  have key : ∀ (a b c d : ℂ), ‖a‖ ≤ ‖v‖ → ‖b‖ ≤ ‖s 0‖ + ‖s 1‖ → ‖c‖ ≤ ‖w 0‖ + ‖w 1‖ →
      ‖d‖ ≤ ‖r‖ → ‖a * b‖ + ‖c * d‖ ≤ ‖v‖ * (‖s 0‖ + ‖s 1‖) + (‖w 0‖ + ‖w 1‖) * ‖r‖ := by
    intro a b c d ha hb hc hd
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul hc hd (norm_nonneg _) (by positivity))
  have l0 : ‖s 0‖ ≤ ‖s 0‖ + ‖s 1‖ := le_add_of_nonneg_right (norm_nonneg _)
  have l1 : ‖s 1‖ ≤ ‖s 0‖ + ‖s 1‖ := le_add_of_nonneg_left (norm_nonneg _)
  have m0 : ‖w 0‖ ≤ ‖w 0‖ + ‖w 1‖ := le_add_of_nonneg_right (norm_nonneg _)
  have m1 : ‖w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := le_add_of_nonneg_left (norm_nonneg _)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true,
    ite_false, Fin.zero_ne_one, one_ne_zero]
  · have e : w 0 * v 0 * N.trace - w ⬝ᵥ v * (N.trace - N 0 0) = v 0 * s 0 - w 1 * r 1 := by
      rw [hr1, hs0, htr, hwv]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (key _ _ _ _ (bv 0) l0 m1 (br 1))
  · have e : w 0 * v 1 * N.trace - w ⬝ᵥ v * (0 - N 1 0) = v 1 * s 0 + w 0 * r 1 := by
      rw [hr1, hs0, htr, hwv]; ring
    rw [e]
    exact (norm_add_le _ _).trans (key _ _ _ _ (bv 1) l0 m0 (br 1))
  · have e : w 1 * v 0 * N.trace - w ⬝ᵥ v * (0 - N 0 1) = v 0 * s 1 + w 1 * r 0 := by
      rw [hr0, hs1, htr, hwv]; ring
    rw [e]
    exact (norm_add_le _ _).trans (key _ _ _ _ (bv 0) l1 m1 (br 0))
  · have e : w 1 * v 1 * N.trace - w ⬝ᵥ v * (N.trace - N 1 1) = v 1 * s 1 - w 0 * r 0 := by
      rw [hr0, hs1, htr, hwv]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (key _ _ _ _ (bv 1) l1 m0 (br 0))

/-- `(w G v) tr N − (w v)(tr G tr N − tr(G N)) = Σᵢⱼ gᵢⱼ (wᵢ vⱼ tr N − (w v) adj(N)ⱼᵢ)` for
`2 × 2` matrices (`adj N = tr N · I − N`). -/
@[tmio T, powerlib_foundation] private theorem two_sum (N G : Matrix (Fin 2) (Fin 2) ℂ)
    (v w : Fin 2 → ℂ) :
    (w ⬝ᵥ (G *ᵥ v)) * N.trace - (w ⬝ᵥ v) * (G.trace * N.trace - (G * N).trace) =
      ∑ i, ∑ j, G i j * (w i * v j * N.trace -
        (w ⬝ᵥ v) * ((if i = j then N.trace else 0) - N j i)) := by
  simp [dotProduct, mulVec, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring


/-- The resolvent bound of `BlockBoundary.inv_bound_of_pow` for `|μ| ≥ 1/2` with
`|μ|ⁿ ≥ (1 + θ)/2` (rescaling `S` by `|μ|`): `‖(μ I − S)⁻¹‖ ≤ 4σ/(1 − θ)`. -/
@[tmio T, powerlib_foundation] private theorem inv_bound_scaled {Y : Type*} [Fintype Y]
    [DecidableEq Y] {S : Matrix Y Y ℝ} {n : ℕ}
    {θ σ μ : ℝ} (hn : ‖S ^ n‖ ≤ θ) (hθ : θ < 1) (hσ : ∑ j ∈ Finset.range n, ‖S‖ ^ j ≤ σ)
    (hμ : 1 / 2 ≤ |μ|) (hμn : (1 + θ) / 2 ≤ |μ| ^ n) :
    IsUnit (μ • (1 : Matrix Y Y ℝ) - S).det ∧
      ‖(μ • (1 : Matrix Y Y ℝ) - S)⁻¹‖ ≤ 4 * σ / (1 - θ) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hn
  set c := |μ| with hc
  have hc0 : 0 < c := by linarith
  set S' := c⁻¹ • S with hS'
  set μ' := μ / c with hμ'def
  have hμ' : 1 ≤ |μ'| := by rw [hμ'def, abs_div, abs_abs, div_self hc0.ne']
  have hcn : 0 < c ^ n := pow_pos hc0 n
  have hpow : ∀ j ≤ n, c⁻¹ ^ j ≤ 2 / (1 + θ) := by
    intro j hj
    have h21 : 1 ≤ 2 / (1 + θ) := by rw [le_div_iff₀ (by linarith)]; linarith
    rcases le_or_gt 1 c with h1 | h1
    · have : c⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)
      linarith
    · have h2 : c⁻¹ ^ j ≤ c⁻¹ ^ n := pow_le_pow_right₀ ((one_le_inv₀ hc0).2 h1.le) hj
      have h4 : c⁻¹ ^ n ≤ 2 / (1 + θ) := by
        rw [inv_pow, inv_le_comm₀ hcn (by positivity), inv_div]
        exact hμn
      linarith
  have hn' : ‖S' ^ n‖ ≤ 2 * θ / (1 + θ) := by
    rw [hS', smul_pow, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc c⁻¹ ^ n * ‖S ^ n‖ ≤ 2 / (1 + θ) * θ :=
          mul_le_mul (hpow n le_rfl) hn (norm_nonneg _) (by positivity)
      _ = 2 * θ / (1 + θ) := by ring
  have hθ' : 2 * θ / (1 + θ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hσ' : ∑ j ∈ Finset.range n, ‖S'‖ ^ j ≤ 2 / (1 + θ) * σ := by
    have h : ∀ j ∈ Finset.range n, ‖S'‖ ^ j ≤ 2 / (1 + θ) * ‖S‖ ^ j := by
      intro j hj
      rw [hS', norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_right (hpow j (Finset.mem_range.1 hj).le) (by positivity)
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hσ (by positivity)
  obtain ⟨hdet, hinv⟩ := BlockBoundary.inv_bound_of_pow hn' hθ' hσ' hμ'
  set M := μ' • (1 : Matrix Y Y ℝ) - S' with hM
  have he : μ • (1 : Matrix Y Y ℝ) - S = c • M := by
    rw [hM, smul_sub, smul_smul, hS', smul_smul, hμ'def, mul_div_cancel₀ _ hc0.ne',
      mul_inv_cancel₀ hc0.ne', one_smul]
  have hdet' : IsUnit (c • M).det := by
    rw [Matrix.det_smul]
    exact (IsUnit.mk0 _ (pow_ne_zero _ hc0.ne')).mul hdet
  have hinv' : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  rw [he, hinv']
  refine ⟨hdet', ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc2 : c⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hc0 two_pos]; linarith
  have hb : 2 / (1 + θ) * σ / (1 - 2 * θ / (1 + θ)) = 2 * σ / (1 - θ) := by
    field_simp
    ring
  rw [hb] at hinv
  have hσ0 : 0 ≤ σ := (Finset.sum_nonneg fun j _ => by positivity).trans hσ
  calc c⁻¹ * ‖M⁻¹‖ ≤ 2 * (2 * σ / (1 - θ)) :=
        mul_le_mul hc2 hinv (norm_nonneg _) (by norm_num)
    _ = 4 * σ / (1 - θ) := by ring


/-- The `2 × 2` projection formula is stable: if `N = a(λ I − M_s) + O(δ)` entrywise,
`tr N ≥ ag/2` and `tr M_s + g ≤ 2λ`, then
`|tr G − tr(G N)/tr N − tr(G(M_s − λ₂ I))/(λ − λ₂)| ≤ 64 B² δ/(a g²)`. -/
@[tmio T, powerlib_foundation] private theorem trace_ratio_sub_le
    {G Ms N : Matrix (Fin 2) (Fin 2) ℝ} {lam B g δ a : ℝ}
    (hG : ∀ i j, |G i j| ≤ B) (hMs : ∀ i j, |Ms i j| ≤ B) (hlam : |lam| ≤ B)
    (hgap : Ms.trace + g ≤ 2 * lam) (hg : 0 < g) (ha : 0 < a)
    (hN : ∀ i j, |N i j - a * ((if i = j then lam else 0) - Ms i j)| ≤ δ)
    (htr : a * g / 2 ≤ N.trace) :
    |G.trace - (G * N).trace / N.trace -
      (G * (Ms - (Ms.trace - lam) • 1)).trace / (2 * lam - Ms.trace)| ≤
      64 * B ^ 2 * δ / (a * g ^ 2) := by
  have h00 := hN 0 0
  have h01 := hN 0 1
  have h10 := hN 1 0
  have h11 := hN 1 1
  have g00 := hG 0 0
  have g01 := hG 0 1
  have g10 := hG 1 0
  have g11 := hG 1 1
  have m00 := hMs 0 0
  have m01 := hMs 0 1
  have m10 := hMs 1 0
  have m11 := hMs 1 1
  simp only [show ((1 : Fin 2) = 0) = False by decide, show ((0 : Fin 2) = 1) = False by decide,
    ite_false, ite_true, zero_sub] at h00 h01 h10 h11
  rw [Matrix.trace_fin_two] at hgap htr
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
    Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one), smul_eq_mul, mul_zero, sub_zero, mul_one]
  generalize G 0 0 = x00 at *
  generalize G 0 1 = x01 at *
  generalize G 1 0 = x10 at *
  generalize G 1 1 = x11 at *
  generalize Ms 0 0 = y00 at *
  generalize Ms 0 1 = y01 at *
  generalize Ms 1 0 = y10 at *
  generalize Ms 1 1 = y11 at *
  generalize N 0 0 = n00 at *
  generalize N 0 1 = n01 at *
  generalize N 1 0 = n10 at *
  generalize N 1 1 = n11 at *
  obtain ⟨d00, rfl⟩ : ∃ d, n00 = d + a * (lam - y00) := ⟨n00 - a * (lam - y00), by ring⟩
  obtain ⟨d01, rfl⟩ : ∃ d, n01 = d + a * -y01 := ⟨n01 - a * -y01, by ring⟩
  obtain ⟨d10, rfl⟩ : ∃ d, n10 = d + a * -y10 := ⟨n10 - a * -y10, by ring⟩
  obtain ⟨d11, rfl⟩ : ∃ d, n11 = d + a * (lam - y11) := ⟨n11 - a * (lam - y11), by ring⟩
  rw [add_sub_cancel_right] at h00 h01 h10 h11
  set n00 := d00 + a * (lam - y00) with hn00
  set n01 := d01 + a * -y01 with hn01
  set n10 := d10 + a * -y10 with hn10
  set n11 := d11 + a * (lam - y11) with hn11
  have hτ : g ≤ 2 * lam - (y00 + y11) := by linarith
  have hτ0 : 0 < 2 * lam - (y00 + y11) := by linarith
  have htN : 0 < n00 + n11 := lt_of_lt_of_le (by positivity) htr
  set tGM := x00 * (lam - y00) - x01 * y10 - x10 * y01 + x11 * (lam - y11) with htGM
  set tGD := x00 * d00 + x01 * d10 + x10 * d01 + x11 * d11 with htGD
  have key : x00 + x11 - (x00 * n00 + x01 * n10 + (x10 * n01 + x11 * n11)) / (n00 + n11) -
      (x00 * (y00 - (y00 + y11 - lam)) + x01 * y10 + (x10 * y01 + x11 * (y11 - (y00 + y11 - lam))))
        / (2 * lam - (y00 + y11)) =
      (tGM * (d00 + d11) - tGD * (2 * lam - (y00 + y11))) /
        ((2 * lam - (y00 + y11)) * (n00 + n11)) := by
    have h1 : 2 * lam - (y00 + y11) ≠ 0 := hτ0.ne'
    have h2 : n00 + n11 ≠ 0 := htN.ne'
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    have h1' : lam * 2 - (y00 + y11) ≠ 0 := by rw [mul_comm]; exact h1
    field_simp
    rw [htGM, htGD, hn00, hn01, hn10, hn11]
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hτ0 htN)]
  have bm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ 2 * B → |x * y| ≤ 2 * B ^ 2 := by
    intro x y hx hy
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y]
  have hB : 0 ≤ B := (abs_nonneg _).trans hlam
  have l00 : |lam - y00| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have l11 : |lam - y11| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have y01' : |y01| ≤ 2 * B := by linarith
  have y10' : |y10| ≤ 2 * B := by linarith
  have htGMb : |tGM| ≤ 8 * B ^ 2 := by
    rw [htGM]
    have := bm _ _ g00 l00
    have := bm _ _ g01 y10'
    have := bm _ _ g10 y01'
    have := bm _ _ g11 l11
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (bm _ _ g00 l00), abs_le.1 (bm _ _ g01 y10'),
      abs_le.1 (bm _ _ g10 y01'), abs_le.1 (bm _ _ g11 l11)]
  have bd : ∀ x d : ℝ, |x| ≤ B → |d| ≤ δ → |x * d| ≤ B * δ := by
    intro x d hx hd
    rw [abs_mul]
    exact mul_le_mul hx hd (abs_nonneg _) hB
  have htGDb : |tGD| ≤ 4 * B * δ := by
    rw [htGD]
    have := bd _ _ g00 h00
    have := bd _ _ g01 h10
    have := bd _ _ g10 h01
    have := bd _ _ g11 h11
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (bd _ _ g00 h00), abs_le.1 (bd _ _ g01 h10),
      abs_le.1 (bd _ _ g10 h01), abs_le.1 (bd _ _ g11 h11)]
  have htD : |d00 + d11| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith)
  have hτB : |2 * lam - (y00 + y11)| ≤ 4 * B := by
    rw [abs_le]; constructor <;> linarith [abs_le.1 hlam, abs_le.1 m00, abs_le.1 m11]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h00
  have hnum : |tGM * (d00 + d11) - tGD * (2 * lam - (y00 + y11))| ≤ 32 * B ^ 2 * δ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 : |tGM| * |d00 + d11| ≤ 8 * B ^ 2 * (2 * δ) :=
      mul_le_mul htGMb htD (abs_nonneg _) (by positivity)
    have e2 : |tGD| * |2 * lam - (y00 + y11)| ≤ 4 * B * δ * (4 * B) :=
      mul_le_mul htGDb hτB (abs_nonneg _) (by positivity)
    nlinarith
  have hden : g * (a * g / 2) ≤ (2 * lam - (y00 + y11)) * (n00 + n11) :=
    mul_le_mul hτ htr (by positivity) hτ0.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc |tGM * (d00 + d11) - tGD * (2 * lam - (y00 + y11))| * (a * g ^ 2)
      ≤ 32 * B ^ 2 * δ * (a * g ^ 2) := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 64 * B ^ 2 * δ * (g * (a * g / 2)) := by ring
    _ ≤ 64 * B ^ 2 * δ * ((2 * lam - (y00 + y11)) * (n00 + n11)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
/-- **The slow eigenprojection is bounded.** For real `2 × 2` matrices `G`, `M_s` with entries
bounded by `B`, `|λ| ≤ B` and gap `2λ − tr M_s ≥ g > 0`:
`|tr(G(M_s − λ₂ I))/(λ − λ₂)| ≤ 2B + 8B²/g`, `λ₂ = tr M_s − λ`. -/
@[tmio T, powerlib_foundation] theorem abs_trace_proj_le
    {G Ms : Matrix (Fin 2) (Fin 2) ℝ} {lam B g : ℝ}
    (hG : ∀ i j, |G i j| ≤ B) (hMs : ∀ i j, |Ms i j| ≤ B) (hlam : |lam| ≤ B)
    (hgap : Ms.trace + g ≤ 2 * lam) (hg : 0 < g) :
    |(G * (Ms - (Ms.trace - lam) • 1)).trace / (2 * lam - Ms.trace)| ≤ 2 * B + 8 * B ^ 2 / g := by
  have g00 := hG 0 0
  have g01 := hG 0 1
  have g10 := hG 1 0
  have g11 := hG 1 1
  have m00 := hMs 0 0
  have m01 := hMs 0 1
  have m10 := hMs 1 0
  have m11 := hMs 1 1
  rw [Matrix.trace_fin_two] at hgap
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
    Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one), smul_eq_mul, mul_zero, sub_zero, mul_one]
  generalize G 0 0 = x00 at *
  generalize G 0 1 = x01 at *
  generalize G 1 0 = x10 at *
  generalize G 1 1 = x11 at *
  generalize Ms 0 0 = y00 at *
  generalize Ms 0 1 = y01 at *
  generalize Ms 1 0 = y10 at *
  generalize Ms 1 1 = y11 at *
  have hB : 0 ≤ B := (abs_nonneg _).trans hlam
  have hτ : g ≤ 2 * lam - (y00 + y11) := by linarith
  have hτ0 : 0 < 2 * lam - (y00 + y11) := by linarith
  have e : x00 * (y00 - (y00 + y11 - lam)) + x01 * y10 +
      (x10 * y01 + x11 * (y11 - (y00 + y11 - lam))) = (2 * lam - (y00 + y11)) * (x00 + x11) -
        (x00 * (lam - y00) - x01 * y10 - x10 * y01 + x11 * (lam - y11)) := by ring
  rw [e, sub_div, mul_div_cancel_left₀ _ hτ0.ne']
  have bm : ∀ x y : ℝ, |x| ≤ B → |y| ≤ 2 * B → |x * y| ≤ 2 * B ^ 2 := by
    intro x y hx hy
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y]
  have l00 : |lam - y00| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have l11 : |lam - y11| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have y01' : |y01| ≤ 2 * B := by linarith
  have y10' : |y10| ≤ 2 * B := by linarith
  have htGM : |x00 * (lam - y00) - x01 * y10 - x10 * y01 + x11 * (lam - y11)| ≤ 8 * B ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (bm _ _ g00 l00), abs_le.1 (bm _ _ g01 y10'),
      abs_le.1 (bm _ _ g10 y01'), abs_le.1 (bm _ _ g11 l11)]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by linarith)) ?_)
  rw [abs_div, abs_of_pos hτ0, div_le_div_iff₀ hτ0 hg]
  calc _ ≤ 8 * B ^ 2 * g := mul_le_mul_of_nonneg_right htGM hg.le
    _ ≤ 8 * B ^ 2 * (2 * lam - (y00 + y11)) := mul_le_mul_of_nonneg_left hτ (by positivity)
set_option maxHeartbeats 1600000 in
/-- **The eigenprojection of the critical multiplier.** Let `T > 0`, `ρ(E) < 1`, `B ≥ 0`,
`g > 0`, `C, K₀ ≥ 0`. There is `K ≥ 0` such that for all small `ε > 0`, every real `2 × 2` matrix
`M_s` and real `λ` with `‖M_s‖ ≤ B`, `|λ| ≤ B`, `tr M_s + g ≤ 2λ`, every block matrix with
`‖P + I + εT M_s‖ ≤ Cε²`, `‖Q‖, ‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε`, every real `μ` with
`|μ − (−1 − εTλ)| ≤ K₀ε²`, all right and left eigenvectors `Φᶜ v = μ v`, `w Φᶜ = μ w` with
`w v ≠ 0`, and every real `G` with `‖G‖ ≤ B`:
`|(w Gᶜ v)/(w v) − tr(G₁₁ (M_s − (tr M_s − λ) I))/(2λ − tr M_s)| ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem block_eigenprojection {Y : Type*} [Fintype Y]
    [DecidableEq Y] {T : ℝ} (hT : 0 < T)
    {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {B g C K₀ : ℝ}
    (hB : 0 ≤ B) (hg : 0 < g) (hC : 0 ≤ C) (hK₀ : 0 ≤ K₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Ms : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      ‖Ms‖ ≤ B → |lam| ≤ B → Ms.trace + g ≤ 2 * lam →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∀ μ : ℝ, |μ - (-1 - ε * T * lam)| ≤ K₀ * ε ^ 2 →
      ∀ v w : Fin 2 ⊕ Y → ℂ,
        (fromBlocks P Q R S).map (algebraMap ℝ ℂ) *ᵥ v = (μ : ℂ) • v →
        w ᵥ* (fromBlocks P Q R S).map (algebraMap ℝ ℂ) = (μ : ℂ) • w → w ⬝ᵥ v ≠ 0 →
      ∀ G : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ, ‖G‖ ≤ B →
        ‖w ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v) / (w ⬝ᵥ v) -
          (((G.toBlocks₁₁ * (Ms - (Ms.trace - lam) • 1)).trace / (2 * lam - Ms.trace) : ℝ) : ℂ)‖
          ≤ K * ε := by
  obtain ⟨n, θ, σ, η, hθ, hσ0, hη, hstab⟩ :=
    BlockBoundary.stable_block_data hρ
  have hθ0 : 0 ≤ θ :=
    (norm_nonneg _).trans (hstab E (by rw [sub_self, norm_zero]; exact hη.le)).1
  set Kr := 4 * σ / (1 - θ) with hKr
  have hKr0 : 0 ≤ Kr := div_nonneg (by positivity) (by linarith)
  set κ := T * B + K₀ with hκ
  set c₁ := g / (48 * (2 * B + 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set XB := 2 * B + 8 * B ^ 2 / g with hXB
  have hXB0 : 0 ≤ XB := by positivity
  set K₆ := 64 * B ^ 2 * (C + K₀) / (T * g ^ 2) with hK₆
  set K' := B * Kr * C + Kr * C * B * (1 + Kr * C) + XB * (Kr * C) * (Kr * C) + K₆ +
    16 * B * Kr * C ^ 2 / (T * g) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨2 * K' / c₁, by positivity, ?_⟩
  have ev : ∀ c d : ℝ, 0 < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < d := by
    intro c d hd
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d / (|c| + 1) by positivity)] with ε ⟨h0, h1⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [le_abs_self c, abs_nonneg c]
  filter_upwards [ev 1 1 one_pos, ev C η hη, ev κ (1 / 2) (by norm_num),
    ev (n * κ) ((1 - θ) / 2) (by linarith), ev (4 * (C + K₀)) (T * g) (by positivity),
    ev (C + K₀) T hT, ev (32 * Kr * C ^ 2) (T * g) (by positivity),
    ev (Kr ^ 2 * C ^ 2) (c₁ / 2) (by positivity), self_mem_nhdsWithin] with
    ε hε1 hεη hεκ hεn hεtr hεN hεlow hεw hε
  rw [mul_one] at hε1
  have hε : 0 < ε := hε
  intro Ms lam hMs hlam hgap P Q R S hP hQ hR hS μ hμ v w hv hw hwv G hG
  -- the resolvent of the stable block
  have hSE : ‖S - E‖ ≤ η := hS.trans (by linarith)
  obtain ⟨hn, hsum⟩ := hstab S hSE
  have hμ1 : |μ + 1| ≤ κ * ε := by
    have h1 : |ε * T * lam| ≤ ε * T * B := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hlam (by positivity)
    have h2 : K₀ * ε ^ 2 ≤ K₀ * ε := mul_le_mul_of_nonneg_left (pow_le_of_le_one hε.le hε1.le
      two_ne_zero) hK₀
    have e : μ + 1 = (μ - (-1 - ε * T * lam)) - ε * T * lam := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [hκ]
    linarith
  have hμlow : 1 - κ * ε ≤ |μ| := by
    have h := abs_sub_abs_le_abs_sub (-1 : ℝ) μ
    rw [abs_neg, abs_one, show (-1 : ℝ) - μ = -(μ + 1) by ring, abs_neg] at h
    linarith
  have hμhalf : 1 / 2 ≤ |μ| := by linarith
  have hμn : (1 + θ) / 2 ≤ |μ| ^ n := by
    have h1 : 1 + (n : ℝ) * (-(κ * ε)) ≤ (1 + -(κ * ε)) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have h2 : (1 + -(κ * ε)) ^ n ≤ |μ| ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h3 : (n : ℝ) * (κ * ε) ≤ (1 - θ) / 2 := by
      have e : (n : ℝ) * (κ * ε) = ε * (n * κ) := by ring
      rw [e]; exact hεn.le
    have e : (1 : ℝ) + (n : ℝ) * (-(κ * ε)) = 1 - (n : ℝ) * (κ * ε) := by ring
    rw [e] at h1
    linarith
  obtain ⟨hdetS, hinvS⟩ := inv_bound_scaled hn hθ hsum hμhalf hμn
  set X := (μ • (1 : Matrix Y Y ℝ) - S)⁻¹ with hX
  -- the block equations
  set v₁ : Fin 2 → ℂ := v ∘ Sum.inl with hv₁
  set v₂ : Y → ℂ := v ∘ Sum.inr with hv₂
  set w₁ : Fin 2 → ℂ := w ∘ Sum.inl with hw₁
  set w₂ : Y → ℂ := w ∘ Sum.inr with hw₂
  have hv' := hv
  have hw' := hw
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec] at hv'
  rw [Matrix.fromBlocks_map, Matrix.vecMul_fromBlocks] at hw'
  have hv1 : P.map (algebraMap ℝ ℂ) *ᵥ v₁ + Q.map (algebraMap ℝ ℂ) *ᵥ v₂ = (μ : ℂ) • v₁ := by
    funext i
    have h := congrFun hv' (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  have hv2 : R.map (algebraMap ℝ ℂ) *ᵥ v₁ + S.map (algebraMap ℝ ℂ) *ᵥ v₂ = (μ : ℂ) • v₂ := by
    funext i
    have h := congrFun hv' (Sum.inr i)
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  have hw1 : w₁ ᵥ* P.map (algebraMap ℝ ℂ) + w₂ ᵥ* R.map (algebraMap ℝ ℂ) = (μ : ℂ) • w₁ := by
    funext i
    have h := congrFun hw' (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  have hw2 : w₁ ᵥ* Q.map (algebraMap ℝ ℂ) + w₂ ᵥ* S.map (algebraMap ℝ ℂ) = (μ : ℂ) • w₂ := by
    funext i
    have h := congrFun hw' (Sum.inr i)
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  -- the stable components
  have hSmap : (μ • (1 : Matrix Y Y ℝ) - S).map (algebraMap ℝ ℂ) =
      (μ : ℂ) • (1 : Matrix Y Y ℂ) - S.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hXl : X.map (algebraMap ℝ ℂ) * (μ • (1 : Matrix Y Y ℝ) - S).map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hX, Matrix.nonsing_inv_mul _ hdetS]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hXr : (μ • (1 : Matrix Y Y ℝ) - S).map (algebraMap ℝ ℂ) * X.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hX, Matrix.mul_nonsing_inv _ hdetS]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hv2' : (μ • (1 : Matrix Y Y ℝ) - S).map (algebraMap ℝ ℂ) *ᵥ v₂ =
      R.map (algebraMap ℝ ℂ) *ᵥ v₁ := by
    rw [hSmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hv2]
    abel
  have hv2e : v₂ = X.map (algebraMap ℝ ℂ) *ᵥ (R.map (algebraMap ℝ ℂ) *ᵥ v₁) := by
    rw [← hv2', Matrix.mulVec_mulVec, hXl, Matrix.one_mulVec]
  have hw2' : w₂ ᵥ* (μ • (1 : Matrix Y Y ℝ) - S).map (algebraMap ℝ ℂ) =
      w₁ ᵥ* Q.map (algebraMap ℝ ℂ) := by
    rw [hSmap, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, ← hw2]
    abel
  have hw2e : w₂ = (w₁ ᵥ* Q.map (algebraMap ℝ ℂ)) ᵥ* X.map (algebraMap ℝ ℂ) := by
    rw [← hw2', Matrix.vecMul_vecMul, hXr, Matrix.vecMul_one]
  have hCε : 0 ≤ C * ε := by positivity
  have hv₂ : ‖v₂‖ ≤ Kr * C * ε * ‖v₁‖ := by
    rw [hv2e]
    refine (linfty_opNorm_mulVec _ _).trans ?_
    rw [LTI.norm_map_algebraMap]
    have h1 : ‖R.map (algebraMap ℝ ℂ) *ᵥ v₁‖ ≤ C * ε * ‖v₁‖ := by
      refine (linfty_opNorm_mulVec _ _).trans ?_
      rw [LTI.norm_map_algebraMap]
      exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    calc ‖X‖ * ‖R.map (algebraMap ℝ ℂ) *ᵥ v₁‖ ≤ Kr * (C * ε * ‖v₁‖) :=
          mul_le_mul hinvS h1 (norm_nonneg _) hKr0
      _ = Kr * C * ε * ‖v₁‖ := by ring
  set L1 := ∑ i, ‖w₁ i‖ with hL1
  have hL10 : 0 ≤ L1 := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hw₂ : ∑ i, ‖w₂ i‖ ≤ L1 * (Kr * C * ε) := by
    rw [hw2e]
    refine (sum_norm_vecMul_le' _ _).trans ?_
    rw [LTI.norm_map_algebraMap]
    have h1 := sum_norm_vecMul_le' w₁ (Q.map (algebraMap ℝ ℂ))
    rw [LTI.norm_map_algebraMap] at h1
    calc (∑ j, ‖(w₁ ᵥ* Q.map (algebraMap ℝ ℂ)) j‖) * ‖X‖ ≤ (L1 * (C * ε)) * Kr :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hQ hL10)) hinvS (norm_nonneg _)
            (by positivity)
      _ = L1 * (Kr * C * ε) := by ring
  -- the critical block `N = P − μ I`: approximate null vectors
  set N : Matrix (Fin 2) (Fin 2) ℝ := P - μ • 1 with hN
  have hNmap : N.map (algebraMap ℝ ℂ) =
      P.map (algebraMap ℝ ℂ) - (μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hN]
    · simp [hN, Matrix.one_apply_ne hij]
  have hr : N.map (algebraMap ℝ ℂ) *ᵥ v₁ = -(Q.map (algebraMap ℝ ℂ) *ᵥ v₂) := by
    rw [hNmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hv1]
    abel
  have hs : w₁ ᵥ* N.map (algebraMap ℝ ℂ) = -(w₂ ᵥ* R.map (algebraMap ℝ ℂ)) := by
    rw [hNmap, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, ← hw1]
    abel
  have hrb : ‖N.map (algebraMap ℝ ℂ) *ᵥ v₁‖ ≤ Kr * C ^ 2 * ε ^ 2 * ‖v₁‖ := by
    rw [hr, norm_neg]
    refine (linfty_opNorm_mulVec _ _).trans ?_
    rw [LTI.norm_map_algebraMap]
    calc ‖Q‖ * ‖v₂‖ ≤ C * ε * (Kr * C * ε * ‖v₁‖) := mul_le_mul hQ hv₂ (norm_nonneg _) hCε
      _ = _ := by ring
  have hsb : ∑ i, ‖(w₁ ᵥ* N.map (algebraMap ℝ ℂ)) i‖ ≤ L1 * (Kr * C ^ 2 * ε ^ 2) := by
    rw [hs]
    simp only [Pi.neg_apply, norm_neg]
    refine (sum_norm_vecMul_le' _ _).trans ?_
    rw [LTI.norm_map_algebraMap]
    calc (∑ i, ‖w₂ i‖) * ‖R‖ ≤ L1 * (Kr * C * ε) * (C * ε) :=
          mul_le_mul hw₂ hR (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hNent : ∀ i j, |N i j - ε * T * ((if i = j then lam else 0) - Ms i j)| ≤
      (C + K₀) * ε ^ 2 := by
    intro i j
    have e : N i j - ε * T * ((if i = j then lam else 0) - Ms i j) =
        (P + 1 + (ε * T) • Ms) i j + (if i = j then -1 - ε * T * lam - μ else 0) := by
      by_cases hij : i = j
      · subst hij; simp [hN]; ring
      · simp [hN, Matrix.one_apply_ne hij, hij]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 := (LTI.abs_entry_le_norm (P + 1 + (ε * T) • Ms) i j).trans hP
    have h2 : |(if i = j then -1 - ε * T * lam - μ else 0)| ≤ K₀ * ε ^ 2 := by
      split_ifs
      · rw [abs_sub_comm]; exact hμ
      · rw [abs_zero]; positivity
    linarith
  have hMsent : ∀ i j, |Ms i j| ≤ B := fun i j =>
    (LTI.abs_entry_le_norm Ms i j).trans hMs
  have hε2 : (C + K₀) * ε ^ 2 ≤ ε * T := by
    have h := mul_le_mul_of_nonneg_left hεN.le hε.le
    calc (C + K₀) * ε ^ 2 = ε * (ε * (C + K₀)) := by ring
      _ ≤ ε * T := h
  have htrN : ε * T * g / 2 ≤ N.trace := by
    rw [Matrix.trace_fin_two]
    have h0 := abs_le.1 (hNent 0 0)
    have h1 := abs_le.1 (hNent 1 1)
    simp only [ite_true] at h0 h1
    rw [Matrix.trace_fin_two] at hgap
    have h3 : ε * T * g ≤ ε * T * (2 * lam - (Ms 0 0 + Ms 1 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (C + K₀) * ε ^ 2 * 4 ≤ ε * T * g := by
      have h := mul_le_mul_of_nonneg_left hεtr.le hε.le
      calc (C + K₀) * ε ^ 2 * 4 = ε * (ε * (4 * (C + K₀))) := by ring
        _ ≤ ε * (T * g) := h
        _ = ε * T * g := by ring
    linarith
  have htrpos : 0 < N.trace := lt_of_lt_of_le (by positivity) htrN
  have hNb : ∀ i j, |N i j| ≤ ε * T * (2 * B + 1) := by
    intro i j
    have h1 := hNent i j
    have h2 : |ε * T * ((if i = j then lam else 0) - Ms i j)| ≤ ε * T * (2 * B) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      have : |(if i = j then lam else 0)| ≤ B := by
        split_ifs
        · exact hlam
        · rw [abs_zero]; exact hB
      linarith [hMsent i j]
    have h3 := abs_sub_abs_le_abs_sub (N i j) (ε * T * ((if i = j then lam else 0) - Ms i j))
    linarith
  -- the `2 × 2` identity: every entry defect is `O(ε²)`
  set Nc := N.map (algebraMap ℝ ℂ) with hNc
  have htrc : Nc.trace = (N.trace : ℂ) := by simp [hNc, Matrix.trace_fin_two]
  set Lv := ‖v₁‖ with hLv
  set e₀ := 2 * Kr * C ^ 2 * ε ^ 2 * (L1 * Lv) with he₀
  have hL1two : L1 = ‖w₁ 0‖ + ‖w₁ 1‖ := by rw [hL1, Fin.sum_univ_two]
  have hent : ∀ i j, ‖w₁ i * v₁ j * Nc.trace -
      (w₁ ⬝ᵥ v₁) * ((if i = j then Nc.trace else 0) - Nc j i)‖ ≤ e₀ := by
    intro i j
    refine (two_entry Nc v₁ w₁ i j).trans ?_
    have h1 : ‖(w₁ ᵥ* Nc) 0‖ + ‖(w₁ ᵥ* Nc) 1‖ ≤ L1 * (Kr * C ^ 2 * ε ^ 2) := by
      rw [← Fin.sum_univ_two (fun i => ‖(w₁ ᵥ* Nc) i‖)]; exact hsb
    rw [← hL1two]
    calc Lv * (‖(w₁ ᵥ* Nc) 0‖ + ‖(w₁ ᵥ* Nc) 1‖) + L1 * ‖Nc *ᵥ v₁‖
        ≤ Lv * (L1 * (Kr * C ^ 2 * ε ^ 2)) + L1 * (Kr * C ^ 2 * ε ^ 2 * Lv) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hrb hL10)
      _ = e₀ := by rw [he₀]; ring
  have hadj : ∀ i j, ‖(if i = j then Nc.trace else 0) - Nc j i‖ ≤ 3 * (ε * T * (2 * B + 1)) := by
    intro i j
    have hNc : ∀ k l, ‖Nc k l‖ ≤ ε * T * (2 * B + 1) := fun k l => by
      have e : Nc k l = ((N k l : ℝ) : ℂ) := rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact hNb k l
    have htr : ‖Nc.trace‖ ≤ 2 * (ε * T * (2 * B + 1)) := by
      rw [Matrix.trace_fin_two]
      exact (norm_add_le _ _).trans (by linarith [hNc 0 0, hNc 1 1])
    refine (norm_sub_le _ _).trans ?_
    have : ‖(if i = j then Nc.trace else 0)‖ ≤ 2 * (ε * T * (2 * B + 1)) := by
      split_ifs
      · exact htr
      · rw [norm_zero]; positivity
    linarith [hNc j i]
  -- the lower bound `|w₁ v₁| ≥ c₁ (Σ|w₁ᵢ|) ‖v₁‖`
  have hLL : 0 ≤ L1 * Lv := by positivity
  have hlow : c₁ * (L1 * Lv) ≤ ‖w₁ ⬝ᵥ v₁‖ := by
    have hpt : ∀ i j, ‖w₁ i‖ * ‖v₁ j‖ * N.trace ≤
        ‖w₁ ⬝ᵥ v₁‖ * (3 * (ε * T * (2 * B + 1))) + e₀ := by
      intro i j
      have h1 := hent i j
      have h2 := norm_sub_norm_le (w₁ i * v₁ j * Nc.trace)
        ((w₁ ⬝ᵥ v₁) * ((if i = j then Nc.trace else 0) - Nc j i))
      rw [norm_mul, norm_mul, norm_mul, htrc, Complex.norm_real,
        Real.norm_of_nonneg htrpos.le] at h2
      have h3 := mul_le_mul_of_nonneg_left (hadj i j) (norm_nonneg (w₁ ⬝ᵥ v₁))
      rw [htrc] at h1 h3
      linarith
    have hv1sum : Lv ≤ ‖v₁ 0‖ + ‖v₁ 1‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      fin_cases j
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    have hsum : L1 * (‖v₁ 0‖ + ‖v₁ 1‖) * N.trace ≤
        4 * (‖w₁ ⬝ᵥ v₁‖ * (3 * (ε * T * (2 * B + 1))) + e₀) := by
      have e : L1 * (‖v₁ 0‖ + ‖v₁ 1‖) * N.trace = ‖w₁ 0‖ * ‖v₁ 0‖ * N.trace +
          ‖w₁ 0‖ * ‖v₁ 1‖ * N.trace + ‖w₁ 1‖ * ‖v₁ 0‖ * N.trace + ‖w₁ 1‖ * ‖v₁ 1‖ * N.trace := by
        rw [hL1two]; ring
      rw [e]
      linarith [hpt 0 0, hpt 0 1, hpt 1 0, hpt 1 1]
    have h5 : L1 * Lv * (ε * T * g / 2) ≤ L1 * (‖v₁ 0‖ + ‖v₁ 1‖) * N.trace :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv1sum hL10) htrN (by positivity) (by positivity)
    have h6 : 4 * e₀ ≤ L1 * Lv * (ε * T * g / 4) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεlow.le hε.le) hLL
      calc 4 * e₀ = L1 * Lv * (ε * (ε * (32 * Kr * C ^ 2))) / 4 := by rw [he₀]; ring
        _ ≤ L1 * Lv * (ε * (T * g)) / 4 := by linarith
        _ = L1 * Lv * (ε * T * g / 4) := by ring
    have h7 : L1 * Lv * (ε * T * g / 4) ≤ ‖w₁ ⬝ᵥ v₁‖ * (12 * (ε * T * (2 * B + 1))) := by
      linarith
    have hεT : 0 < ε * T := by positivity
    have h8 : L1 * Lv * g / 4 ≤ ‖w₁ ⬝ᵥ v₁‖ * (12 * (2 * B + 1)) := by
      have e1 : L1 * Lv * (ε * T * g / 4) = ε * T * (L1 * Lv * g / 4) := by ring
      have e2 : ‖w₁ ⬝ᵥ v₁‖ * (12 * (ε * T * (2 * B + 1))) =
          ε * T * (‖w₁ ⬝ᵥ v₁‖ * (12 * (2 * B + 1))) := by ring
      rw [e1, e2] at h7
      exact le_of_mul_le_mul_left h7 hεT
    rw [hc₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hwvsplit : w ⬝ᵥ v = w₁ ⬝ᵥ v₁ + w₂ ⬝ᵥ v₂ := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v]
    exact sumElim_dotProduct_sumElim _ _ _ _
  have hw2v2 : ‖w₂ ⬝ᵥ v₂‖ ≤ Kr ^ 2 * C ^ 2 * ε ^ 2 * (L1 * Lv) := by
    refine (norm_dotProduct_le_sum' _ _).trans ?_
    calc (∑ i, ‖w₂ i‖) * ‖v₂‖ ≤ L1 * (Kr * C * ε) * (Kr * C * ε * Lv) :=
          mul_le_mul hw₂ hv₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsmall : Kr ^ 2 * C ^ 2 * ε ^ 2 ≤ c₁ / 2 := by
    calc Kr ^ 2 * C ^ 2 * ε ^ 2 = ε * (ε * (Kr ^ 2 * C ^ 2)) := by ring
      _ ≤ 1 * (c₁ / 2) := mul_le_mul hε1.le hεw.le (by positivity) zero_le_one
      _ = c₁ / 2 := one_mul _
  have hwvlow : c₁ / 2 * (L1 * Lv) ≤ ‖w ⬝ᵥ v‖ := by
    rw [hwvsplit]
    have h1 := norm_sub_norm_le (w₁ ⬝ᵥ v₁) (-(w₂ ⬝ᵥ v₂))
    rw [norm_neg, sub_neg_eq_add] at h1
    have h2 := mul_le_mul_of_nonneg_right hsmall hLL
    linarith
  -- the blocks of `G`
  obtain ⟨hG11, hG12, hG21, hG22⟩ :=
    BlockAveraging.norm_toBlocks_le G
  have hGsplit : w ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v) =
      w₁ ⬝ᵥ (G.toBlocks₁₁.map (algebraMap ℝ ℂ) *ᵥ v₁) +
        w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂) +
        w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
          G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_map,
      Matrix.fromBlocks_mulVec, ← Sum.elim_comp_inl_inr w]
    rw [sumElim_dotProduct_sumElim, dotProduct_add]
  set Gc := G.toBlocks₁₁.map (algebraMap ℝ ℂ) with hGc
  have hGent : ∀ i j, |G.toBlocks₁₁ i j| ≤ B := fun i j =>
    (LTI.abs_entry_le_norm _ i j).trans (hG11.trans hG)
  -- the main term
  have hD := two_sum Nc Gc v₁ w₁
  set Dd := ∑ i, ∑ j, Gc i j * (w₁ i * v₁ j * Nc.trace -
    (w₁ ⬝ᵥ v₁) * ((if i = j then Nc.trace else 0) - Nc j i)) with hDdef
  have hDb : ‖Dd‖ ≤ 4 * B * e₀ := by
    have hb : ∀ i j, ‖Gc i j * (w₁ i * v₁ j * Nc.trace -
        (w₁ ⬝ᵥ v₁) * ((if i = j then Nc.trace else 0) - Nc j i))‖ ≤ B * e₀ := by
      intro i j
      rw [norm_mul]
      have : ‖Gc i j‖ ≤ B := by
        rw [show Gc i j = ((G.toBlocks₁₁ i j : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs]
        exact hGent i j
      exact mul_le_mul this (hent i j) (norm_nonneg _) hB
    calc ‖Dd‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, B * e₀ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j))
      _ = 4 * B * e₀ := by simp; ring
  have htm : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (A.map (algebraMap ℝ ℂ)).trace = (A.trace : ℂ) :=
    fun A => by simp [Matrix.trace_fin_two]
  set Xs : ℝ := (G.toBlocks₁₁ * (Ms - (Ms.trace - lam) • 1)).trace / (2 * lam - Ms.trace)
    with hXs
  set Yr : ℝ := G.toBlocks₁₁.trace - (G.toBlocks₁₁ * N).trace / N.trace with hYr
  have hYX : |Yr - Xs| ≤ K₆ * ε := by
    have h := trace_ratio_sub_le hGent hMsent hlam hgap hg (show 0 < ε * T by positivity)
      hNent htrN
    refine h.trans (le_of_eq ?_)
    rw [hK₆]
    field_simp
  have hXsb : |Xs| ≤ XB := abs_trace_proj_le hGent hMsent hlam hgap hg
  have hne : Nc.trace ≠ 0 := by rw [htrc]; exact_mod_cast htrpos.ne'
  have hmain : w₁ ⬝ᵥ (Gc *ᵥ v₁) = (w₁ ⬝ᵥ v₁) * (Yr : ℂ) + Dd / Nc.trace := by
    have hYc : (Yr : ℂ) = Gc.trace - (Gc * Nc).trace / Nc.trace := by
      rw [hYr, hGc, hNc, ← Matrix.map_mul, htm, htm, htm]
      push_cast
      rfl
    rw [hYc]
    field_simp
    linear_combination hD
  have hw1v1 : ‖w₁ ⬝ᵥ v₁‖ ≤ L1 * Lv := norm_dotProduct_le_sum' _ _
  have hT1 : ‖w₁ ⬝ᵥ (Gc *ᵥ v₁) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁)‖ ≤
      (L1 * Lv) * (K₆ * ε) + 16 * B * Kr * C ^ 2 / (T * g) * ε * (L1 * Lv) := by
    rw [hmain]
    have e : (w₁ ⬝ᵥ v₁) * (Yr : ℂ) + Dd / Nc.trace - (Xs : ℂ) * (w₁ ⬝ᵥ v₁) =
        (w₁ ⬝ᵥ v₁) * ((Yr - Xs : ℝ) : ℂ) + Dd / Nc.trace := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hw1v1 hYX (abs_nonneg _) hLL
    · rw [norm_div, htrc, Complex.norm_real, Real.norm_of_nonneg htrpos.le]
      calc ‖Dd‖ / N.trace ≤ 4 * B * e₀ / (ε * T * g / 2) :=
            div_le_div₀ (by positivity) hDb (by positivity) htrN
        _ = 16 * B * Kr * C ^ 2 / (T * g) * ε * (L1 * Lv) := by
            rw [he₀]; field_simp; ring
  -- the remaining terms
  have hv₂' : ‖v₂‖ ≤ Kr * C * Lv := hv₂.trans (by
    have : Kr * C * ε * Lv ≤ Kr * C * 1 * Lv :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1.le (by positivity))
        (norm_nonneg _)
    linarith)
  have hT2 : ‖w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂)‖ ≤ B * Kr * C * ε * (L1 * Lv) := by
    refine (norm_dotProduct_le_sum' _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec _ _) hL10).trans ?_
    rw [LTI.norm_map_algebraMap]
    calc L1 * (‖G.toBlocks₁₂‖ * ‖v₂‖) ≤ L1 * (B * (Kr * C * ε * Lv)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hG12.trans hG) hv₂ (norm_nonneg _) hB) hL10
      _ = _ := by ring
  have hT3 : ‖w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
      G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂)‖ ≤ Kr * C * B * (1 + Kr * C) * ε * (L1 * Lv) := by
    refine (norm_dotProduct_le_sum' _ _).trans ?_
    have h1 : ‖G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
        G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂‖ ≤ B * Lv + B * (Kr * C * Lv) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (linfty_opNorm_mulVec _ _).trans ?_
        rw [LTI.norm_map_algebraMap]
        exact mul_le_mul_of_nonneg_right (hG21.trans hG) (norm_nonneg _)
      · refine (linfty_opNorm_mulVec _ _).trans ?_
        rw [LTI.norm_map_algebraMap]
        exact mul_le_mul (hG22.trans hG) hv₂' (norm_nonneg _) hB
    calc (∑ i, ‖w₂ i‖) * ‖G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
          G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂‖ ≤
          L1 * (Kr * C * ε) * (B * Lv + B * (Kr * C * Lv)) :=
          mul_le_mul hw₂ h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hT4 : ‖(Xs : ℂ) * (w₂ ⬝ᵥ v₂)‖ ≤ XB * (Kr * C) * (Kr * C) * ε * (L1 * Lv) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : Kr ^ 2 * C ^ 2 * ε ^ 2 * (L1 * Lv) ≤ (Kr * C) * (Kr * C) * ε * (L1 * Lv) := by
      have : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le two_ne_zero
      have h2 : 0 ≤ (Kr * C) * (Kr * C) * (L1 * Lv) := by positivity
      nlinarith
    calc |Xs| * ‖w₂ ⬝ᵥ v₂‖ ≤ XB * ((Kr * C) * (Kr * C) * ε * (L1 * Lv)) :=
          mul_le_mul hXsb (hw2v2.trans h1) (norm_nonneg _) hXB0
      _ = _ := by ring
  -- assembly
  have hZ : ‖w ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v) - (Xs : ℂ) * (w ⬝ᵥ v)‖ ≤ K' * ε * (L1 * Lv) := by
    rw [hGsplit, hwvsplit]
    have e : w₁ ⬝ᵥ (Gc *ᵥ v₁) + w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂) +
        w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
          G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁ + w₂ ⬝ᵥ v₂) =
        (w₁ ⬝ᵥ (Gc *ᵥ v₁) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁)) +
          w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂) +
          w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
            G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂) - (Xs : ℂ) * (w₂ ⬝ᵥ v₂) := by ring
    rw [e]
    have n1 := norm_sub_le ((w₁ ⬝ᵥ (Gc *ᵥ v₁) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁)) +
      w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂) +
      w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
        G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂)) ((Xs : ℂ) * (w₂ ⬝ᵥ v₂))
    have n2 := norm_add_le ((w₁ ⬝ᵥ (Gc *ᵥ v₁) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁)) +
      w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂))
      (w₂ ⬝ᵥ (G.toBlocks₂₁.map (algebraMap ℝ ℂ) *ᵥ v₁ +
        G.toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ v₂))
    have n3 := norm_add_le (w₁ ⬝ᵥ (Gc *ᵥ v₁) - (Xs : ℂ) * (w₁ ⬝ᵥ v₁))
      (w₁ ⬝ᵥ (G.toBlocks₁₂.map (algebraMap ℝ ℂ) *ᵥ v₂))
    have hK'e : K' * ε * (L1 * Lv) = (L1 * Lv) * (K₆ * ε) +
        16 * B * Kr * C ^ 2 / (T * g) * ε * (L1 * Lv) + B * Kr * C * ε * (L1 * Lv) +
        Kr * C * B * (1 + Kr * C) * ε * (L1 * Lv) +
        XB * (Kr * C) * (Kr * C) * ε * (L1 * Lv) := by
      rw [hK']; ring
    linarith
  have hwv0 : 0 < ‖w ⬝ᵥ v‖ := norm_pos_iff.2 hwv
  have e : w ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v) / (w ⬝ᵥ v) - (Xs : ℂ) =
      (w ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v) - (Xs : ℂ) * (w ⬝ᵥ v)) / (w ⬝ᵥ v) := by
    field_simp
  rw [e, norm_div, div_le_iff₀ hwv0]
  have h1 : K' * ε * (L1 * Lv) ≤ K' * ε * (2 / c₁ * ‖w ⬝ᵥ v‖) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0]
    linarith
  calc _ ≤ K' * ε * (L1 * Lv) := hZ
    _ ≤ K' * ε * (2 / c₁ * ‖w ⬝ᵥ v‖) := h1
    _ = 2 * K' / c₁ * ε * ‖w ⬝ᵥ v‖ := by ring

end powerlib.ParametricResonance.BlockEigenprojection
