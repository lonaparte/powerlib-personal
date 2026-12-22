import theorem.ParametricResonance.BlockDecoupling

/-! # The critical multiplier of a block monodromy to every order

On the first-order boundary of a block monodromy `Φ(ε) = [[P, Q], [R, S]]` on `Fin 2 ⊕ Y`
(`Φ(0) = diag(−I, E)`, `ρ(E) < 1`, `P = −(I + εA + O(ε²))`, `det A = 0 > tr A`) the boundary
theorems decide order by order: at second order by `mixedDet(A, N_eff)`
(`BlockBoundary.block_boundary_stable`), at third order by `K_eff`
(`BlockDecoupling.block_boundary_third`); an order-by-order chain never ends. This file closes it
structurally for families analytic in `ε` (a monodromy `Φ_ε(T)` is an entire power series in `ε`,
`theorem/ParametricResonance/BlockAllOrders.lean`).

* Taylor coefficients at `0` (`tc`, entrywise `mtc`): the Leibniz rule (`tc_mul`, `mtc_mul`),
  power series (`tc_of_tsum`); the first nonvanishing coefficient fixes the sign on a right
  neighbourhood of `0` (`eventually_pos_of_tc`, `eventually_neg_of_tc`), so that `f ≠ 0` there
  (`eventually_ne_of_tc`); a flat analytic function vanishes near `0` (`eventually_eq_zero_of_tc`).
* The analytic Riccati decoupling (`riccati_analytic`): the implicit function theorem for
  analytic maps (Mathlib `ContDiffAt.contDiffAt_implicitFunction` with `n = ω`; the partial
  derivative in `X` at `(0, 0)` is `X ↦ (I + E) X`) gives `X(ε)` analytic, `X(0) = 0`, solving
  `S X − X P = R − X Q X`. Its Taylor coefficients satisfy the explicit recursion `ricCoeff`,
  `(I + E) Xₙ = Rₙ − ∑_{b<n} (S_{n−b} X_b − X_b C_{n−b})`, those of the critical block
  `C = P − Q X` are `Cₘ = Pₘ − ∑_{c<m} Q_{m−c} X_c` (`critCoeff`; `mtc_ricCoeff`), and
  `C = −(I + εF(ε))` with `F` analytic, coefficients `Fₘ = −C_{m+1}` (`effCoeff`;
  `effective_family`).
* The critical branch (`critical_branch`): `κ(ε) = (τ + √(τ² − 4δ))/2`, `τ = tr F`, `δ = det F`,
  is analytic at `0` with `κ(0) = 0`; `μ(ε) = −1 − εκ(ε)` is a multiplier of `Φ(ε)` for `ε` near
  `0`, and for small `ε > 0` every other multiplier lies inside the unit circle (`σ(C(ε)) =
  {−1 − εκ, −1 − ελ}`, `λ → tr A < 0`, `spectrum_neg_one_add_smul`; `S + X Q → E`). The Taylor
  coefficients of `κ` are `kappaCoeff` of those of `τ` and of `δ` (`detCoeff`,
  `δₖ = ½ ∑_{i+j=k} mixedDet(Fᵢ, Fⱼ)`): `κ₀ = 0`, `τ₀ κₙ = δₙ + ∑_{j=1}^{n−1} (κⱼκ_{n−j} −
  τ_{n−j}κⱼ)` (`tc_root`).
* The verdict at every order (`branch_verdict`): if `κ₁ = ⋯ = κ_{k−1} = 0`, then `κₖ < 0` gives
  Schur stability and `κₖ > 0` Floquet instability for all small `ε > 0`. Equivalently the first
  nonvanishing `δₖ`, with the opposite sign: `κₖ = δₖ/τ₀`, `τ₀ = tr A < 0`
  (`kappaCoeff_vanish_iff`, `kappaCoeff_eq_of_vanish`, `branch_verdict_det`). If every `κₖ`
  vanishes, then `κ = 0` near `0` (analyticity): `−1` is an exact multiplier with a real
  eigenvector (for a monodromy: a solution with `x((n + 1)T) = −x(nT)`, bounded, not decaying) and
  no multiplier has modulus `> 1` — neither verdict (`branch_flat`).
* Analyticity is necessary for the last statement (`smooth_flat_counterexample`): a family with
  `C^∞` entries (`e^{−1/ε}`, `expNegInvGlue`) on the boundary has every `δₖ` and every `κₖ` equal
  to zero and is nevertheless Floquet unstable for every `ε > 0`; for merely smooth families a flat
  `κ` need not vanish and the Taylor coefficients do not decide.
* The first orders in closed form (`effCoeff_zero` … `effCoeff_three`, `detCoeff_low`,
  `kappaCoeff_low`): `F₀ = −P₁ = A`, `F₁ = −P₂ + Q₁GR₁` (`N_eff` of
  `BlockDecoupling.decoupled_block_second`, `G = (I + E)⁻¹`), `F₂ = BlockDecoupling.effThird`
  (the `N_eff3` of `decoupled_block_third`, with `T M = A`), `F₃ = effFourth`;
  `κ₁ = mixedDet(A, F₁)/tr A`, `κ₂ = K_eff/tr A` if `κ₁ = 0` (`K_eff = det F₁ + mixedDet(A, F₂)`),
  and the first new order `κ₃ = (mixedDet(F₁, F₂) + mixedDet(A, F₃))/tr A` if `κ₁ = κ₂ = 0`
  (for the block cores every `κₖ` in harmonic closed form,
  `AllOrdersIdentification.frameKappa_harmonic`, `frameKappa_eq_harmonic`).

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) whose entries are analytic functions
  of `ε` at `0`; `ρ(E) < 1` for the complexified `E`; the eigenvalues (complex spectrum) of the
  complexified `Φ(ε)`; the verdicts for all sufficiently small `ε > 0`.
* The Taylor coefficients `mtc Φ` are the data of the recursion; for a monodromy they are the
  Picard terms (`theorem/ParametricResonance/BlockAllOrders.lean`).
* Generic mathematics; no model family.

Source: the wave-10 question of this library (the degenerate block boundaries `mixedDet = 0`,
`K_eff = 0`, … decided order by order in `theorem/ParametricResonance/BlockBoundary.lean`,
`theorem/ParametricResonance/BlockDecoupling.lean`,
`theorem/ParametricResonance/BlockThirdOrder.lean`); analytic perturbation of a simple eigenvalue
(Kato, *Perturbation Theory for Linear Operators*, Ch. II, §1–§2, the reduction process; Baumgärtel,
*Analytic Perturbation Theory for Matrices and Operators*); the decoupling of a block operator
matrix by a Riccati equation (Stewart–Sun, *Matrix Perturbation Theory*, Ch. V, §2); Mathlib's
implicit function theorem (`ContDiffAt.implicitFunction`), `AnalyticAt.hasFPowerSeriesAt`,
`HasFPowerSeriesAt.isBigO_sub_partialSum_pow`, `iteratedDeriv_mul`, `expNegInvGlue`;
`BlockDecoupling.spectrum_decoupled`, `BlockDecoupling.lower_block_inside`.

Results.
* Taylor coefficients: `tc`, `tc_zero`, `tc_congr`, `tc_add`, `tc_sub`, `tc_neg`,
  `tc_const_mul`, `tc_const`, `tc_sum`, `tc_mul`, `tc_id_mul`, `tc_id_mul_zero`, `tc_of_tsum`,
  `eventually_pos_of_tc`, `eventually_neg_of_tc`, `eventually_ne_of_tc`,
  `eventually_eq_zero_of_tc`; `mtc`, `mtc_apply`,
  `mtc_zero`, `mtc_congr`, `mtc_add`, `mtc_sub`, `mtc_neg`, `mtc_const`, `mtc_id_smul`,
  `analyticAt_mul_entry`, `mtc_mul`.
* Decoupling and recursion: `riccati_analytic`, `ricCoeff`, `critCoeff`, `effCoeff`,
  `ricCoeff_eq`, `mtc_ricCoeff`, `effective_family`.
* Critical branch: `detCoeff`, `kappaCoeff`, `spectrum_neg_one_add_smul`, `tc_root`,
  `critical_branch`.
* Verdict: `kappaCoeff_eq_of_vanish`, `kappaCoeff_vanish_iff`, `branch_verdict`,
  `branch_verdict_det`, `branch_flat`; `iteratedDeriv_eq_zero_of_nonpos`,
  `smooth_flat_counterexample`.
* Low orders: `effFourth`, `effCoeff_zero`, `effCoeff_one`, `effCoeff_two`, `effCoeff_three`,
  `detCoeff_low`, `kappaCoeff_low`, `kappaCoeff_unfold_six`.

Corrections.
None: an extension (every order of the boundary left open by the second- and third-order
theorems). The flat case is not undecidable for analytic families: it is exactly the case of a
multiplier `−1` for all small `ε`; for smooth families it is not decided by Taylor coefficients.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CriticalBranch

open Matrix Filter Topology Set Finset
open scoped ContDiff Matrix.Norms.Operator

/-! ## Taylor coefficients at `0` -/

section Taylor

/-- The `k`-th Taylor coefficient at `0`, `f⁽ᵏ⁾(0)/k!`. -/
def tc (f : ℝ → ℝ) (k : ℕ) : ℝ := iteratedDeriv k f 0 / k.factorial

@[tmio T, powerlib_foundation] theorem tc_zero (f : ℝ → ℝ) : tc f 0 = f 0 := by
  simp [tc]

@[tmio T, powerlib_foundation] theorem tc_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    tc f k = tc g k := by
  rw [tc, tc, h.iteratedDeriv_eq k]

@[tmio T, powerlib_foundation] theorem tc_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (k : ℕ) : tc (fun ε => f ε + g ε) k = tc f k + tc g k := by
  rw [tc, tc, tc, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

@[tmio T, powerlib_foundation] theorem tc_sub {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (k : ℕ) : tc (fun ε => f ε - g ε) k = tc f k - tc g k := by
  rw [tc, tc, tc, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

@[tmio T, powerlib_foundation] theorem tc_neg (f : ℝ → ℝ) (k : ℕ) :
    tc (fun ε => -f ε) k = -tc f k := by
  rw [tc, tc, iteratedDeriv_fun_neg, neg_div]

@[tmio T, powerlib_foundation] theorem tc_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    tc (fun ε => c * f ε) k = c * tc f k := by
  rw [tc, tc, iteratedDeriv_const_mul_field, mul_div_assoc]

@[tmio T, powerlib_foundation] theorem tc_const (c : ℝ) (k : ℕ) :
    tc (fun _ => c) k = if k = 0 then c else 0 := by
  rw [tc, iteratedDeriv_const]
  split_ifs with h <;> simp [h]

@[tmio T, powerlib_foundation] theorem tc_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) (k : ℕ) :
    tc (fun ε => ∑ i ∈ s, f i ε) k = ∑ i ∈ s, tc (f i) k := by
  rw [tc, iteratedDeriv_fun_sum (fun i hi => (hf i hi).contDiffAt), Finset.sum_div]
  rfl

/-- **Leibniz rule.** The Taylor coefficients of a product are the Cauchy product of the
coefficients. -/
@[tmio T, powerlib_foundation] theorem tc_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (k : ℕ) :
    tc (fun ε => f ε * g ε) k = ∑ i ∈ range (k + 1), tc f i * tc g (k - i) := by
  rw [tc, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [tc, tc]
  have h := Nat.choose_mul_factorial_mul_factorial hik
  have h1 : ((k.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast h
  have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hk0 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have hc0 : ((k.choose i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  rw [← h1]
  field_simp

@[tmio T, powerlib_foundation] theorem tc_id_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    tc (fun ε => ε * f ε) (k + 1) = tc f k := by
  rw [tc_mul (f := fun ε => ε) (by fun_prop) hf]
  rw [Finset.sum_eq_single 1]
  · simp [tc, iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [tc, iteratedDeriv_fun_id_zero, hi]
  · intro h; simp at h

@[tmio T, powerlib_foundation] theorem tc_id_mul_zero (f : ℝ → ℝ) :
    tc (fun ε => ε * f ε) 0 = 0 := by
  rw [tc_zero]; simp

/-- **Power series.** If `g(ε) = ∑ₙ cₙ εⁿ` with `∑ₙ |cₙ| rⁿ < ∞` for every `r ≥ 0`, then `g` is
analytic at `0` and its Taylor coefficients are the `cₙ`. -/
@[tmio T, powerlib_foundation] theorem tc_of_tsum {c : ℕ → ℝ}
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {g : ℝ → ℝ}
    (hg : ∀ ε, g ε = ∑' n, c n * ε ^ n) : AnalyticAt ℝ g 0 ∧ ∀ n, tc g n = c n := by
  set p := FormalMultilinearSeries.ofScalars ℝ c with hpdef
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    simpa [hpdef, FormalMultilinearSeries.ofScalars_norm] using hc r r.2
  have hball := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hgp : g = p.sum := by
    funext ε
    rw [hg ε, FormalMultilinearSeries.sum]
    refine tsum_congr fun n => ?_
    rw [hpdef, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hp : HasFPowerSeriesAt g p 0 := by rw [hgp]; exact hball.hasFPowerSeriesAt
  refine ⟨⟨p, hp⟩, fun n => ?_⟩
  have h2 := (AnalyticAt.hasFPowerSeriesAt ⟨p, hp⟩ : HasFPowerSeriesAt g
    (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n g 0 / n.factorial)) 0)
  have h3 := hp.eq_formalMultilinearSeries h2
  rw [hpdef] at h3
  have h4 := FormalMultilinearSeries.ofScalars_series_injective ℝ (E := ℝ) h3
  exact (congrFun h4 n).symm

/-- The Taylor coefficients of an analytic function at `0` are its power series coefficients. -/
@[tmio T, powerlib_foundation] private theorem hasFPowerSeriesAt_tc {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (tc f)) 0 :=
  hf.hasFPowerSeriesAt

/-- **The first nonzero Taylor coefficient decides the sign.** If `f` is analytic at `0`, its
Taylor coefficients of order `< k` vanish and the `k`-th is positive, then `f > 0` on a right
neighbourhood of `0`. -/
@[tmio T, powerlib_foundation] theorem eventually_pos_of_tc {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : ∀ j < k, tc f j = 0) (hpos : 0 < tc f k) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε := by
  have hp := hasFPowerSeriesAt_tc hf
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).bound
  have hpart : ∀ y : ℝ, (FormalMultilinearSeries.ofScalars ℝ (tc f)).partialSum (k + 1) y =
      tc f k * y ^ k := by
    intro y
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    · intro j hj
      rw [FormalMultilinearSeries.ofScalars_apply_eq, hk j (Finset.mem_range.mp hj), zero_smul]
  have hC0 : ∀ᶠ y in 𝓝 (0 : ℝ), |f y - tc f k * y ^ k| ≤ |C| * |y| ^ (k + 1) := by
    filter_upwards [hC] with y hy
    rw [zero_add, hpart y, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_abs] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hsmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), |C| * y < tc f k := by
    have : Tendsto (fun y : ℝ => |C| * y) (𝓝[>] 0) (𝓝 (|C| * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hpos)
  filter_upwards [nhdsWithin_le_nhds hC0, hsmall, self_mem_nhdsWithin] with y hy hys hy0
  have hy0' : (0 : ℝ) < y := hy0
  rw [abs_of_pos hy0'] at hy
  have h1 : tc f k * y ^ k - |C| * y ^ (k + 1) ≤ f y := by
    have := neg_abs_le (f y - tc f k * y ^ k)
    linarith
  have h2 : 0 < tc f k * y ^ k - |C| * y ^ (k + 1) := by
    have hyk : 0 < y ^ k := pow_pos hy0' k
    have : tc f k * y ^ k - |C| * y ^ (k + 1) = y ^ k * (tc f k - |C| * y) := by ring
    rw [this]
    exact mul_pos hyk (by linarith)
  linarith

/-- The negative form of `eventually_pos_of_tc`. -/
@[tmio T, powerlib_foundation] theorem eventually_neg_of_tc {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {k : ℕ} (hk : ∀ j < k, tc f j = 0) (hneg : tc f k < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < 0 := by
  have h := eventually_pos_of_tc (f := fun ε => -f ε) hf.neg (fun j hj => by
    rw [tc_neg, hk j hj, neg_zero]) (by rw [tc_neg]; linarith)
  filter_upwards [h] with ε hε
  linarith

/-- **A flat analytic function vanishes.** If every Taylor coefficient of an analytic `f` at `0`
vanishes, then `f = 0` near `0`. -/
@[tmio T, powerlib_foundation] theorem eventually_eq_zero_of_tc {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (h : ∀ k, tc f k = 0) : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε = 0 := by
  have hp := hasFPowerSeriesAt_tc hf
  have h0 : tc f = 0 := funext h
  rw [h0, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hp
  exact hp.eventually_eq_zero

/-- An analytic function with a nonzero Taylor coefficient at `0` has no zero on a right
neighbourhood of `0`. -/
@[tmio T, powerlib_foundation] theorem eventually_ne_of_tc {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) {k : ℕ} (hk : tc f k ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0 := by
  classical
  have hex : ∃ k, tc f k ≠ 0 := ⟨k, hk⟩
  have hk₀ := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, tc f j = 0 := fun j hj => by
    by_contra h'; exact Nat.find_min hex hj h'
  rcases lt_or_gt_of_ne hk₀ with hneg | hpos
  · filter_upwards [eventually_neg_of_tc hf hlt hneg] with ε hε using hε.ne
  · filter_upwards [eventually_pos_of_tc hf hlt hpos] with ε hε using hε.ne'

end Taylor

/-! ## Entrywise Taylor coefficients of matrix families -/

section MatrixTaylor

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- The entrywise `k`-th Taylor coefficient at `0` of a matrix family. -/
def mtc (f : ℝ → Matrix m n ℝ) (k : ℕ) : Matrix m n ℝ :=
  Matrix.of fun i j => tc (fun ε => f ε i j) k

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_apply (f : ℝ → Matrix m n ℝ) (k : ℕ) (i : m) (j : n) :
    mtc f k i j = tc (fun ε => f ε i j) k := rfl

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_zero (f : ℝ → Matrix m n ℝ) : mtc f 0 = f 0 := by
  ext i j; simp [mtc_apply, tc_zero]

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_congr {f g : ℝ → Matrix m n ℝ} (h : f =ᶠ[𝓝 0] g)
    (k : ℕ) : mtc f k = mtc g k := by
  ext i j
  rw [mtc_apply, mtc_apply]
  exact tc_congr (h.mono fun ε hε => by simp only [hε]) k

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_add {f g : ℝ → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (hg : ∀ i j, AnalyticAt ℝ (fun ε => g ε i j) 0)
    (k : ℕ) : mtc (fun ε => f ε + g ε) k = mtc f k + mtc g k := by
  ext i j
  simp only [mtc_apply, Matrix.add_apply]
  exact tc_add (hf i j) (hg i j) k

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_sub {f g : ℝ → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (hg : ∀ i j, AnalyticAt ℝ (fun ε => g ε i j) 0)
    (k : ℕ) : mtc (fun ε => f ε - g ε) k = mtc f k - mtc g k := by
  ext i j
  simp only [mtc_apply, Matrix.sub_apply]
  exact tc_sub (hf i j) (hg i j) k

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_neg (f : ℝ → Matrix m n ℝ) (k : ℕ) :
    mtc (fun ε => -f ε) k = -mtc f k := by
  ext i j
  simp only [mtc_apply, Matrix.neg_apply]
  exact tc_neg _ k

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_const (A : Matrix m n ℝ) (k : ℕ) :
    mtc (fun _ => A) k = if k = 0 then A else 0 := by
  ext i j
  rw [mtc_apply, tc_const]
  split_ifs <;> rfl

omit [Fintype m] [Fintype n] in
@[tmio T, powerlib_foundation] theorem mtc_id_smul {f : ℝ → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (k : ℕ) :
    mtc (fun ε => ε • f ε) (k + 1) = mtc f k := by
  ext i j
  simp only [mtc_apply, Matrix.smul_apply, smul_eq_mul]
  exact tc_id_mul (hf i j) k

omit [Fintype l] [Fintype n] in
@[tmio T, powerlib_foundation] theorem analyticAt_mul_entry {f : ℝ → Matrix l m ℝ}
    {g : ℝ → Matrix m n ℝ} (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0)
    (hg : ∀ i j, AnalyticAt ℝ (fun ε => g ε i j) 0) (i : l) (j : n) :
    AnalyticAt ℝ (fun ε => (f ε * g ε) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hf i k).mul (hg k j)

omit [Fintype l] [Fintype n] in
/-- **Leibniz rule for matrix products.** -/
@[tmio T, powerlib_foundation] theorem mtc_mul {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun ε => f ε i j) 0) (hg : ∀ i j, AnalyticAt ℝ (fun ε => g ε i j) 0)
    (k : ℕ) : mtc (fun ε => f ε * g ε) k = ∑ i ∈ range (k + 1), mtc f i * mtc g (k - i) := by
  ext a c
  simp only [mtc_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [tc_sum (f := fun b ε => f ε a b * g ε b c) Finset.univ (fun b _ => (hf a b).mul (hg b c))]
  simp_rw [tc_mul (hf _ _) (hg _ _)]
  rw [Finset.sum_comm]

end MatrixTaylor

/-! ## The analytic Riccati decoupling -/

section Riccati

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Left multiplication by an invertible matrix, as a linear equivalence of `Y → Fin 2 → ℝ`. -/
private def mulLeftEquiv (G : Matrix Y Y ℝ) (hG : IsUnit G.det) :
    (Y → Fin 2 → ℝ) ≃ₗ[ℝ] (Y → Fin 2 → ℝ) where
  toFun x := fun i j => (G * Matrix.of x) i j
  invFun x := fun i j => (G⁻¹ * Matrix.of x) i j
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply]
    rw [show Matrix.of (x + y) = Matrix.of x + Matrix.of y from rfl, Matrix.mul_add]
    rfl
  map_smul' c x := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [show Matrix.of (c • x) = c • Matrix.of x from rfl, Matrix.mul_smul]
    rfl
  left_inv x := by
    funext i j
    change (G⁻¹ * (G * Matrix.of x)) i j = x i j
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]
    rfl
  right_inv x := by
    funext i j
    change (G * (G⁻¹ * Matrix.of x)) i j = x i j
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
    rfl

/-- **The analytic Riccati solution.** Let `Φ(ε) = [[P, Q], [R, S]]` on `Fin 2 ⊕ Y` have
entries analytic at `ε = 0`, with `Φ(0) = diag(−I, E)` and `I + E` invertible. Then the Riccati
equation `S X − X P = R − X Q X` has a solution `X(ε)` near `0` with entries analytic at `0` and
`X(0) = 0` (implicit function theorem for analytic maps, Mathlib
`ContDiffAt.contDiffAt_implicitFunction` with `n = ω`: the partial derivative in `X` at `(0, 0)` is
`X ↦ (I + E) X`). -/
@[tmio T, powerlib_foundation] theorem riccati_analytic
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hE : IsUnit (1 + E).det) :
    ∃ X : ℝ → Matrix Y (Fin 2) ℝ, (∀ i j, AnalyticAt ℝ (fun ε => X ε i j) 0) ∧ X 0 = 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), (Φ ε).toBlocks₂₂ * X ε - X ε * (Φ ε).toBlocks₁₁ =
        (Φ ε).toBlocks₂₁ - X ε * (Φ ε).toBlocks₁₂ * X ε := by
  classical
  set f : ℝ × (Y → Fin 2 → ℝ) → (Y → Fin 2 → ℝ) := fun p i j =>
    ((Φ p.1).toBlocks₂₂ * Matrix.of p.2 - Matrix.of p.2 * (Φ p.1).toBlocks₁₁ -
      (Φ p.1).toBlocks₂₁ + Matrix.of p.2 * (Φ p.1).toBlocks₁₂ * Matrix.of p.2) i j with hfdef
  set u : ℝ × (Y → Fin 2 → ℝ) := (0, 0) with hu
  have hE' : ∀ a b, ContDiffAt ℝ ω (fun p : ℝ × (Y → Fin 2 → ℝ) => Φ p.1 a b) u := fun a b =>
    ((hΦ a b).contDiffAt).comp u contDiffAt_fst
  have hcd : ContDiffAt ℝ ω f u := by
    rw [contDiffAt_pi]; intro i
    rw [contDiffAt_pi]; intro j
    simp only [hfdef, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    have hx : ∀ a b, ContDiffAt ℝ ω (fun p : ℝ × (Y → Fin 2 → ℝ) => p.2 a b) u := fun a b => by
      fun_prop
    exact (((ContDiffAt.sum fun k _ => (hE' _ _).mul (hx _ _)).sub
      (ContDiffAt.sum fun k _ => (hx _ _).mul (hE' _ _))).sub (hE' _ _)).add
      (ContDiffAt.sum fun l _ => (ContDiffAt.sum fun k _ => (hx _ _).mul (hE' _ _)).mul (hx _ _))
  -- the partial derivative in `X` at `(0, 0)`
  have hb : (Φ 0).toBlocks₂₂ = E ∧ (Φ 0).toBlocks₁₁ = -1 ∧ (Φ 0).toBlocks₂₁ = 0 ∧
      (Φ 0).toBlocks₁₂ = 0 := by
    rw [h0]; simp
  set e := (mulLeftEquiv (1 + E) hE).toContinuousLinearEquiv with he
  have hlin : (fun x => f (0, x)) = ⇑e := by
    funext x i j
    simp only [hfdef, he, LinearEquiv.coe_toContinuousLinearEquiv', mulLeftEquiv,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, Matrix.mul_neg, Matrix.mul_one,
      sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul, add_comm]
  have hdiff : DifferentiableAt ℝ f u := hcd.differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun x => f (0, x))
      ((fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ ℝ (Y → Fin 2 → ℝ))) 0 :=
    hdiff.hasFDerivAt.comp (0 : Y → Fin 2 → ℝ) (hasFDerivAt_prodMk_right (0 : ℝ) 0)
  have hL : HasFDerivAt (fun x => f (0, x)) (e : (Y → Fin 2 → ℝ) →L[ℝ] (Y → Fin 2 → ℝ)) 0 := by
    rw [hlin]; exact e.hasFDerivAt
  have hinv : ((fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ ℝ (Y → Fin 2 → ℝ))).IsInvertible :=
    ⟨e, (hcomp.unique hL).symm⟩
  have hpn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hcd.implicitFunction hpn hinv with hψ
  have hψ0 : ψ 0 = 0 := hcd.implicitFunction_apply_self hpn hinv
  have hψeq := hcd.eventually_apply_implicitFunction hpn hinv
  have hψcd : ContDiffAt ℝ ω ψ 0 := hcd.contDiffAt_implicitFunction hpn hinv
  have hfu : f u = 0 := by
    funext i j
    simp only [hfdef, hu, Pi.zero_apply]
    rw [hb.2.2.1]
    simp
  refine ⟨fun ε => Matrix.of (ψ ε), fun i j => ?_, ?_, ?_⟩
  · exact (contDiffAt_pi.1 (contDiffAt_pi.1 hψcd i) j).analyticAt
  · ext i j; simp [hψ0]
  · filter_upwards [hψeq] with ε hε
    rw [hfu] at hε
    have hm : (Φ ε).toBlocks₂₂ * Matrix.of (ψ ε) - Matrix.of (ψ ε) * (Φ ε).toBlocks₁₁ -
        (Φ ε).toBlocks₂₁ + Matrix.of (ψ ε) * (Φ ε).toBlocks₁₂ * Matrix.of (ψ ε) = 0 := by
      ext i j
      exact congrFun (congrFun hε i) j
    rw [← sub_eq_zero]
    rw [← hm]
    abel

end Riccati

/-! ## The coefficient recursion -/

section Coefficients

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The Riccati coefficients.** For the Taylor coefficients `φ n = [[Pₙ, Qₙ], [Rₙ, Sₙ]]` of a
block family with `φ 0 = diag(−I, E)`, the coefficients of the analytic Riccati solution:
`Xₙ = (I + E)⁻¹ (Rₙ − ∑_{b < n} (S_{n−b} X_b − X_b C_{n−b}))`, `Cₘ = Pₘ − ∑_{c < m} Q_{m−c} X_c`
(`critCoeff`; the order-`n` part of `S X − X C = R`, `C = P − Q X`). -/
def ricCoeff (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (n : ℕ) : Matrix Y (Fin 2) ℝ :=
  (1 + (φ 0).toBlocks₂₂)⁻¹ * ((φ n).toBlocks₂₁ -
    ∑ b : Fin n, ((φ (n - b)).toBlocks₂₂ * ricCoeff φ b -
      ricCoeff φ b * ((φ (n - b)).toBlocks₁₁ -
        ∑ c : Fin (n - b), (φ (n - b - c)).toBlocks₁₂ * ricCoeff φ c)))
termination_by n
decreasing_by
  all_goals first
    | exact b.isLt
    | exact lt_of_lt_of_le c.isLt (Nat.sub_le _ _)

/-- The coefficients `Cₘ = Pₘ − ∑_{c < m} Q_{m−c} X_c` of the decoupled critical block
`C = P − Q X`. -/
def critCoeff (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (φ m).toBlocks₁₁ - ∑ c : Fin m, (φ (m - c)).toBlocks₁₂ * ricCoeff φ c

/-- The coefficients `Fₘ = −C_{m+1}` of the effective matrix: `C = −(I + ε F(ε))`. -/
def effCoeff (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -critCoeff φ (m + 1)

@[tmio T, powerlib_foundation] theorem ricCoeff_eq (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (n : ℕ) : ricCoeff φ n = (1 + (φ 0).toBlocks₂₂)⁻¹ * ((φ n).toBlocks₂₁ -
      ∑ b : Fin n, ((φ (n - b)).toBlocks₂₂ * ricCoeff φ b -
        ricCoeff φ b * critCoeff φ (n - b))) := by
  rw [ricCoeff]
  rfl

omit [Fintype Y] [DecidableEq Y] in
/-- Splitting an antidiagonal sum at its first index. -/
@[tmio T, powerlib_foundation] private theorem sum_antidiag_first {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → M) (n : ℕ) :
    ∑ i ∈ range (n + 1), g i (n - i) = g 0 n + ∑ b : Fin n, g (n - b) b := by
  have h1 : ∑ i ∈ range (n + 1), g i (n - i) = ∑ j ∈ range (n + 1), g (n - j) j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  rw [h1, Finset.sum_range_succ, Nat.sub_self, add_comm,
    Fin.sum_univ_eq_sum_range (fun b => g (n - b) b)]

omit [Fintype Y] [DecidableEq Y] in
/-- Splitting an antidiagonal sum at its last index. -/
@[tmio T, powerlib_foundation] private theorem sum_antidiag_last {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → M) (n : ℕ) :
    ∑ i ∈ range (n + 1), g i (n - i) = g n 0 + ∑ b : Fin n, g b (n - b) := by
  rw [Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun b => g b (n - b)), add_comm,
    Nat.sub_self]

/-- **The Taylor coefficients of the Riccati solution and of the critical block.** If the block
family `Φ` and `X` have entries analytic at `0`, `Φ(0) = diag(−I, E)`, `I + E` invertible,
`X(0) = 0` and `S X − X P = R − X Q X` near `0`, then the Taylor coefficients of `X` are
`ricCoeff (mtc Φ)` and those of `C = P − Q X` are `critCoeff (mtc Φ)`. -/
@[tmio T, powerlib_foundation] theorem mtc_ricCoeff {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {E : Matrix Y Y ℝ} {X : ℝ → Matrix Y (Fin 2) ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (hX : ∀ i j, AnalyticAt ℝ (fun ε => X ε i j) 0)
    (h0 : Φ 0 = fromBlocks (-1) 0 0 E) (hE : IsUnit (1 + E).det) (hX0 : X 0 = 0)
    (hric : ∀ᶠ ε in 𝓝 (0 : ℝ), (Φ ε).toBlocks₂₂ * X ε - X ε * (Φ ε).toBlocks₁₁ =
      (Φ ε).toBlocks₂₁ - X ε * (Φ ε).toBlocks₁₂ * X ε) :
    (∀ n, mtc X n = ricCoeff (mtc Φ) n) ∧
      ∀ m, mtc (fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) m = critCoeff (mtc Φ) m := by
  set φ := mtc Φ with hφ
  have hP : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₁₁ i j) 0 := fun i j => hΦ _ _
  have hQ : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₁₂ i j) 0 := fun i j => hΦ _ _
  have hR : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₂₁ i j) 0 := fun i j => hΦ _ _
  have hS : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₂₂ i j) 0 := fun i j => hΦ _ _
  have hPb : ∀ k, mtc (fun ε => (Φ ε).toBlocks₁₁) k = (φ k).toBlocks₁₁ := fun k => by ext; rfl
  have hQb : ∀ k, mtc (fun ε => (Φ ε).toBlocks₁₂) k = (φ k).toBlocks₁₂ := fun k => by ext; rfl
  have hRb : ∀ k, mtc (fun ε => (Φ ε).toBlocks₂₁) k = (φ k).toBlocks₂₁ := fun k => by ext; rfl
  have hSb : ∀ k, mtc (fun ε => (Φ ε).toBlocks₂₂) k = (φ k).toBlocks₂₂ := fun k => by ext; rfl
  have hφ0 : φ 0 = fromBlocks (-1) 0 0 E := by rw [hφ, mtc_zero, h0]
  have hb0 : (φ 0).toBlocks₂₂ = E ∧ (φ 0).toBlocks₁₁ = -1 ∧ (φ 0).toBlocks₂₁ = 0 ∧
      (φ 0).toBlocks₁₂ = 0 := by rw [hφ0]; simp
  have hX0' : mtc X 0 = 0 := by rw [mtc_zero, hX0]
  have hQX : ∀ i j, AnalyticAt ℝ (fun ε => ((Φ ε).toBlocks₁₂ * X ε) i j) 0 :=
    analyticAt_mul_entry hQ hX
  have hCa : ∀ i j, AnalyticAt ℝ (fun ε => ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) i j) 0 :=
    fun i j => (hP i j).sub (hQX i j)
  -- the coefficients of `C` in terms of those of `X`
  have hC : ∀ m, mtc (fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) m =
      (φ m).toBlocks₁₁ - ∑ c : Fin m, (φ (m - c)).toBlocks₁₂ * mtc X c := by
    intro m
    rw [mtc_sub hP hQX, mtc_mul hQ hX, hPb]
    rw [sum_antidiag_first (fun a b => mtc (fun ε => (Φ ε).toBlocks₁₂) a * mtc X b) m]
    simp only [hQb, hb0.2.2.2, Matrix.zero_mul, zero_add]
  have key : ∀ n, mtc X n = ricCoeff φ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hcrit : ∀ b : Fin n, mtc (fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) (n - b) =
          critCoeff φ (n - b) := by
        intro b
        rw [hC, critCoeff]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ih c (by omega)]
      have hric' : (fun ε => (Φ ε).toBlocks₂₂ * X ε - X ε *
          ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε)) =ᶠ[𝓝 0] fun ε => (Φ ε).toBlocks₂₁ := by
        filter_upwards [hric] with ε hε
        rw [eq_sub_iff_add_eq] at hε
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hε]
        abel
      have heq := mtc_congr hric' n
      rw [mtc_sub (analyticAt_mul_entry hS hX) (analyticAt_mul_entry hX hCa), mtc_mul hS hX,
        mtc_mul hX hCa, hRb,
        sum_antidiag_first (fun a b => mtc (fun ε => (Φ ε).toBlocks₂₂) a * mtc X b) n,
        sum_antidiag_last (fun a b => mtc X a *
          mtc (fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) b) n] at heq
      simp only [hSb, hb0.1, mtc_zero] at heq
      have hC0 : (Φ 0).toBlocks₁₁ - (Φ 0).toBlocks₁₂ * X 0 = -1 := by
        rw [hX0, Matrix.mul_zero, sub_zero, h0]; simp
      rw [hC0] at heq
      -- `(I + E) Xₙ = Rₙ − ∑_{b < n} (S_{n−b} X_b − X_b C_{n−b})`
      have hlin : (1 + E) * mtc X n = (φ n).toBlocks₂₁ - ∑ b : Fin n,
          ((φ (n - b)).toBlocks₂₂ * ricCoeff φ b - ricCoeff φ b * critCoeff φ (n - b)) := by
        rw [← heq]
        have e1 : ∀ b : Fin n, (φ (n - b)).toBlocks₂₂ * ricCoeff φ b -
            ricCoeff φ b * critCoeff φ (n - b) = (φ (n - b)).toBlocks₂₂ * mtc X b -
            mtc X b * mtc (fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε) (n - b) := by
          intro b; rw [hcrit b, ih b b.isLt]
        simp only [e1, Finset.sum_sub_distrib, Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg,
          Matrix.mul_one]
        abel
      rw [ricCoeff_eq, hb0.1, ← hlin, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE,
        Matrix.one_mul]
  refine ⟨key, fun m => ?_⟩
  rw [hC m, critCoeff]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [key]

end Coefficients

/-! ## The effective `2 × 2` family and the critical exponent -/

section Branch

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The coefficients of `det F` for a `2 × 2` family with Taylor coefficients `f`:
`δₖ = ∑_{i+j=k} ((fᵢ)₀₀ (fⱼ)₁₁ − (fᵢ)₀₁ (fⱼ)₁₀)`, i.e. `½ ∑_{i+j=k} mixedDet(fᵢ, fⱼ)`. -/
def detCoeff (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), (f i 0 0 * f (k - i) 1 1 - f i 0 1 * f (k - i) 1 0)

/-- **The coefficients of the critical exponent.** For the Taylor coefficients `τ`, `δ` of the
trace and the determinant of the effective matrix, the coefficients of the root `κ` of
`κ² − τκ + δ = 0` with `κ(0) = 0`: `κ₀ = 0` and
`τ₀ κₙ = δₙ + ∑_{j=1}^{n−1} (κⱼ κ_{n−j} − τ_{n−j} κⱼ)`. -/
def kappaCoeff (τ δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (δ (k + 1) + ∑ a : Fin k, (kappaCoeff τ δ (a + 1) * kappaCoeff τ δ (k - a) -
      τ (k - a) * kappaCoeff τ δ (a + 1))) / τ 0
termination_by k => k
decreasing_by all_goals (have := a.isLt; omega)

/-- The complex spectrum of `−(I + ε F)` for a real `2 × 2` matrix `F` whose trace and
determinant are `κ + λ` and `κ λ`: exactly `−1 − εκ` and `−1 − ελ`. -/
@[tmio T, powerlib_foundation] theorem spectrum_neg_one_add_smul (F : Matrix (Fin 2) (Fin 2) ℝ)
    {ε κ l : ℝ} (hsum : κ + l = F.trace) (hprod : κ * l = F.det) (μ : ℂ) :
    μ ∈ spectrum ℂ ((-(1 + ε • F)).map (algebraMap ℝ ℂ)) ↔
      μ = ((-1 - ε * κ : ℝ) : ℂ) ∨ μ = ((-1 - ε * l : ℝ) : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map, Matrix.charpoly_fin_two]
  have htr : (-(1 + ε • F)).trace = -2 - ε * F.trace := by
    simp [Matrix.trace_fin_two]; ring
  have hdet : (-(1 + ε • F)).det = 1 + ε * F.trace + ε ^ 2 * F.det := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, htr, hdet]
  rw [← hsum, ← hprod]
  have e : μ ^ 2 - (algebraMap ℝ ℂ) (-2 - ε * (κ + l)) * μ +
      (algebraMap ℝ ℂ) (1 + ε * (κ + l) + ε ^ 2 * (κ * l)) =
      (μ - ((-1 - ε * κ : ℝ) : ℂ)) * (μ - ((-1 - ε * l : ℝ) : ℂ)) := by
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The effective family.** For a block family `Φ` with entries analytic at `0`,
`Φ(0) = diag(−I, E)` and `I + E` invertible there are, near `0`, a Riccati solution `X` and an
effective `2 × 2` family `F`, both with entries analytic at `0`, such that the decoupled critical
block is `P − Q X = −(I + ε F(ε))` for every `ε`, the Taylor coefficients of `F` are
`effCoeff (mtc Φ)`, and the lower block `S + X Q` tends to `E`. -/
@[tmio T, powerlib_foundation] theorem effective_family
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hE : IsUnit (1 + E).det) :
    ∃ (X : ℝ → Matrix Y (Fin 2) ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, AnalyticAt ℝ (fun ε => X ε i j) 0) ∧ (∀ i j, AnalyticAt ℝ (fun ε => F ε i j) 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), (Φ ε).toBlocks₂₂ * X ε - X ε * (Φ ε).toBlocks₁₁ =
        (Φ ε).toBlocks₂₁ - X ε * (Φ ε).toBlocks₁₂ * X ε) ∧
      (∀ ε, (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε = -(1 + ε • F ε)) ∧
      (∀ m, mtc F m = effCoeff (mtc Φ) m) ∧
      ContinuousAt (fun ε => (Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂) 0 ∧
      (Φ 0).toBlocks₂₂ + X 0 * (Φ 0).toBlocks₁₂ = E := by
  obtain ⟨X, hX, hX0, hric⟩ := riccati_analytic hΦ h0 hE
  obtain ⟨hXc, hCc⟩ := mtc_ricCoeff hΦ hX h0 hE hX0 hric
  set C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε
    with hCdef
  have hQ : ∀ i j, AnalyticAt ℝ (fun ε => (Φ ε).toBlocks₁₂ i j) 0 := fun i j => hΦ _ _
  have hCa : ∀ i j, AnalyticAt ℝ (fun ε => C ε i j) 0 := fun i j =>
    (hΦ (Sum.inl i) (Sum.inl j)).sub (analyticAt_mul_entry hQ hX i j)
  have hC0 : C 0 = -1 := by
    rw [hCdef]; dsimp only
    rw [hX0, Matrix.mul_zero, sub_zero, h0]; simp
  set g : Fin 2 → Fin 2 → ℝ → ℝ := fun i j ε => -C ε i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    with hg
  have hg0 : ∀ i j, g i j 0 = 0 := fun i j => by simp [hg, hC0]
  have hga : ∀ i j, AnalyticAt ℝ (g i j) 0 := fun i j => (hCa i j).neg.sub analyticAt_const
  set F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => Matrix.of fun i j => dslope (g i j) 0 ε
    with hFdef
  have hFa : ∀ i j, AnalyticAt ℝ (fun ε => F ε i j) 0 := by
    intro i j
    obtain ⟨p, hp⟩ := hga i j
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hCF : ∀ ε, C ε = -(1 + ε • F ε) := by
    intro ε
    ext i j
    have h := sub_smul_dslope (g i j) 0 ε
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at h
    have hF : F ε i j = dslope (g i j) 0 ε := rfl
    rw [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hF, h]
    change C ε i j = -((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + (-C ε i j - (1 : Matrix (Fin 2)
      (Fin 2) ℝ) i j))
    ring
  refine ⟨X, F, hX, hFa, hric, hCF, fun m => ?_, ?_, ?_⟩
  · have h1 := hCc (m + 1)
    have h2 : C = fun ε => (fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℝ)) ε - ε • F ε := by
      funext ε
      rw [hCF ε, neg_add']
    have hεF : ∀ i j, AnalyticAt ℝ (fun ε => (ε • F ε) i j) 0 := fun i j =>
      (analyticAt_id.mul (hFa i j) : AnalyticAt ℝ (fun ε => ε * F ε i j) 0)
    rw [h2, mtc_sub (f := fun _ => (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (g := fun ε => ε • F ε)
      (fun i j => analyticAt_const) hεF, mtc_const, mtc_id_smul hFa,
      ite_eq_right (Nat.succ_ne_zero m), zero_sub] at h1
    rw [effCoeff, ← h1, neg_neg]
  · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    simp only [Matrix.add_apply]
    exact ((hΦ (Sum.inr i) (Sum.inr j)).continuousAt).add
      ((analyticAt_mul_entry hX hQ i j).continuousAt)
  · rw [hX0, Matrix.zero_mul, add_zero, h0]; simp

/-- **The Taylor coefficients of the root.** If `κ, τ, δ` are analytic at `0`, `κ(0) = 0`,
`τ(0) ≠ 0` and `κ² − τκ + δ = 0` near `0`, then the Taylor coefficients of `κ` are
`kappaCoeff` of those of `τ` and `δ`. -/
@[tmio T, powerlib_foundation] theorem tc_root {κ τ δ : ℝ → ℝ} (hκ : AnalyticAt ℝ κ 0)
    (hτ : AnalyticAt ℝ τ 0) (hδ : AnalyticAt ℝ δ 0) (h0 : κ 0 = 0) (hτ0 : τ 0 ≠ 0)
    (hroot : ∀ᶠ ε in 𝓝 (0 : ℝ), κ ε * κ ε - τ ε * κ ε + δ ε = 0) :
    ∀ n, tc κ n = kappaCoeff (tc τ) (tc δ) n := by
  have heq : ∀ n, ∑ i ∈ range (n + 1), tc κ i * tc κ (n - i) -
      ∑ i ∈ range (n + 1), tc τ i * tc κ (n - i) + tc δ n = 0 := by
    intro n
    have h := tc_congr hroot n
    rw [tc_const, tc_add (f := fun ε => κ ε * κ ε - τ ε * κ ε) (g := δ) (by fun_prop) hδ,
      tc_sub (f := fun ε => κ ε * κ ε) (g := fun ε => τ ε * κ ε) (by fun_prop) (by fun_prop),
      tc_mul hκ hκ, tc_mul hτ hκ] at h
    rw [h]; split_ifs <;> rfl
  have hk0 : tc κ 0 = 0 := by rw [tc_zero, h0]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · rw [hk0, kappaCoeff]
    · rw [kappaCoeff]
      have hsum : ∀ a : Fin k, kappaCoeff (tc τ) (tc δ) (a + 1) * kappaCoeff (tc τ) (tc δ) (k - a) -
          tc τ (k - a) * kappaCoeff (tc τ) (tc δ) (a + 1) =
          tc κ (a + 1) * tc κ (k - a) - tc τ (k - a) * tc κ (a + 1) := by
        intro a
        rw [ih (a + 1) (by omega), ih (k - a) (by omega)]
      simp only [hsum]
      have h := heq (k + 1)
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ',
        Finset.sum_range_succ] at h
      simp only [Nat.sub_self, hk0, mul_zero, zero_mul, add_zero, Nat.sub_zero,
        Nat.add_sub_add_right] at h
      have hrefl : ∑ a ∈ range k, tc τ (a + 1) * tc κ (k - a) =
          ∑ a : Fin k, tc τ (k - a) * tc κ (a + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun a => tc τ (k - a) * tc κ (a + 1)),
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun a ha => ?_
        have := Finset.mem_range.mp ha
        rw [show k - (k - 1 - a) = a + 1 by omega, show k - 1 - a + 1 = k - a by omega]
      have hτ0' : tc τ 0 ≠ 0 := by rwa [tc_zero]
      rw [Finset.sum_sub_distrib]
      rw [hrefl, ← Fin.sum_univ_eq_sum_range (fun a => tc κ (a + 1) * tc κ (k - a))] at h
      field_simp
      linarith

/-- **The critical branch.** Let `Φ(ε) = [[P, Q], [R, S]]` on `Fin 2 ⊕ Y` have entries analytic
at `0`, `Φ(0) = diag(−I, E)` with `ρ(E) < 1`, and let the first-order matrix
`A = F₀ = effCoeff (mtc Φ) 0` (`= −P₁`) lie on the boundary, `det A = 0 > tr A`. Then there is a
function `κ`, analytic at `0`, `κ(0) = 0`, whose Taylor coefficients are `kappaCoeff` of the
coefficients of `tr F` and `det F` (`F` the effective matrix, coefficients `effCoeff (mtc Φ)`),
such that `μ(ε) = −1 − εκ(ε)` is a multiplier of `Φ(ε)` for all `ε` near `0`, and for all small
`ε > 0` every other multiplier lies strictly inside the unit circle. -/
@[tmio T, powerlib_foundation] theorem critical_branch
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hdet : (effCoeff (mtc Φ) 0).det = 0) (htr : (effCoeff (mtc Φ) 0).trace < 0) :
    ∃ κ : ℝ → ℝ, AnalyticAt ℝ κ 0 ∧ κ 0 = 0 ∧
      (∀ k, tc κ k = kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace)
        (detCoeff (effCoeff (mtc Φ))) k) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ((-1 - ε * κ ε : ℝ) : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ))) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)),
        μ = ((-1 - ε * κ ε : ℝ) : ℂ) ∨ ‖μ‖ < 1 := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨X, F, hX, hFa, hric, hCF, hFc, hS'c, hS'0⟩ := effective_family hΦ h0 hE
  set τ : ℝ → ℝ := fun ε => (F ε).trace with hτdef
  set δ : ℝ → ℝ := fun ε => (F ε).det with hδdef
  have hτe : τ = fun ε => F ε 0 0 + F ε 1 1 := by
    funext ε; simp [hτdef, Matrix.trace_fin_two]
  have hδe : δ = fun ε => F ε 0 0 * F ε 1 1 - F ε 0 1 * F ε 1 0 := by
    funext ε; simp [hδdef, Matrix.det_fin_two]
  have hτa : AnalyticAt ℝ τ 0 := by rw [hτe]; exact (hFa 0 0).add (hFa 1 1)
  have hδa : AnalyticAt ℝ δ 0 := by
    rw [hδe]; exact ((hFa 0 0).mul (hFa 1 1)).sub ((hFa 0 1).mul (hFa 1 0))
  have hτc : ∀ k, tc τ k = (effCoeff (mtc Φ) k).trace := by
    intro k
    rw [hτe, tc_add (hFa 0 0) (hFa 1 1), ← hFc k, Matrix.trace_fin_two]
    rfl
  have hδc : ∀ k, tc δ k = detCoeff (effCoeff (mtc Φ)) k := by
    intro k
    rw [hδe, tc_sub (f := fun ε => F ε 0 0 * F ε 1 1) (g := fun ε => F ε 0 1 * F ε 1 0)
      ((hFa 0 0).mul (hFa 1 1)) ((hFa 0 1).mul (hFa 1 0)), tc_mul (hFa 0 0) (hFa 1 1),
      tc_mul (hFa 0 1) (hFa 1 0), detCoeff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hFc, ← hFc]
    rfl
  have hτ0 : τ 0 < 0 := by rw [← tc_zero τ, hτc]; exact htr
  have hδ0 : δ 0 = 0 := by
    rw [← tc_zero δ, hδc, detCoeff, Finset.sum_range_one, Nat.sub_zero, ← Matrix.det_fin_two,
      hdet]
  set D : ℝ → ℝ := fun ε => τ ε ^ 2 - 4 * δ ε with hDdef
  have hDa : AnalyticAt ℝ D 0 := (hτa.pow 2).sub (analyticAt_const.mul hδa)
  have hD0 : 0 < D 0 := by
    rw [hDdef]; dsimp only
    rw [hδ0, mul_zero, sub_zero]
    nlinarith
  set κ : ℝ → ℝ := fun ε => (τ ε + Real.sqrt (D ε)) / 2 with hκdef
  set l : ℝ → ℝ := fun ε => (τ ε - Real.sqrt (D ε)) / 2 with hldef
  have hκa : AnalyticAt ℝ κ 0 := by
    have : ContDiffAt ℝ ω κ 0 :=
      ((hτa.contDiffAt).add ((hDa.contDiffAt).sqrt hD0.ne')).div_const 2
    exact this.analyticAt
  have hsqrt0 : Real.sqrt (D 0) = -τ 0 := by
    rw [hDdef]; dsimp only
    rw [hδ0, mul_zero, sub_zero, Real.sqrt_sq_eq_abs, abs_of_neg hτ0]
  have hκ0 : κ 0 = 0 := by rw [hκdef]; dsimp only; rw [hsqrt0]; ring
  have hDpos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < D ε := hDa.continuousAt.eventually (lt_mem_nhds hD0)
  have hsp : ∀ ε, 0 ≤ D ε → κ ε + l ε = (F ε).trace ∧ κ ε * l ε = (F ε).det := by
    intro ε hε
    have hs := Real.sq_sqrt hε
    constructor
    · rw [hκdef, hldef]; dsimp only; ring
    · rw [hκdef, hldef]; dsimp only
      have e : (τ ε + Real.sqrt (D ε)) / 2 * ((τ ε - Real.sqrt (D ε)) / 2) =
          (τ ε ^ 2 - Real.sqrt (D ε) ^ 2) / 4 := by ring
      rw [e, hs, hDdef]; dsimp only; ring
  have hroot : ∀ᶠ ε in 𝓝 (0 : ℝ), κ ε * κ ε - τ ε * κ ε + δ ε = 0 := by
    filter_upwards [hDpos] with ε hε
    obtain ⟨h1, h2⟩ := hsp ε hε.le
    have : τ ε = κ ε + l ε := h1.symm
    have h2' : δ ε = κ ε * l ε := h2.symm
    rw [this, h2']; ring
  have htc := tc_root hκa hτa hδa hκ0 hτ0.ne hroot
  have hτfun : tc τ = fun k => (effCoeff (mtc Φ) k).trace := funext hτc
  have hδfun : tc δ = detCoeff (effCoeff (mtc Φ)) := funext hδc
  have hspecC : ∀ ε, 0 ≤ D ε → ∀ μ : ℂ, μ ∈ spectrum ℂ
      (((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).map (algebraMap ℝ ℂ)) ↔
        μ = ((-1 - ε * κ ε : ℝ) : ℂ) ∨ μ = ((-1 - ε * l ε : ℝ) : ℂ) := by
    intro ε hε μ
    rw [hCF ε]
    exact spectrum_neg_one_add_smul (F ε) (hsp ε hε).1 (hsp ε hε).2 μ
  have hspecΦ : ∀ ε, (Φ ε).toBlocks₂₂ * X ε - X ε * (Φ ε).toBlocks₁₁ =
      (Φ ε).toBlocks₂₁ - X ε * (Φ ε).toBlocks₁₂ * X ε →
      spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
        spectrum ℂ (((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).map (algebraMap ℝ ℂ)) ∪
          spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    intro ε hε
    have := BlockDecoupling.spectrum_decoupled _ _ _ _ hε
    rwa [Matrix.fromBlocks_toBlocks] at this
  refine ⟨κ, hκa, hκ0, fun k => by rw [htc, hτfun, hδfun], ?_, ?_⟩
  · filter_upwards [hric, hDpos] with ε hR hD
    rw [hspecΦ ε hR]
    exact Or.inl ((hspecC ε hD.le _).2 (Or.inl rfl))
  · obtain ⟨c, η, hc0, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    have hS'near : ∀ᶠ ε in 𝓝 (0 : ℝ),
        ‖(Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
      have := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
      filter_upwards [this] with ε hε
      rwa [dist_eq_norm, hS'0] at hε
    have hlc : ContinuousAt l 0 :=
      ((hτa.continuousAt).sub ((hDa.continuousAt).sqrt)).div_const 2
    have hl0 : l 0 = τ 0 := by rw [hldef]; dsimp only; rw [hsqrt0]; ring
    have hl1 : ∀ᶠ ε in 𝓝 (0 : ℝ), l ε < τ 0 / 2 :=
      hlc.eventually (gt_mem_nhds (by rw [hl0]; linarith))
    have hl2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * τ 0 < l ε :=
      hlc.eventually (lt_mem_nhds (by rw [hl0]; linarith))
    have hεs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * -τ 0 < 1 := by
      have : Tendsto (fun ε : ℝ => ε * -τ 0) (𝓝[>] 0) (𝓝 (0 * -τ 0)) :=
        ((continuous_id.mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hDpos,
      nhdsWithin_le_nhds hS'near, nhdsWithin_le_nhds hl1, nhdsWithin_le_nhds hl2, hεs,
      self_mem_nhdsWithin] with ε hR hD hS h1 h2 hε hε0
    have hε0' : (0 : ℝ) < ε := hε0
    intro μ hμ
    rw [hspecΦ ε hR] at hμ
    rcases hμ with hμ | hμ
    · rcases (hspecC ε hD.le μ).1 hμ with h | h
      · exact Or.inl h
      · right
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> nlinarith
    · exact Or.inr ((hin _ hS μ hμ).trans hc1)

/-! ## The verdict at every order -/

/-- Below the first nonvanishing coefficient: if `κ₁ = ⋯ = κ_{k−1} = 0` (`k ≥ 1`), then
`κₖ = δₖ/τ₀`. -/
@[tmio T, powerlib_foundation] theorem kappaCoeff_eq_of_vanish (τ δ : ℕ → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ j < k, kappaCoeff τ δ j = 0) : kappaCoeff τ δ k = δ k / τ 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [kappaCoeff, Finset.sum_eq_zero, add_zero]
  intro a _
  rw [hk (a + 1) (by omega)]
  ring

/-- The first nonvanishing coefficients of `κ` and of `δ = det F` have the same order:
`κ₁ = ⋯ = κ_{k−1} = 0` iff `δ₁ = ⋯ = δ_{k−1} = 0` (`τ₀ ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem kappaCoeff_vanish_iff (τ δ : ℕ → ℝ) (hτ0 : τ 0 ≠ 0)
    (k : ℕ) : (∀ j < k, kappaCoeff τ δ j = 0) ↔ ∀ j < k, 1 ≤ j → δ j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h j hj hj1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (ih.mp fun i hi => h i (by omega)) j hj hj1
      · have e := kappaCoeff_eq_of_vanish τ δ hj1 fun i hi => h i (by omega)
        rw [h j (by omega)] at e
        exact (div_eq_zero_iff.mp e.symm).resolve_right hτ0
    · intro h j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (ih.mpr fun i hi hi1 => h i (by omega) hi1) j hj
      · rcases Nat.eq_zero_or_pos j with rfl | hj1
        · rw [kappaCoeff]
        · rw [kappaCoeff_eq_of_vanish τ δ hj1 (ih.mpr fun i hi hi1 => h i (by omega) hi1),
            h j (by omega) hj1, zero_div]

/-- **The verdict at every order.** Under the hypotheses of `critical_branch`, let
`κₖ = kappaCoeff …` be the first nonvanishing Taylor coefficient of the critical exponent
(`κ₁ = ⋯ = κ_{k−1} = 0`). For all small `ε > 0`: `κₖ < 0` puts every multiplier of `Φ(ε)` inside
the unit circle (the critical one is `−1 − εκ(ε) ∈ (−1, 0)`), `κₖ > 0` gives a multiplier
`−1 − εκ(ε) < −1`. -/
@[tmio T, powerlib_foundation] theorem branch_verdict
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hdet : (effCoeff (mtc Φ) 0).det = 0) (htr : (effCoeff (mtc Φ) 0).trace < 0) {k : ℕ}
    (hk : ∀ j < k, kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace)
      (detCoeff (effCoeff (mtc Φ))) j = 0) :
    (kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace) (detCoeff (effCoeff (mtc Φ))) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Φ ε).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace) (detCoeff (effCoeff (mtc Φ))) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  obtain ⟨κ, hκa, hκ0, hκc, hmem, hloc⟩ := critical_branch hΦ h0 hρ hdet htr
  have hk' : ∀ j < k, tc κ j = 0 := fun j hj => by rw [hκc]; exact hk j hj
  have hκs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |κ ε| < 1 ∧ ε < 1 := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |κ ε| < 1 := by
      have : ContinuousAt (fun ε => |κ ε|) 0 := hκa.continuousAt.abs
      exact this.eventually (gt_mem_nhds (by show |κ 0| < 1; rw [hκ0, abs_zero]; exact one_pos))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with ε h1 h2
    exact ⟨h1, h2⟩
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · have hκn := eventually_neg_of_tc hκa hk' (by rw [hκc]; exact hneg)
    filter_upwards [hκn, hloc, hκs, self_mem_nhdsWithin] with ε hn hl hs hε0
    have hε0' : (0 : ℝ) < ε := hε0
    intro μ v hv hΦv
    have hμ := LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨v, hv, hΦv⟩
    rcases hl μ hμ with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      obtain ⟨hs1, hs2⟩ := hs
      rw [abs_lt] at hs1
      constructor <;> nlinarith
    · exact h
  · have hκp := eventually_pos_of_tc hκa hk' (by rw [hκc]; exact hpos)
    filter_upwards [hκp, nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ε hp hm hε0
    have hε0' : (0 : ℝ) < ε := hε0
    refine ⟨_, hm, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_neg (by nlinarith)]
    nlinarith

/-- The verdict in terms of the coefficients `δₖ = detCoeff` of `det F`: if
`δ₁ = ⋯ = δ_{k−1} = 0`, then `δₖ > 0` gives Schur stability and `δₖ < 0` Floquet instability for
all small `ε > 0` (`κₖ = δₖ/τ₀`, `τ₀ = tr F₀ < 0`). -/
@[tmio T, powerlib_foundation] theorem branch_verdict_det
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hdet : (effCoeff (mtc Φ) 0).det = 0) (htr : (effCoeff (mtc Φ) 0).trace < 0) {k : ℕ}
    (hk : ∀ j < k, detCoeff (effCoeff (mtc Φ)) j = 0) :
    (0 < detCoeff (effCoeff (mtc Φ)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Φ ε).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (detCoeff (effCoeff (mtc Φ)) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  have hκk : ∀ j < k, kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace)
      (detCoeff (effCoeff (mtc Φ))) j = 0 :=
    (kappaCoeff_vanish_iff _ _ htr.ne k).mpr fun j hj _ => hk j hj
  have hv := branch_verdict hΦ h0 hρ hdet htr hκk
  have hd0 : detCoeff (effCoeff (mtc Φ)) 0 = 0 := by
    rw [detCoeff, Finset.sum_range_one, Nat.sub_zero, ← Matrix.det_fin_two, hdet]
  refine ⟨fun hpos => hv.1 ?_, fun hneg => hv.2 ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hd0] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [kappaCoeff_eq_of_vanish _ _ hk1 hκk]
      exact div_neg_of_pos_of_neg hpos htr
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hd0] at hneg; exact absurd hneg (lt_irrefl 0)
    · rw [kappaCoeff_eq_of_vanish _ _ hk1 hκk]
      exact div_pos_of_neg_of_neg hneg htr

/-- **Every coefficient vanishes.** Under the hypotheses of `critical_branch`, if every Taylor
coefficient of the critical exponent vanishes, then (analyticity) `κ = 0` near `0`: for all small
`ε > 0` the multiplier `−1` is exact — `Φ(ε) v = −v` for a real `v ≠ 0` (for a monodromy, a
solution with `x((n + 1)T) = −x(nT)`, bounded and not decaying) — and every multiplier has modulus
`≤ 1`: neither Schur stable nor Floquet unstable (`FlatBranch.branch_flat_simple`: `−1` is
simple and the others lie strictly inside the unit circle, so the system is Lyapunov stable). -/
@[tmio T, powerlib_foundation] theorem branch_flat
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hdet : (effCoeff (mtc Φ) 0).det = 0) (htr : (effCoeff (mtc Φ) 0).trace < 0)
    (hflat : ∀ k, kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace)
      (detCoeff (effCoeff (mtc Φ))) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ v : Fin 2 ⊕ Y → ℝ, v ≠ 0 ∧ Φ ε *ᵥ v = -v) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  obtain ⟨κ, hκa, hκ0, hκc, hmem, hloc⟩ := critical_branch hΦ h0 hρ hdet htr
  have hz := eventually_eq_zero_of_tc hκa fun k => by rw [hκc]; exact hflat k
  filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hmem, hloc] with ε hz hm hl
  rw [hz, mul_zero, sub_zero] at hm hl
  push_cast at hm hl
  refine ⟨?_, hm, fun μ hμ => ?_⟩
  · -- a real eigenvector for the real eigenvalue `−1`
    have hroot : (Φ ε).charpoly.IsRoot (-1) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
        Polynomial.eval_map] at hm
      have h2 : Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (-1)) (Φ ε).charpoly = 0 := by
        simpa using hm
      rw [Polynomial.eval₂_at_apply] at h2
      exact (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
    have hsp : (-1 : ℝ) ∈ spectrum ℝ (Φ ε) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hsp
    obtain ⟨v, hv⟩ := hsp.exists_hasEigenvector
    refine ⟨v, hv.2, ?_⟩
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  · rcases hl μ hμ with h | h
    · rw [h]; simp
    · exact h.le

end Branch

/-! ## The first coefficients in closed form -/

section LowOrders

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The `ε⁴` coefficient of the decoupled critical block, from the block coefficients
`Pₙ, Qₙ, Rₙ, Sₙ` of `Φ` (`P₀ = −I`, `Q₀ = R₀ = 0`, `S₀ = E`, `G = (I + E)⁻¹`):
`F₃ = −P₄ + Q₁X₃ + Q₂X₂ + Q₃X₁` with `X₁ = G R₁`, `X₂ = G (R₂ − S₁X₁ + X₁P₁)`,
`X₃ = G (R₃ − S₂X₁ + X₁(P₂ − Q₁X₁) − S₁X₂ + X₂P₁)` (`effCoeff_three`). -/
def effFourth {Z : Type*} [Fintype Z] [DecidableEq Z] (P₁ P₂ P₄ : Matrix Z Z ℝ)
    (Q₁ Q₂ Q₃ : Matrix Z Y ℝ) (R₁ R₂ R₃ : Matrix Y Z ℝ) (E S₁ S₂ : Matrix Y Y ℝ) :
    Matrix Z Z ℝ :=
  -P₄ + Q₁ * ((1 + E)⁻¹ * (R₃ - S₂ * ((1 + E)⁻¹ * R₁) + (1 + E)⁻¹ * R₁ * (P₂ - Q₁ * ((1 + E)⁻¹ *
      R₁)) - S₁ * ((1 + E)⁻¹ * (R₂ - S₁ * ((1 + E)⁻¹ * R₁) + (1 + E)⁻¹ * R₁ * P₁)) +
      (1 + E)⁻¹ * (R₂ - S₁ * ((1 + E)⁻¹ * R₁) + (1 + E)⁻¹ * R₁ * P₁) * P₁)) +
    Q₂ * ((1 + E)⁻¹ * (R₂ - S₁ * ((1 + E)⁻¹ * R₁) + (1 + E)⁻¹ * R₁ * P₁)) +
    Q₃ * ((1 + E)⁻¹ * R₁)

variable (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

@[tmio T, powerlib_foundation] private theorem ricCoeff_zero' (h : (φ 0).toBlocks₂₁ = 0) :
    ricCoeff φ 0 = 0 := by
  rw [ricCoeff_eq, h]; simp

@[tmio T, powerlib_foundation] private theorem ricCoeff_one' (h : (φ 0).toBlocks₂₁ = 0) :
    ricCoeff φ 1 = (1 + (φ 0).toBlocks₂₂)⁻¹ * (φ 1).toBlocks₂₁ := by
  rw [ricCoeff_eq, Fin.sum_univ_one]
  simp [ricCoeff_zero' φ h]

@[tmio T, powerlib_foundation] private theorem critCoeff_one' (h : (φ 0).toBlocks₂₁ = 0) :
    critCoeff φ 1 = (φ 1).toBlocks₁₁ := by
  rw [critCoeff, Fin.sum_univ_one]
  simp [ricCoeff_zero' φ h]

@[tmio T, powerlib_foundation] private theorem critCoeff_two' (h : (φ 0).toBlocks₂₁ = 0) :
    critCoeff φ 2 = (φ 2).toBlocks₁₁ - (φ 1).toBlocks₁₂ * ricCoeff φ 1 := by
  rw [critCoeff, Fin.sum_univ_two]
  simp [ricCoeff_zero' φ h]

@[tmio T, powerlib_foundation] private theorem ricCoeff_two' (h : (φ 0).toBlocks₂₁ = 0) :
    ricCoeff φ 2 = (1 + (φ 0).toBlocks₂₂)⁻¹ * ((φ 2).toBlocks₂₁ -
      (φ 1).toBlocks₂₂ * ricCoeff φ 1 + ricCoeff φ 1 * critCoeff φ 1) := by
  rw [ricCoeff_eq, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, ricCoeff_zero' φ h, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_add]
  congr 1
  abel

@[tmio T, powerlib_foundation] private theorem critCoeff_three' (h : (φ 0).toBlocks₂₁ = 0) :
    critCoeff φ 3 = (φ 3).toBlocks₁₁ - (φ 2).toBlocks₁₂ * ricCoeff φ 1 -
      (φ 1).toBlocks₁₂ * ricCoeff φ 2 := by
  rw [critCoeff, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ricCoeff_zero' φ h, Matrix.mul_zero,
    zero_add]
  rw [sub_sub]

@[tmio T, powerlib_foundation] private theorem ricCoeff_three' (h : (φ 0).toBlocks₂₁ = 0) :
    ricCoeff φ 3 = (1 + (φ 0).toBlocks₂₂)⁻¹ * ((φ 3).toBlocks₂₁ -
      (φ 2).toBlocks₂₂ * ricCoeff φ 1 + ricCoeff φ 1 * critCoeff φ 2 -
      (φ 1).toBlocks₂₂ * ricCoeff φ 2 + ricCoeff φ 2 * critCoeff φ 1) := by
  rw [ricCoeff_eq, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, ricCoeff_zero' φ h,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add]
  congr 1
  abel

@[tmio T, powerlib_foundation] private theorem critCoeff_four' (h : (φ 0).toBlocks₂₁ = 0) :
    critCoeff φ 4 = (φ 4).toBlocks₁₁ - (φ 3).toBlocks₁₂ * ricCoeff φ 1 -
      (φ 2).toBlocks₁₂ * ricCoeff φ 2 - (φ 1).toBlocks₁₂ * ricCoeff φ 3 := by
  rw [critCoeff, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ricCoeff_zero' φ h, Matrix.mul_zero,
    zero_add]
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e3]
  abel

/-- `F₀ = −P₁`. -/
@[tmio T, powerlib_foundation] theorem effCoeff_zero (h : (φ 0).toBlocks₂₁ = 0) :
    effCoeff φ 0 = -(φ 1).toBlocks₁₁ := by
  rw [effCoeff, critCoeff_one' φ h]

/-- `F₁ = −P₂ + Q₁ (I + E)⁻¹ R₁` (the second-order effective matrix `N_eff` of
`BlockDecoupling.decoupled_block_second`). -/
@[tmio T, powerlib_foundation] theorem effCoeff_one (h : (φ 0).toBlocks₂₁ = 0) :
    effCoeff φ 1 = -(φ 2).toBlocks₁₁ +
      (φ 1).toBlocks₁₂ * (1 + (φ 0).toBlocks₂₂)⁻¹ * (φ 1).toBlocks₂₁ := by
  rw [effCoeff, critCoeff_two' φ h, ricCoeff_one' φ h, Matrix.mul_assoc]
  abel

/-- `F₂ = BlockDecoupling.effThird 1 (−P₁) (−P₃) Q₁ Q₂ R₁ R₂ E S₁` (the third-order effective
matrix `N_eff3` of `BlockDecoupling.decoupled_block_third`, with `T M = −P₁`). -/
@[tmio T, powerlib_foundation] theorem effCoeff_two (h : (φ 0).toBlocks₂₁ = 0) :
    effCoeff φ 2 = BlockDecoupling.effThird 1 (-(φ 1).toBlocks₁₁) (-(φ 3).toBlocks₁₁)
      (φ 1).toBlocks₁₂ (φ 2).toBlocks₁₂ (φ 1).toBlocks₂₁ (φ 2).toBlocks₂₁ (φ 0).toBlocks₂₂
      (φ 1).toBlocks₂₂ := by
  rw [effCoeff, critCoeff_three' φ h, ricCoeff_two' φ h, ricCoeff_one' φ h, critCoeff_one' φ h,
    BlockDecoupling.effThird]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, one_smul, Matrix.mul_neg]
  abel

/-- `F₃ = effFourth P₁ P₂ P₄ Q₁ Q₂ Q₃ R₁ R₂ R₃ E S₁ S₂`. -/
@[tmio T, powerlib_foundation] theorem effCoeff_three (h : (φ 0).toBlocks₂₁ = 0) :
    effCoeff φ 3 = effFourth (φ 1).toBlocks₁₁ (φ 2).toBlocks₁₁ (φ 4).toBlocks₁₁
      (φ 1).toBlocks₁₂ (φ 2).toBlocks₁₂ (φ 3).toBlocks₁₂ (φ 1).toBlocks₂₁ (φ 2).toBlocks₂₁
      (φ 3).toBlocks₂₁ (φ 0).toBlocks₂₂ (φ 1).toBlocks₂₂ (φ 2).toBlocks₂₂ := by
  rw [effCoeff, critCoeff_four' φ h, ricCoeff_three' φ h, ricCoeff_two' φ h, critCoeff_two' φ h,
    ricCoeff_one' φ h, critCoeff_one' φ h, effFourth]
  abel

/-- The first coefficients of `det F`: `δ₀ = det F₀`, `δ₁ = mixedDet(F₀, F₁)`,
`δ₂ = det F₁ + mixedDet(F₀, F₂)`, `δ₃ = mixedDet(F₁, F₂) + mixedDet(F₀, F₃)`. -/
@[tmio T, powerlib_foundation] theorem detCoeff_low (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    detCoeff f 0 = (f 0).det ∧ detCoeff f 1 = Boundary.mixedDet (f 0) (f 1) ∧
      detCoeff f 2 = (f 1).det + Boundary.mixedDet (f 0) (f 2) ∧
      detCoeff f 3 = Boundary.mixedDet (f 1) (f 2) + Boundary.mixedDet (f 0) (f 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [detCoeff, Finset.sum_range_succ, Boundary.mixedDet, Matrix.det_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The first coefficients of the critical exponent: `κ₁ = δ₁/τ₀`; if `δ₁ = 0`, `κ₂ = δ₂/τ₀`; if
`δ₁ = δ₂ = 0`, `κ₃ = δ₃/τ₀`. -/
@[tmio T, powerlib_foundation] theorem kappaCoeff_low (τ δ : ℕ → ℝ) (hτ0 : τ 0 ≠ 0) :
    kappaCoeff τ δ 1 = δ 1 / τ 0 ∧ (δ 1 = 0 → kappaCoeff τ δ 2 = δ 2 / τ 0) ∧
      (δ 1 = 0 → δ 2 = 0 → kappaCoeff τ δ 3 = δ 3 / τ 0) := by
  have hv := kappaCoeff_vanish_iff τ δ hτ0
  refine ⟨kappaCoeff_eq_of_vanish τ δ le_rfl ((hv 1).mpr fun j hj hj1 => by omega),
    fun h1 => kappaCoeff_eq_of_vanish τ δ (by norm_num) ((hv 2).mpr fun j hj hj1 => ?_),
    fun h1 h2 => kappaCoeff_eq_of_vanish τ δ (by norm_num) ((hv 3).mpr fun j hj hj1 => ?_)⟩
  · obtain rfl : j = 1 := by omega
    exact h1
  · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · exact h1
    · exact h2

/-- The recursion of `kappaCoeff` unfolded for `k = 1, …, 6`, with no hypothesis. -/
@[tmio T, powerlib_foundation] theorem kappaCoeff_unfold_six (τ δ : ℕ → ℝ) :
    kappaCoeff τ δ 1 = δ 1 / τ 0 ∧
    kappaCoeff τ δ 2 = (δ 2 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 1 -
      τ 1 * kappaCoeff τ δ 1)) / τ 0 ∧
    kappaCoeff τ δ 3 = (δ 3 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 2))) / τ 0 ∧
    kappaCoeff τ δ 4 = (δ 4 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 3 - τ 3 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 2) +
      (kappaCoeff τ δ 3 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 3))) / τ 0 ∧
    kappaCoeff τ δ 5 = (δ 5 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 4 - τ 4 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 3 - τ 3 * kappaCoeff τ δ 2) +
      (kappaCoeff τ δ 3 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 3) +
      (kappaCoeff τ δ 4 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 4))) / τ 0 ∧
    kappaCoeff τ δ 6 = (δ 6 + (kappaCoeff τ δ 1 * kappaCoeff τ δ 5 - τ 5 * kappaCoeff τ δ 1 +
      (kappaCoeff τ δ 2 * kappaCoeff τ δ 4 - τ 4 * kappaCoeff τ δ 2) +
      (kappaCoeff τ δ 3 * kappaCoeff τ δ 3 - τ 3 * kappaCoeff τ δ 3) +
      (kappaCoeff τ δ 4 * kappaCoeff τ δ 2 - τ 2 * kappaCoeff τ δ 4) +
      (kappaCoeff τ δ 5 * kappaCoeff τ δ 1 - τ 1 * kappaCoeff τ δ 5))) / τ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [kappaCoeff] <;> simp [Fin.sum_univ_succ, add_assoc] <;>
    ring

end LowOrders

/-! ## Analyticity is needed: a smooth flat counterexample -/

section Smooth

/-- A smooth function vanishing on `(−∞, 0]` is flat at `0`. -/
@[tmio T, powerlib_foundation] theorem iteratedDeriv_eq_zero_of_nonpos {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ x ≤ 0, f x = 0) (k : ℕ) : iteratedDeriv k f 0 = 0 := by
  have hu : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hneg : ∀ x < 0, iteratedDeriv k f x = 0 := by
    intro x hx
    have hloc : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact h0 y (le_of_lt hy)
    rw [hloc.iteratedDeriv_eq k, iteratedDeriv_const]
    split_ifs <;> rfl
  have ht : Tendsto (iteratedDeriv k f) (𝓝[<] 0) (𝓝 (iteratedDeriv k f 0)) :=
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : iteratedDeriv k f =ᶠ[𝓝[<] 0] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hneg x hx
  exact tendsto_nhds_unique (ht.congr' hz) tendsto_const_nhds

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- For a block-diagonal coefficient sequence (`Rₙ = 0`) the Riccati coefficients vanish. -/
@[tmio T, powerlib_foundation] private theorem ricCoeff_of_diag
    (φ : ℕ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (hR : ∀ n, (φ n).toBlocks₂₁ = 0) (n : ℕ) :
    ricCoeff φ n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [ricCoeff_eq, hR, Finset.sum_eq_zero, sub_zero, Matrix.mul_zero]
    intro b _
    rw [ih b b.isLt, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- **Without analyticity the coefficients do not decide.** There is a block family with
smooth (`C^∞`, not analytic) entries, `Φ(0) = diag(−I, 0)`, on the first-order boundary
(`det F₀ = 0 > tr F₀`), whose effective coefficients are those of an analytic flat family — every
`δₖ = detCoeff` and every `κₖ = kappaCoeff` vanishes — yet `Φ(ε)` has a multiplier of modulus
`> 1` for every `ε > 0`: `Φ(ε) = diag(−1 − ε e^{−1/ε}, −1 + ε, 0)` (`expNegInvGlue`). So the
conclusion of `branch_flat` fails for smooth families; only analyticity makes a flat `κ` vanish. -/
@[tmio T, powerlib_foundation] theorem smooth_flat_counterexample :
    ∃ Φ : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ,
      (∀ i j, ContDiff ℝ ∞ (fun ε => Φ ε i j)) ∧ Φ 0 = fromBlocks (-1) 0 0 0 ∧
      spectralRadius ℂ ((0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) < 1 ∧
      (effCoeff (mtc Φ) 0).det = 0 ∧ (effCoeff (mtc Φ) 0).trace < 0 ∧
      (∀ k, detCoeff (effCoeff (mtc Φ)) k = 0) ∧
      (∀ k, kappaCoeff (fun k => (effCoeff (mtc Φ) k).trace)
        (detCoeff (effCoeff (mtc Φ))) k = 0) ∧
      ∀ ε, 0 < ε → ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖ := by
  classical
  set h : ℝ → ℝ := fun ε => ε * expNegInvGlue ε with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_id.mul expNegInvGlue.contDiff
  have hh0 : ∀ x ≤ 0, h x = 0 := fun x hx => by
    rw [hh]; dsimp only; rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
  have hflat : ∀ k, iteratedDeriv k h 0 = 0 := iteratedDeriv_eq_zero_of_nonpos hhs hh0
  set P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => !![-1 - h ε, 0; 0, -1 + ε] with hP
  set Φ : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun ε => fromBlocks (P ε) 0 0 0
    with hΦ
  -- the entries
  have hent : ∀ (i j : Fin 2) ε, Φ ε (Sum.inl i) (Sum.inl j) = P ε i j := fun i j ε => rfl
  have hsm : ∀ i j, ContDiff ℝ ∞ (fun ε => Φ ε i j) := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp only [hΦ, hP, fromBlocks_apply₁₁] <;>
        simp <;> first | exact contDiff_const | exact contDiff_const.sub hhs |
          exact contDiff_const.add contDiff_id
    all_goals simp [hΦ]; exact contDiff_const
  -- the Taylor coefficients of the critical block
  have htc11 : ∀ k, tc (fun ε => P ε 0 0) (k + 1) = 0 := by
    intro k
    have e : (fun ε => P ε 0 0) = fun ε => (fun _ => (-1 : ℝ)) ε - h ε := by
      funext ε; simp [hP]
    rw [tc, e, iteratedDeriv_fun_sub contDiffAt_const
      ((hhs.contDiffAt (x := 0)).of_le (by exact_mod_cast le_top)), iteratedDeriv_const, hflat]
    simp
  have htc22 : ∀ k, tc (fun ε => P ε 1 1) (k + 1) = if k = 0 then 1 else 0 := by
    intro k
    have e : (fun ε => P ε 1 1) = fun ε => (fun _ => (-1 : ℝ)) ε + ε := by
      funext ε; simp [hP]
    rw [tc, e, iteratedDeriv_fun_add (f := fun _ => (-1 : ℝ)) (g := fun x => x) contDiffAt_const
      (contDiffAt_id : ContDiffAt ℝ _ (fun x : ℝ => x) 0), iteratedDeriv_const,
      iteratedDeriv_fun_id_zero]
    rcases k with _ | k <;> simp
  have htc12 : ∀ k, tc (fun ε => P ε 0 1) k = 0 := by
    intro k; simp [hP, tc]
  have htc21 : ∀ k, tc (fun ε => P ε 1 0) k = 0 := by
    intro k; simp [hP, tc]
  have hR : ∀ n, (mtc Φ n).toBlocks₂₁ = 0 := by
    intro n; ext i j
    simp [Matrix.toBlocks₂₁, mtc_apply, hΦ, tc]
  have heff : ∀ m, effCoeff (mtc Φ) m = !![0, 0; 0, if m = 0 then -1 else 0] := by
    intro m
    rw [effCoeff, critCoeff, Finset.sum_eq_zero, sub_zero]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.neg_apply, Matrix.toBlocks₁₁, Matrix.of_apply, mtc_apply, hent,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      · rw [htc11]; simp
      · rw [htc12]; simp
      · rw [htc21]; simp
      · rw [htc22]; split_ifs <;> simp
    · intro c _
      rw [ricCoeff_of_diag _ hR, Matrix.mul_zero]
  have hdet0 : ∀ k, detCoeff (effCoeff (mtc Φ)) k = 0 := by
    intro k
    rw [detCoeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [heff, heff]; simp
  refine ⟨Φ, hsm, ?_, ?_, ?_, ?_, hdet0, ?_, ?_⟩
  · simp only [hΦ, hP]
    rw [hh0 0 le_rfl]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.map_zero _ (map_zero _), spectrum.spectralRadius_zero]
    exact zero_lt_one
  · rw [heff]; simp [Matrix.det_fin_two]
  · rw [heff]; simp [Matrix.trace_fin_two]
  · intro k
    have hv := (kappaCoeff_vanish_iff (fun k => (effCoeff (mtc Φ) k).trace)
      (detCoeff (effCoeff (mtc Φ))) (by rw [heff]; simp [Matrix.trace_fin_two]) (k + 1)).mpr
      (fun j _ _ => hdet0 j)
    exact hv k (Nat.lt_succ_self k)
  · intro ε hε
    have hg : 0 < expNegInvGlue ε := expNegInvGlue.pos_of_pos hε
    refine ⟨((-1 - h ε : ℝ) : ℂ), LTI.mem_spectrum_iff_exists_eigvec.mpr
      ⟨Pi.single (Sum.inl 0) 1, ?_, ?_⟩, ?_⟩
    · intro h0
      have := congrFun h0 (Sum.inl 0)
      simp at this
    · funext i
      rcases i with i | i
      · fin_cases i <;> simp [Matrix.mulVec, dotProduct, hΦ, hP, Pi.single_apply]
      · simp [Matrix.mulVec, dotProduct, hΦ, Pi.single_apply]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by rw [hh]; dsimp only; nlinarith)]
      rw [hh]; dsimp only
      nlinarith [mul_pos hε hg]

end Smooth

end powerlib.ParametricResonance.CriticalBranch
