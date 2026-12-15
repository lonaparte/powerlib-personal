import theorem.Periodic.BoundaryRateC1

/-! # Necessity at the boundary rate: decay of the solutions that exist is not enough

`AndronovWittBoundaryRateLocal.norm_sectionMatrix_pow_le_of_decay_local` reads the power bound
`‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` off orbital decay at the rate `λ` for a field of class `C¹` without a
global Lipschitz bound, and assumes that every point near `p = x_*(0)` starts a solution on
`[0, ∞)`. This module shows that the existence cannot simply be dropped: the decay of those
solutions that do exist on `[0, ∞)` does not give the power bound. The decay has to be asked of
the solutions on finite intervals `[0, τ]`; then existence follows and the power bound holds
(`AndronovWittBoundaryRateLocal.norm_sectionMatrix_pow_le_of_decay_Icc`).

* **The field and the cycle** (`blowField`): on `ℝ³`, `ż = (−z₁, z₀, z₂ + z₂³)`, a rotation
  times the scalar field `ż = z + z³`, with the `2π`-periodic orbit
  `γ(t) = (cos t, sin t, 0)` (`BoundaryRateC1.c1Cycle`). The field is polynomial, hence of class
  `C¹` with a locally Lipschitz derivative (`contDiff_blowField`).
* **Blow-up off the plane** (`eq_zero_of_cubic`, `third_eq_zero`): a solution of `ż = z + z³` on
  `[a, ∞)` vanishes at `a` (`w = z²` does not decrease, `1/w + 2t` does not increase, so `1/w`
  would turn negative at `t = a + 1/z(a)²`). So every solution of `blowField` on `[0, ∞)` lies in
  the plane `z₂ = 0`.
* **Decay of the solutions on `[0, ∞)`** (`infDist_le_of_global`): there `|(z₀, z₁)|` is
  conserved, so `dist(x(t), γ(ℝ)) ≤ ||(x₀(t), x₁(t))| − 1| ≤ 2 ‖x(0) − γ(0)‖`: the hypothesis of
  the necessity at the rate `λ = 0` (orbital stability), `C = 2`, `δ = 1`.
* **No power bound** (`monodromy_blowField`, `not_norm_sectionMatrix_pow_le`): the monodromy is
  `diag(1, 1, e^{2π})`, the Poincaré Jacobian maps `e₂` to `e^{2π} e₂`, and `‖DΠ(p)ᵏ‖ ≥ e^{2πk}`
  is unbounded.
* **The theorem** `not_necessity_without_existence`: the statement of
  `AndronovWittBoundaryRateLocal.norm_sectionMatrix_pow_le_of_decay_local` without its existence
  hypothesis is false.

Scope.
* `ℝ³ = Fin 3 → ℝ` with the sup norm, solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`),
  orbital distance `Metric.infDist` to the range of `γ`. The counterexample is at `λ = 0`; the
  same field refutes every `λ ≥ 0` for which the solutions in the plane decay at the rate `λ`
  (none for the rotation), and a planar cycle with radial contraction (as in
  `theorem/Periodic/BoundaryRateCycles.lean`) in place of the rotation would give `λ > 0`; this
  is not formalized.
* The positive statement (decay on finite intervals gives existence and the power bound) is
  `AndronovWittBoundaryRateLocal.norm_sectionMatrix_pow_le_of_decay_Icc`.
* Generic mathematics; no model family.

Source: the open item of `theorem/Periodic/AndronovWittBoundaryRateLocal.lean` (Scope, before
`norm_sectionMatrix_pow_le_of_decay_Icc`: "the necessity assumes that the solutions from the ball
about `x_*(0)` exist"); the blow-up of
`ż = z + z³` (Hartman, *Ordinary Differential Equations*, Ch. II, maximal solutions);
Coddington and Levinson, *Theory of Ordinary Differential Equations*, Ch. 13 §2.

Results.
* `blowField`, `contDiff_blowField`, `hasDerivAt_c1Cycle_blowField`, `blowField_c1Cycle_zero_ne`
  — the field and the cycle.
* `eq_zero_of_cubic`, `third_eq_zero`, `normSq_eq_of_global`, `infDist_le_norm_sub_one`,
  `infDist_le_of_global` — the solutions on `[0, ∞)` and their decay.
* `blowJac`, `hasFDerivAt_blowField`, `blowFund`, `hasDerivAt_blowFund`, `monodromy_blowField`,
  `not_norm_sectionMatrix_pow_le` — the monodromy and the Poincaré Jacobian.
* **The theorem** `not_necessity_without_existence`.

Corrections.
The necessity of `theorem/Periodic/AndronovWittBoundaryRateLocal.lean` cannot be stated without
an existence hypothesis on the solutions that decay; with the decay asked on finite intervals the
existence is a conclusion.

Family and connection conclusions.
None: static evidence on an explicit autonomous ODE.
-/

noncomputable section
namespace powerlib.Periodic.BoundaryRateBlowUp

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open PoincareSection BoundaryRateC1

/-! ## The field and the cycle -/

/-- The field `ż = (−z₁, z₀, z₂ + z₂³)`: a rotation of the plane times `ż = z + z³`. -/
def blowField (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![-z 1, z 0, z 2 + z 2 ^ 3]

@[tmio T, powerlib_foundation] theorem contDiff_blowField : ContDiff ℝ 1 blowField := by
  have h0 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 0 := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 1 := contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 2 := contDiff_apply ℝ ℝ 2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact h1.neg
  · exact h0
  · exact h2.add (h2.pow 3)

/-- `γ(t) = (cos t, sin t, 0)` solves `ż = blowField z`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_c1Cycle_blowField (t : ℝ) :
    HasDerivAt c1Cycle (blowField (c1Cycle t)) t := by
  refine (hasDerivAt_c1Cycle 0 t).congr_deriv ?_
  funext i
  fin_cases i <;> simp [c1Field, blowField, c1Cycle, slowField]

@[tmio T, powerlib_foundation] theorem blowField_c1Cycle_zero_ne : blowField (c1Cycle 0) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [blowField, c1Cycle] at this

/-! ## The solutions on `[0, ∞)` -/

/-- **Blow-up of `ż = z + z³`.** A solution of `ż = z + z³` on `[a, ∞)` vanishes at `a`: for
`z(a) ≠ 0`, `w = z²` does not decrease (`ẇ = 2w + 2w²`) and `1/w + 2t` does not increase
(its derivative is `−2/w`), so `1/w` would be negative at `t = a + 1/z(a)²`. -/
@[tmio T, powerlib_foundation] theorem eq_zero_of_cubic {z : ℝ → ℝ} {a : ℝ}
    (hz : ∀ t, a ≤ t → HasDerivWithinAt z (z t + z t ^ 3) (Ici a) t) : z a = 0 := by
  by_contra h0
  have hw0 : 0 < z a ^ 2 := by positivity
  have hw : ∀ t, a ≤ t → HasDerivWithinAt (fun s => z s ^ 2)
      (2 * z t ^ 2 + 2 * (z t ^ 2) ^ 2) (Ici a) t :=
    fun t ht => ((hz t ht).pow 2).congr_deriv (by push_cast; ring)
  have hwc : ContinuousOn (fun s => z s ^ 2) (Ici a) := fun t ht => (hw t ht).continuousWithinAt
  have hmono : MonotoneOn (fun s => z s ^ 2) (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * z t ^ 2 + 2 * (z t ^ 2) ^ 2)
      (convex_Ici a) hwc (fun t ht => ?_) (fun t _ => by positivity)
    rw [interior_Ici] at ht ⊢
    exact (hw t (le_of_lt ht)).mono Ioi_subset_Ici_self
  have hge : ∀ t, a ≤ t → z a ^ 2 ≤ z t ^ 2 := fun t ht => hmono (mem_Ici.2 le_rfl) ht ht
  have hv : ∀ t, a ≤ t → HasDerivWithinAt (fun s => (z s ^ 2)⁻¹ + 2 * s)
      (-(2 * z t ^ 2 + 2 * (z t ^ 2) ^ 2) / (z t ^ 2) ^ 2 + 2) (Ici a) t := fun t ht => by
    have hne : z t ^ 2 ≠ 0 := (hw0.trans_le (hge t ht)).ne'
    exact ((hw t ht).inv hne).add (((hasDerivAt_id t).const_mul 2).hasDerivWithinAt.congr_deriv
      (by simp))
  have hanti : AntitoneOn (fun s => (z s ^ 2)⁻¹ + 2 * s) (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -(2 * z t ^ 2 + 2 * (z t ^ 2) ^ 2) / (z t ^ 2) ^ 2 + 2) (convex_Ici a)
      (fun t ht => (hv t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hv t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      have hpos : 0 < z t ^ 2 := hw0.trans_le (hge t (le_of_lt ht))
      generalize z t ^ 2 = w at hpos ⊢
      have e : -(2 * w + 2 * w ^ 2) / w ^ 2 + 2 = -(2 / w) := by
        field_simp; ring
      rw [e]
      exact neg_nonpos.2 (by positivity)
  set t₁ := a + (z a ^ 2)⁻¹ with ht₁
  have ht₁a : a ≤ t₁ := by rw [ht₁]; have := inv_pos.2 hw0; linarith
  have h := hanti (mem_Ici.2 le_rfl) ht₁a ht₁a
  simp only at h
  have hpos : 0 < (z t₁ ^ 2)⁻¹ := inv_pos.2 (hw0.trans_le (hge t₁ ht₁a))
  rw [ht₁] at h hpos
  linarith

/-- Every solution of `blowField` on `[0, ∞)` lies in the plane `z₂ = 0`. -/
@[tmio T, powerlib_foundation] theorem third_eq_zero {x : ℝ → Fin 3 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => blowField) (Ici 0)) : ∀ t, 0 ≤ t → x t 2 = 0 :=
  fun t₀ ht₀ => eq_zero_of_cubic (z := fun s => x s 2) (a := t₀) fun t ht => by
    have h : HasDerivWithinAt x (blowField (x t)) (Ici 0) t := hx t (ht₀.trans ht)
    exact (hasDerivWithinAt_pi.1 h 2).mono (Ici_subset_Ici.2 ht₀)

/-- Along a solution of `blowField` on `[0, ∞)` the planar radius is conserved:
`|x₀(t) + i x₁(t)|² = |x₀(0) + i x₁(0)|²`. -/
@[tmio T, powerlib_foundation] theorem normSq_eq_of_global {x : ℝ → Fin 3 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => blowField) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t 0 ^ 2 + x t 1 ^ 2 = x 0 0 ^ 2 + x 0 1 ^ 2 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s 0 ^ 2 + x s 1 ^ 2) 0 (Ici 0) s :=
    fun s hs => by
      have h : HasDerivWithinAt x (blowField (x s)) (Ici 0) s := hx s hs
      have h0 := (hasDerivWithinAt_pi.1 h 0).pow 2
      have h1 := (hasDerivWithinAt_pi.1 h 1).pow 2
      refine (h0.add h1).congr_deriv ?_
      simp [blowField]; ring
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩

/-- A point of the plane `z₂ = 0` lies within `| |z₀ + i z₁| − 1 |` of the cycle. -/
@[tmio T, powerlib_foundation] theorem infDist_le_norm_sub_one {y : Fin 3 → ℝ} (hy : y 2 = 0) :
    Metric.infDist y (range c1Cycle) ≤ |‖(⟨y 0, y 1⟩ : ℂ)‖ - 1| := by
  set w : ℂ := ⟨y 0, y 1⟩ with hw
  by_cases hw0 : w = 0
  · have h0 : y 0 = 0 := by simpa using congrArg Complex.re hw0
    have h1 : y 1 = 0 := by simpa using congrArg Complex.im hw0
    rw [hw0, norm_zero, zero_sub, abs_neg, abs_one]
    refine (Metric.infDist_le_dist_of_mem (mem_range_self 0)).trans ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp [c1Cycle, h0, h1, hy]
  · set r := ‖w‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hw0
    refine (Metric.infDist_le_dist_of_mem (mem_range_self (Complex.arg w))).trans ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    have hc : Real.cos (Complex.arg w) = y 0 / r := Complex.cos_arg hw0
    have hs : Real.sin (Complex.arg w) = y 1 / r := Complex.sin_arg w
    have key : ∀ u : ℝ, |u| ≤ r → |u - u / r| ≤ |r - 1| := fun u hu => by
      have e : u - u / r = u * (r - 1) / r := by field_simp
      rw [e, abs_div, abs_mul, abs_of_pos hr0, div_le_iff₀ hr0]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _) |>.trans_eq (mul_comm _ _)
    fin_cases i
    · simp only [Fin.zero_eta, Pi.sub_apply, c1Cycle, Matrix.cons_val_zero, Real.norm_eq_abs,
        hc]
      exact key _ (Complex.abs_re_le_norm w)
    · simp only [Fin.mk_one, Pi.sub_apply, c1Cycle, Matrix.cons_val_one, Real.norm_eq_abs, hs]
      exact key _ (Complex.abs_im_le_norm w)
    · simp [c1Cycle, hy]

/-- **Orbital stability of the solutions on `[0, ∞)`.** Every solution of `blowField` on
`[0, ∞)` satisfies `dist(x(t), γ(ℝ)) ≤ 2 ‖x(0) − γ(0)‖`. -/
@[tmio T, powerlib_foundation] theorem infDist_le_of_global {x : ℝ → Fin 3 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => blowField) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (x t) (range c1Cycle) ≤ 2 * ‖x 0 - c1Cycle 0‖ := by
  refine (infDist_le_norm_sub_one (third_eq_zero hx t ht)).trans ?_
  have hn : ‖(⟨x t 0, x t 1⟩ : ℂ)‖ = ‖(⟨x 0 0, x 0 1⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
    congr 1
    have := normSq_eq_of_global hx ht
    nlinarith
  rw [hn]
  have h1 : |‖(⟨x 0 0, x 0 1⟩ : ℂ)‖ - 1| ≤ ‖(⟨x 0 0, x 0 1⟩ : ℂ) - 1‖ := by
    simpa using abs_norm_sub_norm_le (⟨x 0 0, x 0 1⟩ : ℂ) 1
  refine h1.trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  have h0 := norm_le_pi_norm (x 0 - c1Cycle 0) 0
  have h1' := norm_le_pi_norm (x 0 - c1Cycle 0) 1
  simp only [Pi.sub_apply, c1Cycle, Real.cos_zero, Real.sin_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sub_zero] at h0 h1' ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  linarith

/-! ## The monodromy and the Poincaré Jacobian -/

/-- The Jacobian of the field along the cycle. -/
def blowJac : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

@[tmio T, powerlib_foundation] theorem hasFDerivAt_blowField (t : ℝ) :
    HasFDerivAt blowField (Matrix.toLin' blowJac).toContinuousLinearMap (c1Cycle t) := by
  have p0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (c1Cycle t)
  have p1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (c1Cycle t)
  have p2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (c1Cycle t)
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine p1.neg.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [blowJac, dotProduct, Fin.sum_univ_three]
  · refine p0.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [blowJac, dotProduct, Fin.sum_univ_three]
  · refine (p2.add (p2.pow 3)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [blowJac, c1Cycle, dotProduct, Fin.sum_univ_three]

/-- The fundamental matrix `Y(t) = R(t) ⊕ e^t` along the cycle. -/
def blowFund (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, Real.exp t]

@[tmio T, powerlib_foundation] theorem hasDerivAt_blowFund (t : ℝ) :
    HasDerivAt blowFund (blowJac * blowFund t) t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [blowFund, blowJac, Matrix.mul_apply, Fin.sum_univ_three]
  · exact Real.hasDerivAt_cos t
  · exact (Real.hasDerivAt_sin t).neg
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_sin t
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_exp t

/-- **The monodromy along the cycle.** `M = Y(2π) = diag(1, 1, e^{2π})`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blowField :
    monodromy (variationalMatrix blowField c1Cycle) (2 * Real.pi) 0 =
      diagonal ![1, 1, Real.exp (2 * Real.pi)] := by
  have hA : variationalMatrix blowField c1Cycle = fun _ => blowJac := funext fun t => by
    rw [variationalMatrix, jacobianAlong, (hasFDerivAt_blowField t).fderiv]
    exact LinearMap.toMatrix'_toLin' _
  have hAc : Continuous fun _ : ℝ => blowJac := continuous_const
  have hAp : Periodic (fun _ : ℝ => blowJac) (2 * Real.pi) := fun _ => rfl
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hAc hAp (by positivity)
  have hY : IsIntegralCurveOn blowFund (matField fun _ => blowJac) (Ici 0) :=
    fun t _ => (hasDerivAt_blowFund t).hasDerivWithinAt
  have h := transition_unique hAc hM hY (2 * Real.pi) (by positivity)
  have h0 : blowFund 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blowFund]
  rw [h0, mul_one] at h
  rw [hA, monodromy, zero_add, ← h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [blowFund]

/-- **The Poincaré Jacobian is not power bounded.** `DΠ(p) e₂ = e^{2π} e₂`, so
`‖DΠ(p)ᵏ‖ ≥ e^{2πk}` and no `M₀` bounds the powers (at the rate `λ = 0`). -/
@[tmio T, powerlib_foundation] theorem not_norm_sectionMatrix_pow_le (M₀ : ℝ) :
    ¬ ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix blowField c1Cycle) (2 * Real.pi) 0)
      (blowField (c1Cycle 0))) ^ k‖ ≤ M₀ * Real.exp (-(0 * (2 * Real.pi))) ^ k := by
  rw [monodromy_blowField]
  set S := sectionMatrix (diagonal ![1, 1, Real.exp (2 * Real.pi)]) (blowField (c1Cycle 0))
    with hS
  set e : Fin 3 → ℝ := ![0, 0, 1] with he
  set E := Real.exp (2 * Real.pi) with hE
  have hSe : S *ᵥ e = E • e := by
    have hv : blowField (c1Cycle 0) = ![0, 1, 0] := by
      funext i; fin_cases i <;> simp [blowField, c1Cycle]
    have hMe : Matrix.diagonal ![1, 1, E] *ᵥ e = E • e := by
      funext i; rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp [he]
    rw [hS, sectionMatrix_mulVec, hv, hMe]
    funext i
    fin_cases i <;> simp [he, dotProduct, Fin.sum_univ_three]
  have hSk : ∀ k : ℕ, S ^ k *ᵥ e = E ^ k • e := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hSe, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    fin_cases i <;> simp [he]
  intro h
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M₀ hE1
  have h1 : E ^ k ≤ ‖S ^ k‖ := by
    have h2 := Matrix.linfty_opNorm_mulVec (S ^ k) e
    have h3 := norm_le_pi_norm (S ^ k *ᵥ e) 2
    rw [hSk] at h2 h3
    simp only [Pi.smul_apply, he, smul_eq_mul, Real.norm_eq_abs] at h3
    have h4 : |E ^ k * ![(0 : ℝ), 0, 1] 2| = E ^ k := by
      simp [hE, abs_of_pos (Real.exp_pos _)]
    rw [h4] at h3
    calc E ^ k ≤ ‖E ^ k • e‖ := h3
      _ ≤ ‖S ^ k‖ * ‖e‖ := h2
      _ ≤ ‖S ^ k‖ * 1 := mul_le_mul_of_nonneg_left he1 (norm_nonneg _)
      _ = ‖S ^ k‖ := mul_one _
  have h5 := h k
  rw [zero_mul, neg_zero, Real.exp_zero, one_pow, mul_one] at h5
  linarith

/-! ## The theorem -/

/-- **Necessity needs the solutions to exist.** The statement of
`AndronovWittBoundaryRateLocal.norm_sectionMatrix_pow_le_of_decay_local` without its existence
hypothesis is false: for `blowField` and the cycle `γ`, `T = 2π`, `λ = 0`, `δ = 1`, `C = 2`, every
solution on `[0, ∞)` from the ball `‖x(0) − γ(0)‖ < 1` satisfies
`dist(x(t), γ(ℝ)) ≤ C e^{−λt} ‖x(0) − γ(0)‖` (all of them lie in the plane `z₂ = 0`; those off it
blow up in finite time), but `‖DΠ(p)ᵏ‖` is unbounded. -/
@[tmio T, powerlib_foundation] theorem not_necessity_without_existence :
    ¬ ∀ (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (xs : ℝ → Fin 3 → ℝ) (T lam δ C : ℝ), ContDiff ℝ 1 f →
      (∀ t, HasDerivAt xs (f (xs t)) t) → 0 < T → Periodic xs T → f (xs 0) ≠ 0 → 0 ≤ lam →
      0 < δ →
      (∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k := by
  intro h
  obtain ⟨M₀, hM₀⟩ := h blowField c1Cycle (2 * Real.pi) 0 1 2 contDiff_blowField
    hasDerivAt_c1Cycle_blowField (by positivity) c1Cycle_periodic blowField_c1Cycle_zero_ne le_rfl
    one_pos fun x hx _ t ht => by
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact infDist_le_of_global hx ht
  exact not_norm_sectionMatrix_pow_le M₀ hM₀

end powerlib.Periodic.BoundaryRateBlowUp
