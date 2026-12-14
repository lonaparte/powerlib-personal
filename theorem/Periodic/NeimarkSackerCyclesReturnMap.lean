import theorem.Periodic.NeimarkSackerCyclesReturn

/-! # The return map of the flows `nsField` as a function on the section

`theorem/Periodic/NeimarkSackerCyclesReturn.lean` (`NeimarkSackerCyclesReturn.nsField_return`)
computes the return of the fields `nsField ω c p` on `ℝ⁴ = ℂ²`,
`ż₁ = J z₁ + (1 − |z₁|²) z₁`, `ż₂ = ω J z₂ + c |z₂|^{2p} (1 − |z₂|²) z₂`, along every solution,
leaving open that every point of the section starts one. This module closes that gap.

* **Solutions** (`nsField_exists_unique`): every point `ξ` with `|z₂|² < 1` starts exactly one
  solution on `[0, ∞)`. The `z₁`-plane has the Lyapunov function `(|z₁|² − 1)²` (radial law
  `ṡ₁ = 2 s₁ (1 − s₁)`); the `z₂`-plane (`ṡ₂ = 2c s₂^{p+1} (1 − s₂)`) has `(|z₂|² − 1)²` for
  `c ≥ 0` and `|z₂|²` for `c < 0` (the disc `|z₂|² < 1` is forward invariant); the sublevel sets
  are bounded, so `CriticalCycles.exists_solution_of_lyapunov` applies, and uniqueness is
  `LocalField.eqOn_of_isIntegralCurveOn_Icc_of_fderiv` (`nsField` is `C¹`, `contDiff_nsField`).
* **The return map** (`nsField_returnMap`): the solution map `Φ(t, ξ)` on `|z₂|² < 1`; for
  `z₁(0) ≠ 0` the solution is not on the ray through `z₁(0)` for `0 < t < 2π`
  (`not_mem_ray_of_lt`: `Z₁(t) = e^{it} √(s₁(t)/s₁(0)) Z₁(0)`,
  `NeimarkSackerCyclesReturn.toComplex_planar_eq`) and is back on it at `t = 2π`: the first
  return time to the section `{arg z₁ = arg z₁(0)}` is exactly `2π` and the return map is
  `Π = Φ(2π, ·)`, with `Z₂(Π ξ) = μ (w + 2πc |w|^{2p} w) + O(|w|^{2p+3})`, `w = Z₂(ξ)`,
  `μ = e^{2πiω}`, one constant `C(c, p)` for all `ω` (`ℓ₁ = 2πc` for `p = 1`).

Scope.
* `ℝ⁴ = Fin 4 → ℝ` (sup norm), solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`); the
  section points with `|z₂|² < 1` (for `c < 0` and `|z₂|² > 1` the transverse radius blows up in
  finite time); `Φ(t, ξ)` is defined by choice from the unique solution.
* Not done here: the smoothness of `Π` near the cycle and the identification of `Π` with the
  Poincaré map of `PoincareSection` / the jet of `PoincareMapJet` (the field is not globally
  Lipschitz; it would be cut off outside a neighbourhood of the cycle,
  `LocalField.localField`).
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map of
a cycle), §4.7; Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems, and an
Introduction to Chaos*, Ch. 8; the open item of `theorem/Periodic/NeimarkSackerCyclesReturn.lean`
(Scope: "the existence of solutions for every initial point of the section is not shown here");
wave-14 brief H5b, item 1.

Results.
* `contDiff_nsField`; `exists_solution_pr1`, `exists_solution_pr2` (private).
* **`nsField_exists_unique`** — existence and uniqueness from `|z₂|² < 1`.
* `not_mem_ray_of_lt` — no return to the ray before `2π`.
* **`nsField_returnMap`** — the return map as the time-`2π` solution map, with its expansion.

Corrections.
None: closes the open item named above.

Family and connection conclusions.
None: static evidence on autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCyclesReturnMap

open Set Function Filter Topology CriticalCycles NeimarkSackerCycles NeimarkSackerCyclesReturn
  Transform

/-- `nsField` is smooth (a polynomial field). -/
@[tmio T, powerlib_foundation] theorem contDiff_nsField (ω c : ℝ) (p : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (nsField ω c p) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;>
    simp [nsField, NeimarkSackerCycles.join, planarField, sqr, Transform.J, dotProduct,
      Fin.sum_univ_two] <;> fun_prop

/-- Every point of the `z₁`-plane starts a solution (Lyapunov function `(|z|² − 1)²`). -/
@[tmio T, powerlib_foundation] private theorem exists_solution_pr1 (ξ : Fin 2 → ℝ) :
    ∃ y : ℝ → Fin 2 → ℝ, y 0 = ξ ∧
      IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) := by
  set c' := (sqr ξ - 1) ^ 2 + 1 with hc'
  have hc1 : 1 ≤ c' := by rw [hc']; nlinarith [sq_nonneg (sqr ξ - 1)]
  refine exists_solution_of_lyapunov (contDiff_planarField contDiff_const
    (contDiff_const.sub contDiff_id)) hasFDerivAt_sqr_sub_one_sq (c' := c') (R := 2 + c')
    (fun z hz => ?_) (fun z _ => ?_) (by linarith)
  · have h1 := sq_norm_le_sqr z
    have h2 : sqr z < 1 + c' := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith [norm_nonneg z]
  · rw [_root_.smul_apply, sqrD_planarField, smul_eq_mul]
    simp only [id]
    have h2 := sqr_nonneg z
    nlinarith [mul_nonneg h2 (sq_nonneg (sqr z - 1))]

/-- Every point of the `z₂`-plane with `|z|² < 1` starts a solution (Lyapunov function
`(|z|² − 1)²` for `c ≥ 0`, `|z|²` for `c < 0`). -/
@[tmio T, powerlib_foundation] private theorem exists_solution_pr2 (ω c : ℝ) (p : ℕ)
    {ξ : Fin 2 → ℝ} (hξ : sqr ξ < 1) :
    ∃ y : ℝ → Fin 2 → ℝ, y 0 = ξ ∧ IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0) := by
  have hG := contDiff_planarField (ω := fun _ => ω) (g := fun s => c * s ^ p * (1 - s))
    contDiff_const
    ((contDiff_const.mul (contDiff_id.pow p)).mul (contDiff_const.sub contDiff_id))
  have hξ0 := sqr_nonneg ξ
  rcases le_or_gt 0 c with hc | hc
  · refine exists_solution_of_lyapunov hG hasFDerivAt_sqr_sub_one_sq (c' := 2) (R := 3)
      (fun z hz => ?_) (fun z _ => ?_) (by nlinarith)
    · have h1 := sq_norm_le_sqr z
      have h2 : sqr z < 3 := by nlinarith
      nlinarith [norm_nonneg z]
    · rw [_root_.smul_apply, sqrD_planarField, smul_eq_mul]
      have h2 := sqr_nonneg z
      have h3 : 0 ≤ c * sqr z ^ p * sqr z * (sqr z - 1) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg h2 p)) h2) (sq_nonneg _)
      nlinarith
  · refine exists_solution_of_lyapunov hG hasFDerivAt_sqr (c' := 1) (R := 1)
      (fun z hz => ?_) (fun z hz => ?_) hξ
    · have h1 := sq_norm_le_sqr z
      nlinarith [norm_nonneg z]
    · rw [sqrD_planarField]
      have h2 := sqr_nonneg z
      have h3 : 0 ≤ sqr z ^ p * sqr z * (1 - sqr z) :=
        mul_nonneg (mul_nonneg (pow_nonneg h2 p) h2) (by linarith)
      nlinarith

/-- **Solutions of `nsField` from the section.** Every `ξ ∈ ℝ⁴` with `|z₂(ξ)|² < 1` starts a
solution of `nsField ω c p` on `[0, ∞)`, and every solution from `ξ` agrees with it there. -/
@[tmio T, powerlib_foundation] theorem nsField_exists_unique (ω c : ℝ) (p : ℕ) {ξ : Fin 4 → ℝ}
    (hξ : sqr (pr2 ξ) < 1) :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) ∧
      ∀ y : ℝ → Fin 4 → ℝ, y 0 = ξ → IsIntegralCurveOn y (fun _ => nsField ω c p) (Ici 0) →
        EqOn y x (Ici 0) := by
  obtain ⟨y₁, hy₁0, hy₁⟩ := exists_solution_pr1 (pr1 ξ)
  obtain ⟨y₂, hy₂0, hy₂⟩ := exists_solution_pr2 ω c p hξ
  have hF : ContDiff ℝ 1 (nsField ω c p) := contDiff_nsField ω c p
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => nsField ω c p) t) x :=
    fun _ x => (hF.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin 4 → ℝ) =>
      fderiv ℝ ((fun _ : ℝ => nsField ω c p) q.1) q.2 :=
    (hF.continuous_fderiv one_ne_zero).comp continuous_snd
  refine ⟨fun t => join (y₁ t) (y₂ t), by simp only [hy₁0, hy₂0, join_pr],
    isIntegralCurveOn_join hy₁ hy₂, fun y hy0 hy t ht => ?_⟩
  have hx := isIntegralCurveOn_join (c := c) (p := p) hy₁ hy₂
  have h := LocalField.eqOn_of_isIntegralCurveOn_Icc_of_fderiv hGd hD
    (hy.mono Icc_subset_Ici_self) (hx.mono Icc_subset_Ici_self) (a := 0) (b := t)
    (by rw [hy0]; simp only [hy₁0, hy₂0, join_pr])
  exact h ⟨ht, le_refl t⟩


/-- **No return before `2π`.** A solution of `ż = J z + (1 − |z|²) z` with `z(0) ≠ 0` is not on
the open ray through `z(0)` at any time `0 < t < 2π`. -/
@[tmio T, powerlib_foundation] theorem not_mem_ray_of_lt {y : ℝ → Fin 2 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0))
    (h0 : 0 < sqr (y 0)) {t : ℝ} (ht0 : 0 < t) (ht : t < 2 * Real.pi) :
    ¬ ∃ l : ℝ, 0 < l ∧ toComplex (y t) = l * toComplex (y 0) := by
  rintro ⟨l, hl, hyl⟩
  have hg : Continuous fun s : ℝ => 1 - s := by fun_prop
  have hZ := toComplex_planar_eq hg hy h0 ht0.le
  have hZ0 : toComplex (y 0) ≠ 0 := by
    intro h
    have := sq_norm_toComplex (y 0)
    rw [h, norm_zero] at this
    linarith
  set q := Real.sqrt (sqr (y t) / sqr (y 0)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos (sqr_pos hg hy h0 ht0.le) h0)
  have he : Complex.exp ((1 : ℝ) * (t : ℂ) * Complex.I) * (q : ℂ) = l := by
    have := hZ.symm.trans hyl
    exact mul_right_cancel₀ hZ0 this
  rw [Complex.ofReal_one, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at him hre
  have hs : Real.sin t = 0 := by
    have h : Real.sin t * q = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right hq0.ne'
  have hpi : t - Real.pi = 0 := by
    refine (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 ?_
    rw [Real.sin_sub_pi, hs, neg_zero]
  have htpi : t = Real.pi := by linarith
  rw [htpi, Real.cos_pi] at hre
  nlinarith [Real.sin_pi]

/-- **The return map of `nsField ω c p` as a function** (`p ≥ 1`). There is `C = C(c, p)` such
that for every `ω` the solution map `Φ(t, ξ)` (`Φ(0, ξ) = ξ`, `t ↦ Φ(t, ξ)` the solution, every
solution from `ξ` equal to it on `[0, ∞)`) exists on `|z₂|² < 1`, and for `z₁(ξ) ≠ 0`: the
solution is not on the ray through `z₁(ξ)` for `0 < t < 2π` and is back on it at `2π`
(`Z₁(Φ(2π, ξ)) = λ₁ Z₁(ξ)`, `λ₁ > 0`), so the return map is `Π = Φ(2π, ·)`; and
`|Z₂(Π ξ) − μ (w + 2πc |w|^{2p} w)| ≤ C |w|^{2p+3}`, `w = Z₂(ξ)`, `μ = e^{2πiω}`. -/
@[tmio T, powerlib_foundation] theorem nsField_returnMap (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, ∃ Φ : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ ξ, sqr (pr2 ξ) < 1 → Φ 0 ξ = ξ ∧
        IsIntegralCurveOn (fun t => Φ t ξ) (fun _ => nsField ω c p) (Ici 0) ∧
        ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          EqOn x (fun t => Φ t ξ) (Ici 0)) ∧
      ∀ ξ, 0 < sqr (pr1 ξ) → sqr (pr2 ξ) < 1 →
        (∀ t, 0 < t → t < 2 * Real.pi →
          ¬ ∃ l : ℝ, 0 < l ∧ toComplex (pr1 (Φ t ξ)) = l * toComplex (pr1 ξ)) ∧
        (∃ l₁ : ℝ, 0 < l₁ ∧ toComplex (pr1 (Φ (2 * Real.pi) ξ)) = l₁ * toComplex (pr1 ξ)) ∧
        ‖toComplex (pr2 (Φ (2 * Real.pi) ξ)) - Complex.exp (2 * Real.pi * ω * Complex.I) *
            (toComplex (pr2 ξ) + (2 * Real.pi * c * ‖toComplex (pr2 ξ)‖ ^ (2 * p) : ℝ) *
              toComplex (pr2 ξ))‖ ≤ C * ‖toComplex (pr2 ξ)‖ ^ (2 * p + 3) := by
  obtain ⟨C, hC, hret⟩ := nsField_return c hp
  refine ⟨C, hC, fun ω => ?_⟩
  classical
  set Φ : ℝ → (Fin 4 → ℝ) → Fin 4 → ℝ := fun t ξ =>
    if h : sqr (pr2 ξ) < 1 then (nsField_exists_unique ω c p h).choose t else ξ with hΦ
  have hsol : ∀ ξ, sqr (pr2 ξ) < 1 → Φ 0 ξ = ξ ∧
      IsIntegralCurveOn (fun t => Φ t ξ) (fun _ => nsField ω c p) (Ici 0) ∧
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        EqOn x (fun t => Φ t ξ) (Ici 0) := by
    intro ξ hξ
    have h := (nsField_exists_unique ω c p hξ).choose_spec
    simp only [hΦ, hξ, dite_true]
    exact h
  refine ⟨Φ, hsol, fun ξ h1 h2 => ?_⟩
  obtain ⟨h0, hI, -⟩ := hsol ξ h2
  have h1' : 0 < sqr (pr1 (Φ 0 ξ)) := by rw [h0]; exact h1
  have h2' : sqr (pr2 (Φ 0 ξ)) < 1 := by rw [h0]; exact h2
  obtain ⟨hA, -, hB⟩ := hret ω (fun t => Φ t ξ) hI h1' h2'
  simp only [h0] at hA hB
  refine ⟨fun t ht0 ht => ?_, hA, hB⟩
  have h := not_mem_ray_of_lt (isIntegralCurveOn_pr hI).1 h1' ht0 ht
  simp only [h0] at h
  exact h

end powerlib.Periodic.NeimarkSackerCyclesReturnMap
