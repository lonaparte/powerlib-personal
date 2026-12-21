import theorem.Periodic.NeimarkSackerCyclesReturn
import theorem.Periodic.AndronovWittDegenerateField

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
* **Smoothness** (`nsField_poincareMap`): the field cut off outside the ball of radius `6`
  (`LocalField.localField`; smooth and globally Lipschitz) has the Poincaré map `Π̃` of
  `AndronovWittDegenerateField.exists_jet_poincareMap` at the cycle (fixed point
  `p = (1, 0, 0, 0)`, strict derivative `sectionMatrix M f̃(p)`, jet expansion of every order `N`
  with the coefficients `PoincareMapJet.poincareJet`); its section is `{Im z₁ = 0}` near `p`,
  solutions from it stay in the ball of radius `6` (`norm_le_six_of_solution`), so they solve
  the cut-off field, and the return time of `Π̃` is `2π` there (`sin τ = 0`, `|τ − 2π| < π`):
  on the section `Π̃ = Π`, with the expansion of `nsField_return` (`ℓ₁ = 2πc`); off the section
  near `p`, `|τ − 2π| < π` and `Π̃` maps into the section, and the first return time is exactly
  `τ(ξ) = 2π − arg Z₁(ξ)` (`Z₁` turns with unit speed), so `|τ(ξ) − 2π| ≤ π ‖ξ − p‖`
  (`returnTime_eq_arg`, Jordan's inequality).
* **Cut-off solutions** (`isIntegralCurveOn_of_cutoff`): a solution on `ℝ` of the cut-off field
  with `|z₂(0)|² < 1` stays in the ball of radius `6` (sup norm) on `[0, ∞)` iff it starts in it,
  `‖z₁(0)‖ ≤ 6`, and then solves `nsField`: a square `‖z₁‖ ≤ a` is invariant for
  `ż₁ = J z₁ + (1 − |z₁|²) z₁` iff `4a²(a² − 1) ≥ 1` (`norm_le_of_planar_unit`; above the
  threshold the outward speed on a side is negative whatever the phase, below it a point of a
  side has a positive outward speed and its solution leaves at once). In polar form, with
  `ψ = arg Z₁(0)`, the condition is `|z₁(0)|² cos² ψ ≤ 36`, `|z₁(0)|² sin² ψ ≤ 36`: every phase
  if `|z₁(0)|² ≤ 36`, none if `|z₁(0)|² > 72`, and for `|z₁(0)|² > 36` exactly the phases within
  `π/4 − arccos (6/|z₁(0)|)` of a diagonal `π/4 + kπ/2` (`norm_le_iff_window`).

Scope.
* `ℝ⁴ = Fin 4 → ℝ` (sup norm), solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`); the
  section points with `|z₂|² < 1` (for `c < 0` and `|z₂|² > 1` the transverse radius blows up in
  finite time); `Φ(t, ξ)` is defined by choice from the unique solution.
* The smooth Poincaré map is that of the cut-off field (`nsField` is not globally Lipschitz);
  it agrees with the return map on the section near `p`. Its jet coefficients are those of
  `PoincareMapJet` (not computed in closed form here); the rate theorem
  (`NeimarkSackerRateReduction.ns_rate_of_jet`) is instantiated for it, for every `p ≥ 1`, in
  `NeimarkSackerCyclesRate.nsField_rate`, which also gives the escape time (`c > 0`) on the
  invariant plane, an admissible surface (`Map.NeimarkSackerEscape.escape_bounds` for the planar
  return map; `ns_escape_of_jet` is not needed there, and is instantiated for it in
  `NeimarkSackerCyclesRate.nsField_escape_surface`).
* Generic mathematics; no model family.

Source: `LocalField.localField`, `AndronovWittDegenerateField.exists_jet_poincareMap`;
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map of
a cycle), §4.7; Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems, and an
Introduction to Chaos*, Ch. 8; the open item of `theorem/Periodic/NeimarkSackerCyclesReturn.lean`
(Scope: "the existence of solutions for every initial point of the section is not shown here");
wave-14 briefs H5b, item 1, and H5f, item 3 (the first return time off the section), and H5i,
item 3 (cut-off solutions from `|z₁|² ≤ 36` instead of `≤ 5`), and H5j, item 1 (the
phase-dependent characterisation: every start in the ball, `‖z₁(0)‖ ≤ 6`), and H5k, item 2 (the
diagonal window stated in the theorem) and 3 (the exact threshold `4a²(a² − 1) ≥ 1` of the
invariant squares).

Results.
* `contDiff_nsField`; `exists_solution_pr1`, `exists_solution_pr2` (private).
* **`nsField_exists_unique`** — existence and uniqueness from `|z₂|² < 1`.
* `not_mem_ray_of_lt` — no return to the ray before `2π`.
* **`nsField_returnMap`** — the return map as the time-`2π` solution map, with its expansion.
* `norm_le_of_planar_unit` — the invariant squares of the `z₁`-plane, with the exact threshold
  `4a²(a² − 1) ≥ 1`.
* `norm_le_six_of_solution`, `norm_le_iff_window`, `returnTime_eq_arg` (private);
  `isIntegralCurveOn_of_cutoff` (iff, with the diagonal window);
  **`nsField_poincareMap`** — the smooth Poincaré map of the cut-off field is the return map on
  the section, with the first return time `2π − arg Z₁` off it.

Corrections.
None: closes the open item named above.

Family and connection conclusions.
None: static evidence on autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCyclesReturnMap

open Set Function Filter Topology CriticalCycles NeimarkSackerCycles NeimarkSackerCyclesReturn
  Transform FlowDerivative FlipOrbit PoincareSection PoincareMapJet
open scoped Matrix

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

/-! ## The Poincaré map of the cut-off field -/

/-- **Invariant squares of the `z₁`-plane, with the exact threshold.** For
`ż = J z + (1 − |z|²) z` and `a > 0`, the square `‖z‖ ≤ a` of the sup norm is forward invariant
**iff** `4a²(a² − 1) ≥ 1`, i.e. `a² ≥ (1 + √2)/2` (for instance `a = 6`):
* if `4a²(a² − 1) > 1`, on the side `σ z_i = a` (`σ = ±1`) the outward speed is
  `−σ z_j' + a(1 − a² − z_j²) < 0` (`z_j' = ±z_j` the other coordinate), whatever the phase, since
  `4a(a w² ± w + a(a² − 1)) = (2aw ± 1)² − 1 + 4a²(a² − 1)`; at `4a²(a² − 1) = 1` the square is
  the intersection of the invariant squares of side `b > a`;
* if `4a²(a² − 1) < 1`, the point `q = (a, w)` on the side `q_0 = a` (`w = −a` for `a < 1`,
  `w = −1/(2a)` for `a ≥ 1`, `‖q‖ = a`) has the outward speed `2a(1 − a²)`, resp.
  `(1 − 4a²(a² − 1))/(4a)`, which is positive, so every solution from `q` leaves the square at
  once: `‖y(t)‖ > a` for all small `t > 0`; and `q` starts a solution
  (`exists_solution_pr1`). -/
@[tmio T, powerlib_foundation] theorem norm_le_of_planar_unit {a : ℝ} (ha : 0 < a) :
    ((∀ y : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) →
      ‖y 0‖ ≤ a → ∀ t, 0 ≤ t → ‖y t‖ ≤ a) ↔ 1 ≤ 4 * a ^ 2 * (a ^ 2 - 1)) ∧
    (4 * a ^ 2 * (a ^ 2 - 1) < 1 → ∃ z₀ : Fin 2 → ℝ, ‖z₀‖ = a ∧ ∀ y : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) →
      y 0 = z₀ → ∀ᶠ t in 𝓝[>] 0, a < ‖y t‖) := by
  -- above the threshold: the outward speed is negative on every side
  have strict : ∀ a : ℝ, 0 < a → 1 < 4 * a ^ 2 * (a ^ 2 - 1) → ∀ y : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) →
      ‖y 0‖ ≤ a → ∀ t, 0 ≤ t → ‖y t‖ ≤ a := by
    intro a ha ha' y hy h0
    have key : ∀ (i : Fin 2) (σ : ℝ), σ ^ 2 = 1 → ∀ t, 0 ≤ t → σ * y t i ≤ a := by
      intro i σ hσ t ht
      have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => σ * y s i)
          (σ * planarField (fun _ => 1) (fun s => 1 - s) (y s) i) (Ici s) s := fun s hs =>
        ((hasDerivWithinAt_pi.1 ((hy s hs.1).mono (Ici_subset_Ici.2 hs.1))) i).const_mul σ
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => σ * y s i)
        (B := fun _ => a) (B' := fun _ => 0) (fun s hs => ?_) hd ?_ continuousOn_const
        (fun _ _ => hasDerivWithinAt_const _ _ _) (fun s _ hs => ?_) ⟨ht, le_rfl⟩
      · exact (((continuous_apply i).continuousWithinAt.comp
          ((hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self) (mapsTo_univ _ _)).const_mul σ)
      · have h1 : |y 0 i| ≤ a := (norm_le_pi_norm (y 0) i).trans h0
        have h2 : σ * y 0 i ≤ |σ * y 0 i| := le_abs_self _
        rw [abs_mul, show |σ| = 1 by nlinarith [abs_nonneg σ, sq_abs σ]] at h2
        linarith
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hs ⊢
          rw [planarField_apply_zero]
          simp only [sqr]
          have hz : y s 0 ^ 2 = a ^ 2 := by nlinarith
          have hw : (σ * y s 1) ^ 2 = y s 1 ^ 2 := by rw [mul_pow, hσ, one_mul]
          rw [hz]
          have e : σ * (1 * -y s 1 + (1 - (a ^ 2 + y s 1 ^ 2)) * y s 0) =
              -(σ * y s 1) + (1 - a ^ 2 - (σ * y s 1) ^ 2) * a := by
            linear_combination (1 - a ^ 2 - y s 1 ^ 2) * hs + a * hw
          rw [e]
          have h4 : 0 < 4 * a * (a * (σ * y s 1) ^ 2 + σ * y s 1 + a * (a ^ 2 - 1)) := by
            nlinarith [sq_nonneg (2 * a * (σ * y s 1) + 1)]
          have h5 : 0 < a * (σ * y s 1) ^ 2 + σ * y s 1 + a * (a ^ 2 - 1) := by
            by_contra h; push Not at h; nlinarith
          nlinarith
        · simp only [Fin.mk_one, Fin.isValue] at hs ⊢
          rw [planarField_apply_one]
          simp only [sqr]
          have hz : y s 1 ^ 2 = a ^ 2 := by nlinarith
          have hw : (σ * y s 0) ^ 2 = y s 0 ^ 2 := by rw [mul_pow, hσ, one_mul]
          rw [hz]
          have e : σ * (1 * y s 0 + (1 - (y s 0 ^ 2 + a ^ 2)) * y s 1) =
              σ * y s 0 + (1 - a ^ 2 - (σ * y s 0) ^ 2) * a := by
            linear_combination (1 - a ^ 2 - y s 0 ^ 2) * hs + a * hw
          rw [e]
          have h4 : 0 < 4 * a * (a * (σ * y s 0) ^ 2 - σ * y s 0 + a * (a ^ 2 - 1)) := by
            nlinarith [sq_nonneg (2 * a * (σ * y s 0) - 1)]
          have h5 : 0 < a * (σ * y s 0) ^ 2 - σ * y s 0 + a * (a ^ 2 - 1) := by
            by_contra h; push Not at h; nlinarith
          nlinarith
    intro t ht
    refine (pi_norm_le_iff_of_nonneg ha.le).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := key i 1 (by norm_num) t ht
    have h2 := key i (-1) (by norm_num) t ht
    constructor <;> linarith

  -- below the threshold: a point of the side `z₀ = a` with positive outward speed
  have leave : 4 * a ^ 2 * (a ^ 2 - 1) < 1 → ∃ z₀ : Fin 2 → ℝ, ‖z₀‖ = a ∧
      ∀ y : ℝ → Fin 2 → ℝ,
      IsIntegralCurveOn y (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) →
      y 0 = z₀ → ∀ᶠ t in 𝓝[>] 0, a < ‖y t‖ := by
    intro hlt
    obtain ⟨w, hw, hv⟩ : ∃ w : ℝ, |w| ≤ a ∧ 0 < 1 * -w + (1 - (a ^ 2 + w ^ 2)) * a := by
      by_cases h1 : a < 1
      · refine ⟨-a, by rw [abs_neg, abs_of_pos ha], ?_⟩
        nlinarith [mul_pos ha ha]
      · push Not at h1
        refine ⟨-(1 / (2 * a)), ?_, ?_⟩
        · rw [abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
        · have e : 1 * -(-(1 / (2 * a))) + (1 - (a ^ 2 + (-(1 / (2 * a))) ^ 2)) * a =
              (1 - 4 * a ^ 2 * (a ^ 2 - 1)) / (4 * a) := by field_simp; ring
          rw [e]; exact div_pos (by linarith) (by positivity)
    refine ⟨![a, w], le_antisymm ?_ ?_, fun y hy hy0 => ?_⟩
    · refine (pi_norm_le_iff_of_nonneg ha.le).2 fun i => ?_
      fin_cases i
      · simp [abs_of_pos ha]
      · simpa using hw
    · have := norm_le_pi_norm (![a, w] : Fin 2 → ℝ) 0
      simpa [abs_of_pos ha] using this
    have hd := (hasDerivWithinAt_pi.1 (hy 0 (Set.mem_Ici.2 le_rfl))) 0
    rw [hy0] at hd
    simp only [planarField_apply_zero, sqr, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have hs := hasDerivWithinAt_iff_tendsto_slope.1 hd
    have e : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext t
      simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
    rw [e] at hs
    filter_upwards [hs.eventually (lt_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hy0, sub_zero] at ht
    have hpos : 0 < y t 0 - a := by
      have := mul_pos ht (show (0 : ℝ) < t from ht0)
      rwa [div_mul_cancel₀ _ (ne_of_gt ht0)] at this
    have h3 : y t 0 ≤ ‖y t‖ := (le_abs_self _).trans (norm_le_pi_norm (y t) 0)
    linarith
  refine ⟨⟨fun hinv => ?_, fun h1 => ?_⟩, leave⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨z₀, hz₀, hleave⟩ := leave hlt
    obtain ⟨y, hy0, hy⟩ := exists_solution_pr1 z₀
    obtain ⟨t, hta, ht⟩ := ((hleave y hy hy0).and self_mem_nhdsWithin).exists
    have := hinv y hy (by rw [hy0, hz₀]) t (le_of_lt ht)
    linarith
  · intro y hy h0 t ht
    have ha1 : 1 < a ^ 2 := by
      by_contra h; push Not at h; nlinarith [sq_nonneg a]
    refine le_of_forall_gt_imp_ge_of_dense fun b hb =>
      strict b (ha.trans hb) ?_ y hy (h0.trans hb.le) t ht
    have hab : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hb ha.le two_ne_zero
    nlinarith [mul_pos (sub_pos.2 hab) (show 0 < b ^ 2 + a ^ 2 - 1 by linarith)]

/-- Solutions from `‖z₁‖ ≤ 6` (sup norm), `|z₂|² < 1` stay in the ball `‖x‖ ≤ 6` (sup norm):
the square `‖z₁‖ ≤ 6` is invariant (`norm_le_of_planar_unit`), and `|z₂(t)|² ≤ 5`. -/
@[tmio T, powerlib_foundation] private theorem norm_le_six_of_solution {ω c : ℝ} {p : ℕ}
    {x : ℝ → Fin 4 → ℝ} (hx : IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0))
    (h1 : ‖pr1 (x 0)‖ ≤ 6) (h2 : sqr (pr2 (x 0)) < 1) : ∀ t, 0 ≤ t → ‖x t‖ ≤ 6 := by
  obtain ⟨hx1, hx2⟩ := isIntegralCurveOn_pr hx
  have hb : ∀ z : Fin 2 → ℝ, sqr z ≤ 36 → ‖z‖ ≤ 6 := fun z hz => by
    have := sq_norm_le_sqr z
    nlinarith [norm_nonneg z]
  intro t ht
  have hs2 : sqr (pr2 (x t)) ≤ 5 := by
    have h0 := sqr_nonneg (pr2 (x 0))
    rcases le_or_gt 0 c with hc | hc
    · have h := lyapunov_le hx2 hasFDerivAt_sqr_sub_one_sq (c' := 2) (fun z _ => by
        rw [_root_.smul_apply, sqrD_planarField, smul_eq_mul]
        have h2 := sqr_nonneg z
        have h3 : 0 ≤ c * sqr z ^ p * sqr z * (sqr z - 1) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg h2 p)) h2) (sq_nonneg _)
        nlinarith) (by nlinarith) t ht
      nlinarith
    · have h := lyapunov_le hx2 hasFDerivAt_sqr (c' := 1) (fun z hz => by
        rw [sqrD_planarField]
        have h2 := sqr_nonneg z
        have h3 : 0 ≤ sqr z ^ p * sqr z * (1 - sqr z) :=
          mul_nonneg (mul_nonneg (pow_nonneg h2 p) h2) (by linarith)
        nlinarith) h2 t ht
      linarith
  have ha := (norm_le_of_planar_unit (a := 6) (by norm_num)).1.2 (by norm_num) _ hx1 h1 t ht
  have hb2 := hb _ (by linarith)
  rw [← join_pr (x t)]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  fin_cases i
  · exact (norm_le_pi_norm (pr1 (x t)) 0).trans ha
  · exact (norm_le_pi_norm (pr1 (x t)) 1).trans ha
  · exact (norm_le_pi_norm (pr2 (x t)) 0).trans hb2
  · exact (norm_le_pi_norm (pr2 (x t)) 1).trans hb2

/-- **The sup-norm ball in polar form.** For `z ∈ ℝ²` with `|z| > a > 0` and `ψ = arg Z`:
`‖z‖ ≤ a` (sup norm) iff `ψ` is within `π/4 − arccos (a/|z|)` of a diagonal `π/4 + kπ/2`
(`‖z‖ ≤ a` iff `|cos 2ψ| ≤ 2a²/|z|² − 1 = cos 2θ`, `θ = arccos (a/|z|)`, and `|cos x| ≤ cos β`,
`0 ≤ β ≤ π`, iff `x` is within `π/2 − β` of a zero `π/2 + kπ` of `cos`). -/
@[tmio T, powerlib_foundation] private theorem norm_le_iff_window (z : Fin 2 → ℝ) {a : ℝ}
    (ha : 0 < a) (hz : a ^ 2 < sqr z) :
    ‖z‖ ≤ a ↔ ∃ k : ℤ, |Complex.arg (toComplex z) - (Real.pi / 4 + k * (Real.pi / 2))| ≤
      Real.pi / 4 - Real.arccos (a / Real.sqrt (sqr z)) := by
  -- `|cos x| ≤ cos β` iff `x` is within `π/2 − β` of a zero `π/2 + kπ` of `cos` (`0 ≤ β ≤ π`)
  have key : ∀ x β : ℝ, 0 ≤ β → β ≤ Real.pi → (|Real.cos x| ≤ Real.cos β ↔
      ∃ k : ℤ, |x - (Real.pi / 2 + k * Real.pi)| ≤ Real.pi / 2 - β) := by
    intro x β hβ0 hβπ
    have hpi := Real.pi_pos
    have hcs : ∀ k : ℤ, |Real.cos x| = |Real.sin (x - (Real.pi / 2 + k * Real.pi))| := fun k => by
      have e : x = (x - (Real.pi / 2 + k * Real.pi) + Real.pi / 2) + k * Real.pi := by ring
      conv_lhs => rw [e]
      rw [Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg,
        abs_neg_one_zpow, one_mul]
    have hcb : Real.cos β = Real.sin (Real.pi / 2 - β) := (Real.sin_pi_div_two_sub β).symm
    constructor
    · intro h
      refine ⟨⌊x / Real.pi⌋, ?_⟩
      set φ := x - (Real.pi / 2 + ⌊x / Real.pi⌋ * Real.pi) with hφ
      have hf1 : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le _
      have hf2 : x / Real.pi < ⌊x / Real.pi⌋ + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hpi] at hf1
      rw [div_lt_iff₀ hpi] at hf2
      have hφ1 : -(Real.pi / 2) ≤ φ := by rw [hφ]; linarith
      have hφ2 : φ < Real.pi / 2 := by rw [hφ]; linarith
      rw [hcs ⌊x / Real.pi⌋, hcb] at h
      rw [abs_le]
      constructor
      · by_contra hlt
        push Not at hlt
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two hφ1 (by linarith) hlt
        rw [Real.sin_neg] at this
        have := neg_abs_le (Real.sin φ)
        linarith
      · by_contra hlt
        push Not at hlt
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hφ2.le hlt
        have := le_abs_self (Real.sin φ)
        linarith
    · rintro ⟨k, hk⟩
      rw [hcs k, hcb, abs_le]
      obtain ⟨h1, h2⟩ := abs_le.1 hk
      constructor
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
        rw [Real.sin_neg] at this; linarith
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
  set ψ := Complex.arg (toComplex z) with hψ
  set R := Real.sqrt (sqr z) with hR
  have hsq0 := sqr_nonneg z
  have hR2 : R ^ 2 = sqr z := Real.sq_sqrt hsq0
  have hRn : ‖toComplex z‖ = R := by
    rw [hR, ← sq_norm_toComplex, Real.sqrt_sq (norm_nonneg _)]
  have ha2 : a < R := by
    rw [hR]; exact Real.lt_sqrt_of_sq_lt hz
  have hR0 : 0 < R := ha.trans ha2
  have hc : R * Real.cos ψ = z 0 := by rw [← hRn, Complex.norm_mul_cos_arg, toComplex_re]
  have hs : R * Real.sin ψ = z 1 := by rw [← hRn, Complex.norm_mul_sin_arg, toComplex_im]
  set θ := Real.arccos (a / R) with hθ
  have haR : 0 < a / R := div_pos ha hR0
  have haR1 : a / R < 1 := (div_lt_one hR0).2 ha2
  have hcθ : Real.cos θ = a / R := Real.cos_arccos (by linarith) haR1.le
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 haR.le
  have hc2 : Real.cos (2 * θ) = 2 * (a / R) ^ 2 - 1 := by rw [Real.cos_two_mul, hcθ]
  have e : ∀ u : ℝ, ‖u‖ ≤ a ↔ u ^ 2 ≤ a ^ 2 := fun u => by
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg u) ha.le, sq_abs]
  -- `‖z‖ ≤ a` iff `|cos 2ψ| ≤ 2 a²/R² − 1 = cos 2θ`
  have hiff : ‖z‖ ≤ a ↔ |Real.cos (2 * ψ)| ≤ Real.cos (2 * θ) := by
    rw [pi_norm_le_iff_of_nonneg ha.le, Fin.forall_fin_two, e, e, ← hc, ← hs, hc2, abs_le,
      Real.cos_two_mul]
    have hsin : Real.sin ψ ^ 2 = 1 - Real.cos ψ ^ 2 := by rw [← Real.sin_sq_add_cos_sq ψ]; ring
    rw [mul_pow, mul_pow, hsin, div_pow]
    have hR2' : 0 < R ^ 2 := by positivity
    set C := Real.cos ψ ^ 2
    have h1 : R ^ 2 * C ≤ a ^ 2 ↔ 2 * C - 1 ≤ 2 * (a ^ 2 / R ^ 2) - 1 := by
      rw [show (2 * C - 1 ≤ 2 * (a ^ 2 / R ^ 2) - 1) ↔ C ≤ a ^ 2 / R ^ 2 from
        ⟨fun h => by linarith, fun h => by linarith⟩, le_div_iff₀ hR2', mul_comm]
    have h2 : R ^ 2 * (1 - C) ≤ a ^ 2 ↔ -(2 * (a ^ 2 / R ^ 2) - 1) ≤ 2 * C - 1 := by
      rw [show (-(2 * (a ^ 2 / R ^ 2) - 1) ≤ 2 * C - 1) ↔ 1 - C ≤ a ^ 2 / R ^ 2 from
        ⟨fun h => by linarith, fun h => by linarith⟩, le_div_iff₀ hR2', mul_comm]
    rw [h1, h2]
    exact and_comm
  rw [hiff, key _ _ (by linarith) (by linarith)]
  refine exists_congr fun k => ?_
  have e2 : 2 * ψ - (Real.pi / 2 + k * Real.pi) = 2 * (ψ - (Real.pi / 4 + k * (Real.pi / 2))) := by
    ring
  rw [e2, abs_mul, abs_two]
  constructor <;> intro h <;> linarith

/-- **Which cut-off solutions solve `nsField`.** Let `X` be a solution on `ℝ` of the field cut
off outside the ball of radius `6` (sup norm) with `|z₂(0)|² < 1`, and `ψ = arg Z₁(0)`. Then
* `X` stays in that ball on `[0, ∞)` **iff** it starts there, i.e. iff `‖z₁(0)‖ ≤ 6` (sup norm):
  the square `‖z₁‖ ≤ 6` is invariant (`norm_le_of_planar_unit`) and `|z₂(t)|² ≤ 5`;
* in polar form this is the **phase-dependent** condition `|z₁(0)|² cos² ψ ≤ 36` and
  `|z₁(0)|² sin² ψ ≤ 36`: it holds for every phase if `|z₁(0)|² ≤ 36`, for no phase if
  `|z₁(0)|² > 72`, and for `36 < |z₁(0)|² ≤ 72` exactly when `|cos ψ|, |sin ψ| ≤ 6/|z₁(0)|`;
* for `|z₁(0)|² > 36` it is the **diagonal window** `|ψ − (π/4 + kπ/2)| ≤ π/4 − arccos (6/|z₁(0)|)`
  for some `k ∈ ℤ` (`norm_le_iff_window`; the window is empty for `|z₁(0)|² > 72`);
* if it holds, `X` solves `nsField ω c p` on `[0, ∞)` (uniqueness for the smooth cut-off field
  and `norm_le_six_of_solution`). Outside the ball the cut-off field depends on the bump, and
  a start outside the ball is not in it at `t = 0`. -/
@[tmio T, powerlib_foundation] theorem isIntegralCurveOn_of_cutoff (ω c : ℝ) (p : ℕ)
    {X : ℝ → Fin 4 → ℝ}
    (hX : ∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t)
    (h2 : sqr (pr2 (X 0)) < 1) :
    ((∀ t, 0 ≤ t → ‖X t‖ ≤ 6) ↔ ‖pr1 (X 0)‖ ≤ 6) ∧
    (‖pr1 (X 0)‖ ≤ 6 ↔
      sqr (pr1 (X 0)) * Real.cos (Complex.arg (toComplex (pr1 (X 0)))) ^ 2 ≤ 36 ∧
      sqr (pr1 (X 0)) * Real.sin (Complex.arg (toComplex (pr1 (X 0)))) ^ 2 ≤ 36) ∧
    (36 < sqr (pr1 (X 0)) → (‖pr1 (X 0)‖ ≤ 6 ↔ ∃ k : ℤ,
      |Complex.arg (toComplex (pr1 (X 0))) - (Real.pi / 4 + k * (Real.pi / 2))| ≤
        Real.pi / 4 - Real.arccos (6 / Real.sqrt (sqr (pr1 (X 0)))))) ∧
    (sqr (pr1 (X 0)) ≤ 36 → ‖pr1 (X 0)‖ ≤ 6) ∧ (‖pr1 (X 0)‖ ≤ 6 → sqr (pr1 (X 0)) ≤ 72) ∧
    (‖pr1 (X 0)‖ ≤ 6 → IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0)) := by
  set f := LocalField.localField (fun _ : ℝ => nsField ω c p) 6 0 with hfdef
  have hmain : ‖pr1 (X 0)‖ ≤ 6 →
      (∀ t, 0 ≤ t → ‖X t‖ ≤ 6) ∧ IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0) := by
    intro h1
    obtain ⟨x, hx0, hx, -⟩ := nsField_exists_unique ω c p h2
    have hbd := norm_le_six_of_solution hx (by rw [hx0]; exact h1) (by rw [hx0]; exact h2)
    have hf1 : ContDiff ℝ 1 f := LocalField.contDiff_localField (contDiff_nsField ω c p)
    have hGd : ∀ (t : ℝ) (z : Fin 4 → ℝ), DifferentiableAt ℝ ((fun _ : ℝ => f) t) z :=
      fun _ z => (hf1.differentiable one_ne_zero) z
    have hD : Continuous fun q : ℝ × (Fin 4 → ℝ) => fderiv ℝ ((fun _ : ℝ => f) q.1) q.2 :=
      (hf1.continuous_fderiv one_ne_zero).comp continuous_snd
    have hxf : ∀ b, IsIntegralCurveOn x (fun _ => f) (Icc 0 b) := fun b t ht => by
      show HasDerivWithinAt x (f (x t)) (Icc 0 b) t
      rw [hfdef, LocalField.localField_eq (hbd t ht.1)]
      exact (hx t ht.1).mono Icc_subset_Ici_self
    have hXf : ∀ b, IsIntegralCurveOn X (fun _ => f) (Icc 0 b) := fun b t _ =>
      (hX t).hasDerivWithinAt
    have heq : ∀ t, 0 ≤ t → X t = x t := fun t ht =>
      LocalField.eqOn_of_isIntegralCurveOn_Icc_of_fderiv hGd hD (hXf t) (hxf t) hx0.symm
        ⟨ht, le_rfl⟩
    have hb : ∀ t, 0 ≤ t → ‖X t‖ ≤ 6 := fun t ht => by rw [heq t ht]; exact hbd t ht
    exact ⟨hb, LocalField.isIntegralCurveOn_of_localField (fun t _ => (hX t).hasDerivWithinAt)
      fun t ht => hb t ht⟩
  -- the phase form: `|z|² cos² (arg Z) = z₀²`, `|z|² sin² (arg Z) = z₁²`
  have hph : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 6 ↔
      sqr z * Real.cos (Complex.arg (toComplex z)) ^ 2 ≤ 36 ∧
      sqr z * Real.sin (Complex.arg (toComplex z)) ^ 2 ≤ 36 := fun z => by
    have hc : sqr z * Real.cos (Complex.arg (toComplex z)) ^ 2 = z 0 ^ 2 := by
      rw [← sq_norm_toComplex, ← mul_pow, Complex.norm_mul_cos_arg, toComplex_re]
    have hs : sqr z * Real.sin (Complex.arg (toComplex z)) ^ 2 = z 1 ^ 2 := by
      rw [← sq_norm_toComplex, ← mul_pow, Complex.norm_mul_sin_arg, toComplex_im]
    have e : ∀ u : ℝ, ‖u‖ ≤ 6 ↔ u ^ 2 ≤ 36 := fun u => by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg u) (by norm_num), sq_abs]; norm_num
    rw [hc, hs, pi_norm_le_iff_of_nonneg (by norm_num), Fin.forall_fin_two, e, e]
  have hsq : sqr (pr1 (X 0)) = X 0 0 ^ 2 + X 0 1 ^ 2 := by simp [sqr]
  have hco : ‖pr1 (X 0)‖ ≤ 6 ↔ X 0 0 ^ 2 ≤ 36 ∧ X 0 1 ^ 2 ≤ 36 := by
    have e : ∀ u : ℝ, ‖u‖ ≤ 6 ↔ u ^ 2 ≤ 36 := fun u => by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg u) (by norm_num), sq_abs]; norm_num
    rw [pi_norm_le_iff_of_nonneg (by norm_num), Fin.forall_fin_two, e, e]
    simp
  refine ⟨⟨fun h => ?_, fun h => (hmain h).1⟩, hph _,
    fun h => norm_le_iff_window _ (by norm_num) (by norm_num [h]), fun h => ?_, fun h => ?_,
    fun h => (hmain h).2⟩
  rotate_left
  · rw [hsq] at h
    exact hco.2 ⟨by nlinarith [sq_nonneg (X 0 1)], by nlinarith [sq_nonneg (X 0 0)]⟩
  · rw [hsq]; have := hco.1 h; linarith
  have h0 := h 0 le_rfl
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [pr1_apply]
  exact (norm_le_pi_norm (X 0) _).trans h0

/-- **The first return time off the section.** For the Poincaré map `Π` of the cut-off field
(return time `τ`), a point `ξ` within `1/2` of `p₀ = (1, 0, 0, 0)` with `|τ ξ − 2π| < π`,
`(Π ξ)₁ = 0` and `Π ξ` within `1/2` of `p₀` returns at `τ ξ = 2π − arg Z₁(ξ)` (`Z₁` turns with
unit speed, `NeimarkSackerCyclesReturn.toComplex_planar_eq`), so `|τ ξ − 2π| ≤ π ‖ξ − p₀‖`
(Jordan's inequality). -/
@[tmio T, powerlib_foundation] private theorem returnTime_eq_arg {ω c : ℝ} {p : ℕ} {K : NNReal}
    (hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0))
    {τ : (Fin 4 → ℝ) → ℝ} {ξ : Fin 4 → ℝ} (hξ : ‖ξ - nsCycle 0‖ < 1 / 2)
    (hτ : |τ ξ - 2 * Real.pi| < Real.pi) (hP1 : poincareMap hK τ ξ 1 = 0)
    (hP0 : ‖poincareMap hK τ ξ - nsCycle 0‖ < 1 / 2) :
    τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ)) ∧
      |τ ξ - 2 * Real.pi| ≤ Real.pi * ‖ξ - nsCycle 0‖ := by
  set f := LocalField.localField (fun _ : ℝ => nsField ω c p) 6 0 with hfdef
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hco : ∀ i, |ξ i - nsCycle 0 i| < 1 / 2 := fun i =>
    (norm_le_pi_norm (ξ - nsCycle 0) i).trans_lt hξ
  have h0 := hco 0
  have h1 := hco 1
  have h2 := hco 2
  have h3 := hco 3
  rw [hp0] at h0 h1 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val, sub_zero] at h0 h1 h2 h3
  obtain ⟨h0a, h0b⟩ := abs_lt.1 h0
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
  have hs1 : sqr (pr1 ξ) = ξ 0 ^ 2 + ξ 1 ^ 2 := by simp [sqr]
  have hs2 : sqr (pr2 ξ) = ξ 2 ^ 2 + ξ 3 ^ 2 := by simp [sqr]
  have h1' : 0 < sqr (pr1 ξ) := by rw [hs1]; nlinarith
  have h1'' : sqr (pr1 ξ) ≤ 36 := by rw [hs1]; nlinarith
  have h2' : sqr (pr2 ξ) < 1 := by rw [hs2]; nlinarith
  obtain ⟨x, hx0, hx, -⟩ := nsField_exists_unique ω c p h2'
  have hbd := norm_le_six_of_solution hx (by
    rw [hx0]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6) two_ne_zero).1
      ((sq_norm_le_sqr _).trans (h1''.trans (by norm_num)))) (by rw [hx0]; exact h2')
  have hxf : IsIntegralCurveOn x (fun _ => f) (Ici 0) := fun t ht => by
    show HasDerivWithinAt x (f (x t)) (Ici 0) t
    rw [hfdef, LocalField.localField_eq (hbd t ht)]
    exact hx t ht
  have hpi := Real.pi_pos
  obtain ⟨hτa, hτb⟩ := abs_lt.1 hτ
  have hτ0 : 0 ≤ τ ξ := by linarith
  have hPx : poincareMap hK τ ξ = x (τ ξ) := by
    rw [← hx0]; exact poincareMap_eq hK τ hxf (by rwa [hx0])
  have hPn0 : 1 / 2 < x (τ ξ) 0 := by
    have h := (norm_le_pi_norm (poincareMap hK τ ξ - nsCycle 0) 0).trans_lt hP0
    rw [Pi.sub_apply, hp0, Real.norm_eq_abs, hPx] at h
    simp only [Matrix.cons_val_zero] at h
    linarith [(abs_lt.1 h).1]
  have hPn1 : x (τ ξ) 1 = 0 := by rw [← hPx]; exact hP1
  have hx1 := (isIntegralCurveOn_pr hx).1
  have hg1 : Continuous fun s : ℝ => 1 - s := by fun_prop
  have h1x : 0 < sqr (pr1 (x 0)) := by rw [hx0]; exact h1'
  have hZ := toComplex_planar_eq hg1 hx1 h1x hτ0
  simp only [Complex.ofReal_one, one_mul] at hZ
  set q := Real.sqrt (sqr (pr1 (x (τ ξ))) / sqr (pr1 (x 0))) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos (sqr_pos hg1 hx1 h1x hτ0) h1x)
  set z := toComplex (pr1 ξ) with hz
  set θ := Complex.arg z with hθ
  have hzre : z.re = ξ 0 := by simp [hz]
  have hzim : z.im = ξ 1 := by simp [hz]
  have hzn : 1 / 2 < ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [hzre, abs_of_pos (by linarith)] at h
    linarith
  have hz0 : toComplex (pr1 (x 0)) = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [hx0]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have key : toComplex (pr1 (x (τ ξ))) =
      ((q * ‖z‖ : ℝ) : ℂ) * Complex.exp (((τ ξ + θ : ℝ) : ℂ) * Complex.I) := by
    rw [hZ, hz0, show (((τ ξ + θ : ℝ) : ℂ) * Complex.I) = (τ ξ : ℂ) * Complex.I + θ * Complex.I
      by push_cast; ring, Complex.exp_add]
    push_cast
    ring
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, toComplex_re, pr1_apply] at hre
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, toComplex_im, pr1_apply] at him
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hre him
  rw [hPn1] at him
  have hqz : 0 < q * ‖z‖ := mul_pos hq0 (by linarith)
  have hsin : Real.sin (τ ξ + θ - 2 * Real.pi) = 0 := by
    rw [Real.sin_sub_two_pi]
    exact (mul_eq_zero.1 him.symm).resolve_left hqz.ne'
  have hcos : 0 < Real.cos (τ ξ + θ - 2 * Real.pi) := by
    rw [Real.cos_sub_two_pi]
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hqz.le hc
    linarith
  have hθb : |θ| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hzre]; linarith))
  obtain ⟨hθa, hθb'⟩ := abs_lt.1 hθb
  have hφa : -(Real.pi / 2) < τ ξ + θ - 2 * Real.pi := by
    by_contra hc
    push Not at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(τ ξ + θ - 2 * Real.pi))
      (by linarith) (by linarith)
    rw [Real.cos_neg] at this
    linarith
  have hφb : τ ξ + θ - 2 * Real.pi < Real.pi / 2 := by
    by_contra hc
    push Not at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := τ ξ + θ - 2 * Real.pi) hc
      (by linarith)
    linarith
  have hφ0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin
  have hτeq : τ ξ = 2 * Real.pi - θ := by linarith
  refine ⟨hτeq, ?_⟩
  -- `|arg z| ≤ (π/2) |Im z| / |z| ≤ π ‖ξ − p₀‖` (Jordan's inequality)
  rw [hτeq, show 2 * Real.pi - θ - 2 * Real.pi = -θ by ring, abs_neg]
  have hsθ : Real.sin |θ| ≤ |ξ 1| / ‖z‖ := by
    have e : |Real.sin θ| = |ξ 1| / ‖z‖ := by
      rw [hθ, Complex.sin_arg, abs_div, abs_norm, hzim]
    rw [← e]
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_neg h, Real.sin_neg]; exact neg_le_abs _
  have hJ := (Real.mul_le_sin (abs_nonneg θ) hθb.le).trans hsθ
  rw [le_div_iff₀ (by linarith)] at hJ
  have hA : 0 ≤ 2 / Real.pi * |θ| := by positivity
  have h4 : |θ| / Real.pi ≤ |ξ 1| := by
    have h5 : 2 / Real.pi * |θ| * (1 / 2) ≤ 2 / Real.pi * |θ| * ‖z‖ :=
      mul_le_mul_of_nonneg_left hzn.le hA
    have e : 2 / Real.pi * |θ| * (1 / 2) = |θ| / Real.pi := by field_simp
    linarith
  have he1 : |ξ 1| ≤ ‖ξ - nsCycle 0‖ := by
    calc |ξ 1| = ‖(ξ - nsCycle 0) 1‖ := by simp [hp0]
      _ ≤ ‖ξ - nsCycle 0‖ := norm_le_pi_norm _ 1
  rw [div_le_iff₀ hpi] at h4
  nlinarith

/-- **The Poincaré map of the cycle of `nsField` is its return map** (`p ≥ 1`, `N ≥ 1`). Let
`f̃ = LocalField.localField nsField 6` be the field cut off outside the ball of radius `6`
(smooth, globally `K`-Lipschitz, equal to `nsField` on the ball). The Poincaré map
`Π = PoincareSection.poincareMap` of `AndronovWittDegenerateField.exists_jet_poincareMap` for
`f̃` at the cycle `nsCycle` (period `2π`, section `{ξ : f̃(p) ⬝ (ξ − p) = 0} = {Im z₁ = 0}` through
`p = nsCycle 0 = (1, 0, 0, 0)`) has the fixed point `p`, the strict derivative
`Mm = sectionMatrix M f̃(p)` and the jet expansion of order `N` with the coefficients
`PoincareMapJet.poincareJet f̃ nsCycle 2π j`; near `p` (off the section too) its return time
satisfies `|τ ξ − 2π| < π` and `Π ξ` lies on the section, with `τ ξ = 2π − arg Z₁(ξ)` and
`|τ ξ − 2π| ≤ π ‖ξ − p‖` (`returnTime_eq_arg`); and on the section near `p`
(`ξ 1 = 0`) it is the return map of `nsField`: `Π ξ = x(2π)` for every solution `x` of
`nsField` from `ξ`, and `|Z₂(Π ξ) − μ (w + 2πc |w|^{2p} w)| ≤ C |w|^{2p+3}`, `w = Z₂(ξ)`,
`μ = e^{2πiω}` (one `C(c, p)` for all `ω`; for `p = 1` the first Lyapunov coefficient is
`ℓ₁ = 2πc`); its return time there is
`τ ξ = 2π`, so `Π ξ = x(2π)` also for every solution `x` of the cut-off field from `ξ`
(`PoincareSection.poincareMap_eq`). -/
@[tmio T, powerlib_foundation] theorem nsField_poincareMap (c : ℝ) {p : ℕ} (hp : 1 ≤ p) {N : ℕ}
    (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, ∃ K : NNReal,
    ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix
          (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle) (2 * Real.pi) 0)
          (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0)))).toContinuousLinearMap
        (nsCycle 0) ∧
      (∃ C' ρ : ℝ, 0 < ρ ∧ ∀ e : Fin 4 → ℝ, ‖e‖ ≤ ρ →
        ‖poincareMap hK τ (nsCycle 0 + e) - nsCycle 0 -
          sectionMatrix (monodromy (variationalMatrix
            (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle) (2 * Real.pi) 0)
            (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0)) *ᵥ e -
          ∑ j ∈ Finset.Icc 2 N, poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0)
            nsCycle (2 * Real.pi) j (fun _ => e)‖ ≤ C' * ‖e‖ ^ (N + 1)) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        |τ ξ - 2 * Real.pi| < Real.pi ∧ poincareMap hK τ ξ 1 = 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ)) ∧
          |τ ξ - 2 * Real.pi| ≤ Real.pi * ‖ξ - nsCycle 0‖) ∧
      ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        (∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧
        ‖toComplex (pr2 (poincareMap hK τ ξ)) - Complex.exp (2 * Real.pi * ω * Complex.I) *
            (toComplex (pr2 ξ) + (2 * Real.pi * c * ‖toComplex (pr2 ξ)‖ ^ (2 * p) : ℝ) *
              toComplex (pr2 ξ))‖ ≤ C * ‖toComplex (pr2 ξ)‖ ^ (2 * p + 3) ∧
        τ ξ = 2 * Real.pi := by
  obtain ⟨C, hC, hret⟩ := nsField_return c hp
  refine ⟨C, hC, fun ω => ?_⟩
  set f := LocalField.localField (fun _ : ℝ => nsField ω c p) 6 0 with hfdef
  have hF1 : ContDiff ℝ 1 (nsField ω c p) := contDiff_nsField ω c p
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => nsField ω c p) t) x :=
    fun _ x => (hF1.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin 4 → ℝ) =>
      fderiv ℝ ((fun _ : ℝ => nsField ω c p) q.1) q.2 :=
    (hF1.continuous_fderiv one_ne_zero).comp continuous_snd
  obtain ⟨K, hK⟩ := LocalField.exists_lipschitzWith_localField hGd hD one_pos
    (fun _ => rfl : Periodic (fun _ : ℝ => nsField ω c p) 1) 6
  have hfK : LipschitzWith K f := hK 0
  have hf : ContDiff ℝ (N + 1) f := by
    have h := LocalField.contDiff_localField (G := fun _ : ℝ => nsField ω c p) (R := 6) (t := 0)
      (k := ((N + 1 : ℕ) : ℕ∞)) (contDiff_nsField ω c p)
    exact_mod_cast h
  have hcyc : ∀ t, ‖nsCycle t‖ ≤ 6 := fun t => by
    rw [nsCycle]
    refine (norm_join_le _ _).trans ?_
    rw [norm_zero, add_zero]
    linarith [norm_unitCycle_le t]
  have hfe : ∀ t, f (nsCycle t) = nsField ω c p (nsCycle t) := fun t =>
    LocalField.localField_eq (hcyc t)
  have hxs : ∀ t, HasDerivAt nsCycle (f (nsCycle t)) t := fun t => by
    rw [hfe]; exact hasDerivAt_nsCycle ω c p t
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hf0 : f (nsCycle 0) = ![0, 1, 0, 0] := by
    rw [hfe, hp0]
    funext i
    fin_cases i <;> simp [nsField, NeimarkSackerCycles.join, planarField, sqr, Transform.J,
      dotProduct, Fin.sum_univ_two]
  have hne : f (nsCycle 0) ≠ 0 := by
    rw [hf0]; intro h; have := congrFun h 1; simp at this
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C', ρ, hρ, hb⟩ :=
    AndronovWittDegenerateField.exists_jet_poincareMap hf hfK hxs Real.two_pi_pos
      nsCycle_periodic hne hN
  have hP1 : ∀ ξ, ‖ξ - nsCycle 0‖ < r → poincareMap hfK τ ξ 1 = 0 := fun ξ hξ => by
    have h := (hsec ξ hξ).2
    rw [hf0, hp0] at h
    simpa [dotProduct, Fin.sum_univ_four] using h
  -- off the section: the first return time is `2π − arg Z₁(ξ)` (`Z₁` turns with unit speed)
  obtain ⟨r₂, hr₂, hPc⟩ := Metric.continuousAt_iff.1 hPD.continuousAt (1 / 2) (by norm_num)
  have hτarg : ∀ ξ, ‖ξ - nsCycle 0‖ < min r (min (1 / 2) r₂) →
      τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ)) ∧
        |τ ξ - 2 * Real.pi| ≤ Real.pi * ‖ξ - nsCycle 0‖ := fun ξ hξ => by
    have hξr : ‖ξ - nsCycle 0‖ < r := hξ.trans_le (min_le_left _ _)
    have h2 := hPc (show dist ξ (nsCycle 0) < r₂ by
      rw [dist_eq_norm]; exact hξ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hPp, dist_eq_norm] at h2
    exact returnTime_eq_arg hfK (hξ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((hsec ξ hξr).1.trans_le (by linarith)) (hP1 ξ hξr) h2
  refine ⟨K, hfK, τ, min r (min (1 / 2) r₂), lt_min hr (lt_min (by norm_num) hr₂), hPp, hPD,
    ⟨C', ρ, hρ, hb⟩, fun ξ hξ => ⟨(hsec ξ (hξ.trans_le (min_le_left _ _))).1.trans_le
      (by linarith), hP1 ξ (hξ.trans_le (min_le_left _ _))⟩, hτarg, fun ξ hξ hξ1 => ?_⟩
  have hξr : ‖ξ - nsCycle 0‖ < r := hξ.trans_le (min_le_left _ _)
  have hco : ∀ i, |ξ i - nsCycle 0 i| < 1 / 2 := fun i =>
    (norm_le_pi_norm (ξ - nsCycle 0) i).trans_lt
      (hξ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h0 := hco 0
  have h2 := hco 2
  have h3 := hco 3
  rw [hp0] at h0 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val, sub_zero] at h0 h2 h3
  obtain ⟨h0a, h0b⟩ := abs_lt.1 h0
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
  have hs1 : sqr (pr1 ξ) = ξ 0 ^ 2 := by simp [sqr, hξ1]
  have hs2 : sqr (pr2 ξ) = ξ 2 ^ 2 + ξ 3 ^ 2 := by simp [sqr]
  have h1' : 0 < sqr (pr1 ξ) := by rw [hs1]; nlinarith
  have h1'' : sqr (pr1 ξ) ≤ 36 := by rw [hs1]; nlinarith
  have h2' : sqr (pr2 ξ) < 1 := by rw [hs2]; nlinarith
  obtain ⟨x, hx0, hx, huniq⟩ := nsField_exists_unique ω c p h2'
  have hbd := norm_le_six_of_solution hx (by
    rw [hx0]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6) two_ne_zero).1
      ((sq_norm_le_sqr _).trans (h1''.trans (by norm_num)))) (by rw [hx0]; exact h2')
  have hxf : IsIntegralCurveOn x (fun _ => f) (Ici 0) := fun t ht => by
    show HasDerivWithinAt x (f (x t)) (Ici 0) t
    rw [hfdef, LocalField.localField_eq (hbd t ht)]
    exact hx t ht
  obtain ⟨hτ, -⟩ := hsec ξ hξr
  have hpi := Real.pi_pos
  obtain ⟨hτa, hτb⟩ := abs_lt.1 hτ
  have hτ0 : 0 ≤ τ ξ := by linarith
  have hPx : poincareMap hfK τ ξ = x (τ ξ) := by
    rw [← hx0]; exact poincareMap_eq hfK τ hxf (by rwa [hx0])
  have hP1 : poincareMap hfK τ ξ 1 = 0 := hP1 ξ hξr
  -- the return time is `2π`
  have hx1 := (isIntegralCurveOn_pr hx).1
  have hg1 : Continuous fun s : ℝ => 1 - s := by fun_prop
  have h1x : 0 < sqr (pr1 (x 0)) := by rw [hx0]; exact h1'
  have hZ := toComplex_planar_eq hg1 hx1 h1x hτ0
  set q := Real.sqrt (sqr (pr1 (x (τ ξ))) / sqr (pr1 (x 0))) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos (sqr_pos hg1 hx1 h1x hτ0) h1x)
  have him := congrArg Complex.im hZ
  have hZ0 : toComplex (pr1 (x 0)) = (ξ 0 : ℂ) := by
    apply Complex.ext <;> simp [hx0, hξ1]
  rw [hZ0, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at him
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, toComplex_im] at him
  have hxt1 : pr1 (x (τ ξ)) 1 = 0 := by rw [pr1_apply, ← hPx]; exact hP1
  rw [hxt1] at him
  have hsin : Real.sin (τ ξ) = 0 := by
    have h : Real.sin (τ ξ) * (q * ξ 0) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right (mul_pos hq0 (by linarith)).ne'
  have hτ2 : τ ξ = 2 * Real.pi := by
    have h := (Real.sin_eq_zero_iff_of_lt_of_lt (x := τ ξ - 2 * Real.pi) (by linarith)
      (by linarith)).1 (by rw [Real.sin_sub_two_pi, hsin])
    linarith
  rw [hτ2] at hPx
  refine ⟨fun y hy0 hy => ?_, ?_⟩
  · rw [hPx]
    exact (huniq y hy0 hy (mem_Ici.2 (by positivity))).symm
  · obtain ⟨-, -, h3⟩ := hret ω x hx h1x (by rw [hx0]; exact h2')
    rw [hPx]
    rw [hx0] at h3
    exact ⟨h3, hτ2⟩

end powerlib.Periodic.NeimarkSackerCyclesReturnMap
