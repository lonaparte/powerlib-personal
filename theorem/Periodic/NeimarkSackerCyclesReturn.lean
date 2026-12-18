import theorem.Periodic.NeimarkSackerCycles

/-! # The return map of the flows `nsField`: the first Lyapunov coefficient `2π c`

`theorem/Periodic/NeimarkSackerCycles.lean` realizes the planar Neimark–Sacker counterexamples by
the cycle `|z₁| = 1` of the fields `nsField ω c p` on `ℝ⁴ = ℂ²`,
`ż₁ = J z₁ + (1 − |z₁|²) z₁`, `ż₂ = ω J z₂ + c |z₂|^{2p} (1 − |z₂|²) z₂`, and leaves the return
map uncomputed (Scope: "checked numerically"). This module computes it along every solution.

* **Planar fields with constant angular speed** (`toComplex_planar_eq`): along every solution of
  `ż = ω J z + g(|z|²) z` (`CriticalCycles.planarField`, `g` continuous) starting off `0`, in the
  complex coordinate `Z = z₀ + i z₁` (`Transform.toComplex`),
  `Z(t) = e^{iωt} √(s(t)/s(0)) Z(0)`, `s = |z|²` — the solution turns by exactly `ω t` and only
  its modulus follows the radial law `ṡ = 2 g(s) s` (the quantity
  `e^{−iωt} Z(t)/√s(t)` has zero right derivative, `hasDerivWithinAt_frame`; `s > 0` by the
  exponential bounds `s(0) e^{−2Kt} ≤ s(t) ≤ s(0) e^{2Kt}` for `|g(s)| ≤ K`, `sqr_exp_bounds`).
* **The section** (`nsField_return`, (i)): the `z₁`-component of every solution of
  `nsField ω c p` with `z₁(0) ≠ 0` returns at time `2π` to the ray through `z₁(0)`:
  `Z₁(2π) = λ₁ Z₁(0)`, `λ₁ > 0`; so the return map to the section `{arg z₁ = const}` is the
  time-`2π` map of the transverse equation.
* **The transverse map** (`nsField_return`, (ii)–(iii)): `Z₂(2π) = μ λ Z₂(0)` with `μ = e^{2πiω}`,
  `λ > 0`, `λ² = s₂(2π)/s₂(0)`, and with a constant `C(c, p)` for all solutions with
  `s₂(0) = |w|² < 1`: `|λ − 1 − 2πc |w|^{2p}| ≤ C |w|^{2p+2}`, hence
  `|Z₂(2π) − μ (w + 2πc |w|^{2p} w)| ≤ C |w|^{2p+3}`, `w = Z₂(0)`. The return map is
  `w ↦ μ w + 2πc μ |w|^{2p} w + O(|w|^{2p+3})`: for `p = 1` the cubic coefficient is
  `c₁ = 2πc μ` and the first Lyapunov coefficient is `ℓ₁ = Re(μ̄ c₁) = 2πc`; for `p = 2` the
  cubic coefficient vanishes (`ℓ₁ = 0`) and the quintic one is `2πc μ`, the second radial
  coefficient of `Map.NeimarkSackerHigher.radialCoeff` being `ρ₂ = 4πc` (the radial law
  `|P(w)|² = |w|² + 4πc |w|^{2p+2} + O(|w|^{2p+4})`, `sqr_two_pi`).
* **The unit circle is not crossed** (`sqr_le_two`, `sqr_lt_one`): along the transverse equation
  from `|z₂|² < 1`, `|z₂|² ≤ 2` and, for every `c`, `|z₂|² < 1` for all `t ≥ 0` (Grönwall on
  `(|z₂|² − 1)² e^{2Kt}`).
* **The transverse law in continuous time** (`inv_sqr_pow_bounds`, `tendsto_mul_sqr_pow`):
  `d/dt s₂^{−p} = −2pc + 2pc s₂`, so `s₂^{−p}` lies between `s₂(0)^{−p} − 2pct + 2p a t` and
  `s₂(0)^{−p} − 2pct + 2p b t` while `a ≤ c s₂ ≤ b`; for `c < 0` and `0 < s₂(0) < 1` the exact
  limit `t |z₂(t)|^{2p} → 1/(2p|c|)` holds (the algebraic rate of the flow, the continuous
  counterpart of the rate `k |w_k|^{2p} → 1/(4πp|c|)` of the returns).

Scope.
* `ℝ⁴ = Fin 4 → ℝ`, solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`), the planar coordinate
  `Transform.toComplex`; the return map is described along every solution (by the solution's
  values at `0` and `2π`), not as a function `ℝ² → ℝ²`: the existence and uniqueness of
  solutions from every section point with `|z₂|² < 1`, the first return time `2π` and the return
  map as the time-`2π` solution map are
  `NeimarkSackerCyclesReturnMap.nsField_exists_unique` and
  `NeimarkSackerCyclesReturnMap.nsField_returnMap`; the verdict theorems of
  `theorem/Map/NeimarkSackerHigher.lean` are not applied to the return map; the expansion above
  is the hypothesis they take, with `U = z`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map of
a cycle), §4.7 (the Neimark–Sacker normal form and `ℓ₁`); Hirsch, Smale and Devaney,
*Differential Equations, Dynamical Systems, and an Introduction to Chaos*, Ch. 8 (planar systems
in polar coordinates); the open item of `theorem/Periodic/NeimarkSackerCycles.lean` (Scope: "The
Lyapunov coefficient of the return map is not computed formally"; "The algebraic rate
`|z₂(t)|² ~ 1/(2|c| p t)^{1/p}` of the flow is not formalized"); wave-14 brief H5f, item 3, and
H5j, item 3 (`sqr_lt_one`, the invariance of `|z₂|² < 1` for every `c`, beside `sqr_le_two`).

Results.
* Planar fields: `toComplex_planarField`, `sq_norm_toComplex`, `sqr_exp_bounds`, `sqr_pos`,
  `hasDerivWithinAt_frame`, **`toComplex_planar_eq`**.
* The transverse radial law: `sqr_le_two`, `sqr_lt_one`, **`sqr_two_pi`**, `inv_sqr_pow_bounds`,
  **`tendsto_mul_sqr_pow`**.
* The return map: **`nsField_return`**.

Corrections.
None: computes what the base checked numerically (`z₂ ↦ e^{iθ} z₂ (1 + 2πc |z₂|^{2p} + …)`).

Family and connection conclusions.
None: static evidence on autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCyclesReturn

open Set Function Filter Topology CriticalCycles NeimarkSackerCycles Transform

/-! ## Planar fields with constant angular speed -/

/-- The field in the complex coordinate: `ω J z + g(s) z ↦ (iω + g(s)) Z`. -/
@[tmio T, powerlib_foundation] theorem toComplex_planarField (ω : ℝ) (g : ℝ → ℝ)
    (z : Fin 2 → ℝ) :
    toComplex (planarField (fun _ => ω) g z) =
      ((ω : ℂ) * Complex.I + (g (sqr z) : ℂ)) * toComplex z := by
  apply Complex.ext
  · simp only [toComplex_re, planarField_apply_zero, Complex.mul_re, Complex.add_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, toComplex_im]
    ring
  · simp only [toComplex_im, planarField_apply_one, Complex.mul_im, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, toComplex_re]
    ring

@[tmio T, powerlib_foundation] theorem sq_norm_toComplex (z : Fin 2 → ℝ) :
    ‖toComplex z‖ ^ 2 = sqr z := by
  rw [Complex.sq_norm, Complex.normSq_apply, toComplex_re, toComplex_im, sqr]
  ring

variable {ω : ℝ} {g : ℝ → ℝ} {y : ℝ → Fin 2 → ℝ}

/-- **Exponential bounds on the squared radius.** If `|g(s(t))| ≤ K` on `[0, T]` along a
solution of `ż = ω J z + g(s) z`, then `s(0) e^{−2Kt} ≤ s(t) ≤ s(0) e^{2Kt}` there. -/
@[tmio T, powerlib_foundation] theorem sqr_exp_bounds
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) g) (Ici 0)) {T K : ℝ}
    (hK : ∀ t ∈ Icc 0 T, |g (sqr (y t))| ≤ K) :
    ∀ t ∈ Icc 0 T, sqr (y 0) * Real.exp (-(2 * K) * t) ≤ sqr (y t) ∧
      sqr (y t) ≤ sqr (y 0) * Real.exp (2 * K * t) := by
  have hs : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => sqr (y r))
      (2 * g (sqr (y t)) * sqr (y t)) (Ici t) t := fun t ht =>
    (hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht)
  have hcs : ContinuousOn (fun r => sqr (y r)) (Icc 0 T) := fun t ht =>
    (hasDerivWithinAt_sqr hy ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hnn : ∀ t, 0 ≤ sqr (y t) := fun t => by unfold sqr; positivity
  intro t ht
  constructor
  · -- `−s e^{2Kt}` does not increase
    have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun r => -(sqr (y r) * Real.exp (2 * K * r)))
      (f' := fun r => -(2 * g (sqr (y r)) * sqr (y r) * Real.exp (2 * K * r) +
        sqr (y r) * (Real.exp (2 * K * r) * (2 * K))))
      (hcs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).neg
      (fun r hr => ((hs r hr.1).mul ((Real.hasDerivAt_exp _).comp r
        (((hasDerivAt_id r).const_mul (2 * K)).congr_deriv (by ring))).hasDerivWithinAt).neg)
      (B := fun _ => -sqr (y 0)) (B' := fun _ => 0) (by simp) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun r hr => by
        have h1 := abs_le.mp (hK r (Ico_subset_Icc_self hr))
        have h2 := hnn r
        have h3 := Real.exp_pos (2 * K * r)
        nlinarith [mul_nonneg h2 h3.le, mul_nonneg (mul_nonneg h2 h3.le) (by linarith [h1.1] :
          0 ≤ g (sqr (y r)) + K)]) ht
    have he : Real.exp (-(2 * K) * t) * Real.exp (2 * K * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h' : sqr (y 0) ≤ sqr (y t) * Real.exp (2 * K * t) := by
      have := h; simp at this; linarith
    calc sqr (y 0) * Real.exp (-(2 * K) * t)
        ≤ sqr (y t) * Real.exp (2 * K * t) * Real.exp (-(2 * K) * t) :=
          mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _ = sqr (y t) := by rw [mul_assoc, mul_comm (Real.exp _), he, mul_one]
  · -- `s e^{−2Kt}` does not increase
    have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (f := fun r => sqr (y r) * Real.exp (-(2 * K) * r))
      (f' := fun r => 2 * g (sqr (y r)) * sqr (y r) * Real.exp (-(2 * K) * r) +
        sqr (y r) * (Real.exp (-(2 * K) * r) * (-(2 * K))))
      (hcs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun r hr => (hs r hr.1).mul ((Real.hasDerivAt_exp _).comp r
        (((hasDerivAt_id r).const_mul (-(2 * K))).congr_deriv (by ring))).hasDerivWithinAt)
      (B := fun _ => sqr (y 0)) (B' := fun _ => 0) (by simp) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun r hr => by
        have h1 := abs_le.mp (hK r (Ico_subset_Icc_self hr))
        have h2 := hnn r
        have h3 := Real.exp_pos (-(2 * K) * r)
        nlinarith [mul_nonneg (mul_nonneg h2 h3.le) (by linarith [h1.2] :
          0 ≤ K - g (sqr (y r)))]) ht
    have he : Real.exp (-(2 * K) * t) * Real.exp (2 * K * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h' : sqr (y t) * Real.exp (-(2 * K) * t) ≤ sqr (y 0) := by
      have := h; simp at this; linarith
    calc sqr (y t) = sqr (y t) * Real.exp (-(2 * K) * t) * Real.exp (2 * K * t) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ sqr (y 0) * Real.exp (2 * K * t) :=
          mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le

/-- A solution starting off `0` stays off `0` (`g` continuous). -/
@[tmio T, powerlib_foundation] theorem sqr_pos (hg : Continuous g)
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) g) (Ici 0))
    (h0 : 0 < sqr (y 0)) {t : ℝ} (ht : 0 ≤ t) : 0 < sqr (y t) := by
  have hcs : ContinuousOn (fun r => g (sqr (y r))) (Icc 0 t) := fun r hr =>
    hg.continuousAt.comp_continuousWithinAt
      ((hasDerivWithinAt_sqr hy hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcs
  have := (sqr_exp_bounds hy (T := t) (K := K) fun r hr => by
    simpa [Real.norm_eq_abs] using hK r hr) t ⟨ht, le_rfl⟩
  exact lt_of_lt_of_le (mul_pos h0 (Real.exp_pos _)) this.1

/-- **The rotating, normalized frame is constant**: `e^{−iωt} Z(t)/√s(t)` has zero right
derivative wherever `s(t) > 0`. -/
@[tmio T, powerlib_foundation] theorem hasDerivWithinAt_frame
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) g) (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) (hs : 0 < sqr (y t)) :
    HasDerivWithinAt (fun r => (Real.sqrt (sqr (y r)))⁻¹ •
      (Complex.exp (-((ω : ℂ) * r * Complex.I)) * toComplex (y r))) 0 (Ici 0) t := by
  set L : (Fin 2 → ℝ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap complexEquiv.toLinearMap
  have hL : ∀ z, L z = toComplex z := fun z => rfl
  have hZ : HasDerivWithinAt (fun r => toComplex (y r))
      (((ω : ℂ) * Complex.I + (g (sqr (y t)) : ℂ)) * toComplex (y t)) (Ici 0) t := by
    have := L.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
    simp only [hL, toComplex_planarField] at this
    exact this
  have hE : HasDerivWithinAt (fun r : ℝ => Complex.exp (-((ω : ℂ) * r * Complex.I)))
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I))) (Ici 0) t := by
    have h1 : HasDerivAt (fun r : ℝ => -((ω : ℂ) * r * Complex.I)) (-((ω : ℂ) * Complex.I)) t :=
      by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-((ω : ℂ) * Complex.I))
        convert h0 using 1
        · funext r; simp only [Complex.ofRealCLM_apply]; ring
        · simp
    exact (h1.cexp).hasDerivWithinAt
  have hS := hasDerivWithinAt_sqr hy ht
  have hsq : Real.sqrt (sqr (y t)) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hR := (hS.sqrt hs.ne').inv hsq
  have h := hR.smul (hE.mul hZ)
  convert h using 1
  have hsq2 : Real.sqrt (sqr (y t)) ^ 2 = sqr (y t) := Real.sq_sqrt hs.le
  simp only [Pi.inv_apply, Pi.mul_apply, Complex.real_smul]
  push_cast
  generalize g (sqr (y t)) = G
  generalize Real.sqrt (sqr (y t)) = q at hsq hsq2 ⊢
  rw [← hsq2]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast hsq
  field_simp
  push_cast
  ring

/-- **Constant angular speed.** Along every solution of `ż = ω J z + g(|z|²) z` (`g`
continuous) with `z(0) ≠ 0`, `Z(t) = e^{iωt} √(s(t)/s(0)) Z(0)` for `t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem toComplex_planar_eq (hg : Continuous g)
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) g) (Ici 0))
    (h0 : 0 < sqr (y 0)) {T : ℝ} (hT : 0 ≤ T) :
    toComplex (y T) = Complex.exp ((ω : ℂ) * T * Complex.I) *
      (Real.sqrt (sqr (y T) / sqr (y 0)) : ℂ) * toComplex (y 0) := by
  set Q : ℝ → ℂ := fun r => (Real.sqrt (sqr (y r)))⁻¹ •
      (Complex.exp (-((ω : ℂ) * r * Complex.I)) * toComplex (y r)) with hQ
  have hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt Q 0 (Ici 0) r := fun r hr =>
    hasDerivWithinAt_frame hy hr.1 (sqr_pos hg hy h0 hr.1)
  have hc := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun r hr => (hd r hr).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono (Ici_subset_Ici.2 hr.1)) T ⟨hT, le_rfl⟩
  simp only [hQ, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    at hc
  rw [Complex.real_smul, Complex.real_smul] at hc
  have hsT := sqr_pos hg hy h0 hT
  have h1 : Real.sqrt (sqr (y T)) ≠ 0 := (Real.sqrt_pos.mpr hsT).ne'
  have h1' : (Real.sqrt (sqr (y T)) : ℂ) ≠ 0 := by exact_mod_cast h1
  have he : Complex.exp ((ω : ℂ) * T * Complex.I) * Complex.exp (-((ω : ℂ) * T * Complex.I)) =
      1 := by rw [← Complex.exp_add]; simp
  rw [Real.sqrt_div' _ h0.le]
  calc toComplex (y T) = Complex.exp ((ω : ℂ) * T * Complex.I) *
        Complex.exp (-((ω : ℂ) * T * Complex.I)) * toComplex (y T) := by rw [he, one_mul]
    _ = Complex.exp ((ω : ℂ) * T * Complex.I) * (Real.sqrt (sqr (y T)) : ℂ) *
        (((Real.sqrt (sqr (y T)))⁻¹ : ℝ) * (Complex.exp (-((ω : ℂ) * T * Complex.I)) *
          toComplex (y T))) := by push_cast; field_simp
    _ = Complex.exp ((ω : ℂ) * T * Complex.I) * (Real.sqrt (sqr (y T)) : ℂ) *
        (((Real.sqrt (sqr (y 0)))⁻¹ : ℝ) * toComplex (y 0)) := by rw [hc]
    _ = _ := by push_cast; ring

/-! ## The transverse radial law -/

/-- Along the transverse equation `ż₂ = ω J z₂ + c s^p (1 − s) z₂` started in `s < 1`, the
squared radius stays `≤ 2` (for `c ≥ 0` it moves towards `1`, for `c < 0` it decreases). -/
@[tmio T, powerlib_foundation] theorem sqr_le_two {c : ℝ} {p : ℕ}
    (hy : IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0))
    (h1 : sqr (y 0) < 1) {t : ℝ} (ht : 0 ≤ t) : sqr (y t) ≤ 2 := by
  have hnn : ∀ z, 0 ≤ sqr z := fun z => by unfold sqr; positivity
  rcases le_or_gt 0 c with hc | hc
  · have h := lyapunov_le hy hasFDerivAt_sqr_sub_one_sq (c' := (sqr (y 0) - 1) ^ 2 + 1)
      (fun z _ => by
        rw [_root_.smul_apply, sqrD_planarField, smul_eq_mul]
        have h0 := hnn z
        have := mul_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg h0 p)) h0)
          (sq_nonneg (1 - sqr z))
        nlinarith [this]) (by linarith) t ht
    have h0 := hnn (y 0)
    nlinarith [h, hnn (y t)]
  · have h := lyapunov_le hy hasFDerivAt_sqr (c' := 1) (fun z hz => by
      rw [sqrD_planarField]
      have h0 := hnn z
      have : 0 ≤ sqr z ^ p := pow_nonneg h0 p
      have h2 : 0 ≤ sqr z ^ p * sqr z * (1 - sqr z) :=
        mul_nonneg (mul_nonneg this h0) (by linarith : (0 : ℝ) ≤ 1 - sqr z)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -c) h2]) h1 t ht
    linarith

/-- **The unit circle is not crossed** along `ż = ω J z + c s^p (1 − s) z` (any `c`): from
`s(0) < 1`, `s(t) < 1` for all `t ≥ 0` (`s = |z|²`). With `u = 1 − s`, `u̇ = −2c s^{p+1} u`, so
the Grönwall weight gives `(s − 1)² e^{2Kt}` non-decreasing for `K = 2|c| 2^{p+1}`
(`s ≤ 2`, `sqr_le_two`), hence `s ≠ 1`. -/
@[tmio T, powerlib_foundation] theorem sqr_lt_one {c : ℝ} {p : ℕ}
    (hy : IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0))
    (h1 : sqr (y 0) < 1) {t : ℝ} (ht : 0 ≤ t) : sqr (y t) < 1 := by
  have hs : ∀ r, 0 ≤ r → HasDerivWithinAt (fun r => sqr (y r))
      (2 * (c * sqr (y r) ^ p * (1 - sqr (y r))) * sqr (y r)) (Ici r) r := fun r hr =>
    (hasDerivWithinAt_sqr hy hr).mono (Ici_subset_Ici.2 hr)
  have hcs : ContinuousOn (fun r => sqr (y r)) (Icc 0 t) := fun r hr =>
    (hasDerivWithinAt_sqr hy hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  set K := 2 * |c| * 2 ^ (p + 1) with hK
  -- `(s − 1)² e^{2Kt}` does not decrease (`|2c s^{p+1}| ≤ K` for `0 ≤ s ≤ 2`)
  have hne : ∀ r ∈ Icc 0 t, (sqr (y 0) - 1) ^ 2 ≤ (sqr (y r) - 1) ^ 2 * Real.exp (2 * K * r) := by
    intro r hr
    have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun r => -((sqr (y r) - 1) ^ 2 * Real.exp (2 * K * r)))
      (f' := fun r => -(2 * (sqr (y r) - 1) *
        (2 * (c * sqr (y r) ^ p * (1 - sqr (y r))) * sqr (y r)) * Real.exp (2 * K * r) +
        (sqr (y r) - 1) ^ 2 * (Real.exp (2 * K * r) * (2 * K))))
      (((hcs.sub continuousOn_const).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).neg
      (fun r hr => by
        have h := ((((hs r hr.1).sub_const 1).pow 2).mul ((Real.hasDerivAt_exp _).comp r
          ((hasDerivAt_id r).const_mul (2 * K))).hasDerivWithinAt).neg
        convert h using 1
        · funext x; simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Function.comp, id]
        · simp only [Function.comp, id, Pi.pow_apply]; push_cast; ring)
      (B := fun _ => -(sqr (y 0) - 1) ^ 2) (B' := fun _ => 0) (by simp) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun r hr => by
        have h0 := sqr_nonneg (y r)
        have h2 := sqr_le_two hy h1 hr.1
        have hpw : sqr (y r) ^ (p + 1) ≤ 2 ^ (p + 1) := pow_le_pow_left₀ h0 h2 _
        have hc2 : 2 * c * sqr (y r) ^ (p + 1) ≤ K := by
          rw [hK]
          have := pow_nonneg h0 (p + 1)
          nlinarith [le_abs_self c, abs_nonneg c, neg_abs_le c]
        have h3 := Real.exp_pos (2 * K * r)
        have e : 2 * (sqr (y r) - 1) *
            (2 * (c * sqr (y r) ^ p * (1 - sqr (y r))) * sqr (y r)) * Real.exp (2 * K * r) +
            (sqr (y r) - 1) ^ 2 * (Real.exp (2 * K * r) * (2 * K)) =
            2 * ((sqr (y r) - 1) ^ 2 * Real.exp (2 * K * r)) *
              (K - 2 * c * sqr (y r) ^ (p + 1)) := by ring
        rw [e]
        have := mul_nonneg (mul_nonneg (sq_nonneg (sqr (y r) - 1)) h3.le) (sub_nonneg.2 hc2)
        linarith) hr
    simp only [neg_le_neg_iff] at h
    linarith
  by_contra hge
  obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc ht hcs ⟨h1.le, not_lt.1 hge⟩
  have := hne r hr
  simp only at hr1
  rw [hr1, sub_self] at this
  simp at this
  nlinarith

/-- `|a^n − b^n| ≤ n M^{n−1} |a − b|` for `0 ≤ a, b ≤ M`. -/
@[tmio T, powerlib_foundation] private theorem abs_pow_sub_pow_le_of_le {a b M : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a ^ n - b ^ n| ≤ |a - b| * n * M ^ (n - 1) := by
  refine (abs_pow_sub_pow_le a b n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg a))
      (max_le (by rwa [abs_of_nonneg ha]) (by rwa [abs_of_nonneg hb])) _) (by positivity))

/-- **The transverse radial law over one period.** There is `C = C(c, p)` such that every solution
of `ż₂ = ω J z₂ + c s^p (1 − s) z₂` with `s(0) < 1` satisfies
`|s(2π) − s(0) − 4πc s(0)^{p+1}| ≤ C s(0)^{p+2}` (`s = |z₂|²`, `p ≥ 1`). -/
@[tmio T, powerlib_foundation] theorem sqr_two_pi (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℝ) (y : ℝ → Fin 2 → ℝ), IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0) →
      sqr (y 0) < 1 →
      |sqr (y (2 * Real.pi)) - sqr (y 0) - 4 * Real.pi * c * sqr (y 0) ^ (p + 1)| ≤
        C * sqr (y 0) ^ (p + 2) := by
  set K : ℝ := |c| * 2 ^ p with hK
  set E : ℝ := Real.exp (2 * K * (2 * Real.pi)) with hE
  have hK0 : 0 ≤ K := by positivity
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set D : ℝ := 4 * Real.pi * |c| * E ^ (p + 1) with hD
  set D' : ℝ := D * ((p + 1) * E ^ p + (p + 2) * E ^ (p + 1)) with hD'
  refine ⟨4 * Real.pi * |c| * D' + 4 * Real.pi * |c|, by positivity, fun ω y hy h1 => ?_⟩
  set s₀ := sqr (y 0) with hs₀
  have hnn : ∀ t, 0 ≤ sqr (y t) := fun t => by unfold sqr; positivity
  have h0 : 0 ≤ s₀ := hnn 0
  have hs₀1 : s₀ ≤ 1 := h1.le
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  -- `|g(s)| ≤ |c| s^p ≤ K` along the solution
  have hg : ∀ t, 0 ≤ t → |c * sqr (y t) ^ p * (1 - sqr (y t))| ≤ |c| * sqr (y t) ^ p := by
    intro t ht
    have h2 := sqr_le_two hy h1 ht
    have h3 := hnn t
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h3 p)]
    have : |1 - sqr (y t)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |c| * sqr (y t) ^ p)
    linarith
  have hgK : ∀ t ∈ Icc 0 (2 * Real.pi), |c * sqr (y t) ^ p * (1 - sqr (y t))| ≤ K := by
    intro t ht
    refine (hg t ht.1).trans ?_
    rw [hK]
    gcongr
    all_goals first | exact hnn t | exact sqr_le_two hy h1 ht.1
  have hbnd := sqr_exp_bounds hy hgK
  have hup : ∀ t ∈ Icc 0 (2 * Real.pi), sqr (y t) ≤ E * s₀ := by
    intro t ht
    refine (hbnd t ht).2.trans ?_
    rw [mul_comm]
    gcongr
    rw [hE]
    gcongr
    exact ht.2
  have hEs : s₀ ≤ E * s₀ := le_mul_of_one_le_left h0 hE1
  have hs : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => sqr (y r))
      (2 * (c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t)) (Ici t) t := fun t ht =>
    (hasDerivWithinAt_sqr hy ht).mono (Ici_subset_Ici.2 ht)
  have hcs : ContinuousOn (fun r => sqr (y r)) (Icc 0 (2 * Real.pi)) := fun t ht =>
    (hasDerivWithinAt_sqr hy ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  -- first: `|s(t) − s₀| ≤ D s₀^{p+1}`
  have hdist : ∀ t ∈ Icc 0 (2 * Real.pi), |sqr (y t) - s₀| ≤ D * s₀ ^ (p + 1) := by
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := 2 * Real.pi)
      (C := 2 * |c| * (E * s₀) ^ (p + 1)) hcs (fun t ht => hs t ht.1) (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        have e : 2 * (c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t) =
            2 * ((c * sqr (y t) ^ p * (1 - sqr (y t))) * sqr (y t)) := by ring
        rw [e, abs_mul, abs_mul, abs_of_nonneg (hnn t), abs_two]
        have h2 := hg t ht.1
        have h3 : |c| * sqr (y t) ^ p * sqr (y t) ≤ |c| * (E * s₀) ^ (p + 1) := by
          rw [mul_assoc, ← pow_succ]
          gcongr
          · exact hnn t
          · exact hup t ht'
        nlinarith [mul_le_mul_of_nonneg_right h2 (hnn t)])
    intro t ht
    have := h t ht
    rw [Real.norm_eq_abs, sub_zero] at this
    refine this.trans ?_
    rw [hD, mul_pow]
    have : t ≤ 2 * Real.pi := ht.2
    have h5 : 0 ≤ 2 * |c| * (E ^ (p + 1) * s₀ ^ (p + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h5]
  -- second: the drift of `s(t) − 2c h(s₀) t`, `h(x) = x^{p+1} (1 − x)`
  set h₀ : ℝ := s₀ ^ (p + 1) * (1 - s₀) with hh₀
  have hmain := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := 2 * Real.pi)
    (f := fun r => sqr (y r) - 2 * c * h₀ * r)
    (f' := fun r => 2 * (c * sqr (y r) ^ p * (1 - sqr (y r))) * sqr (y r) - 2 * c * h₀ * 1)
    (C := 2 * |c| * (D' * s₀ ^ (p + 2)))
    (hcs.sub (continuousOn_const.mul continuousOn_id))
    (fun t ht => (hs t ht.1).sub (((hasDerivAt_id t).const_mul (2 * c * h₀)).hasDerivWithinAt))
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hst := hnn t
      have hstE := hup t ht'
      have hd := hdist t ht'
      generalize sqr (y t) = st at hst hstE hd ⊢
      have e : 2 * (c * st ^ p * (1 - st)) * st - 2 * c * h₀ * 1 =
          2 * c * ((st ^ (p + 1) - s₀ ^ (p + 1)) - (st ^ (p + 2) - s₀ ^ (p + 2))) := by
        rw [hh₀]; ring
      rw [Real.norm_eq_abs, e, abs_mul, abs_mul, abs_two]
      have k1 := abs_pow_sub_pow_le_of_le (p + 1) hst h0 hstE hEs
      have k2 := abs_pow_sub_pow_le_of_le (p + 2) hst h0 hstE hEs
      simp only [Nat.add_sub_cancel, show p + 2 - 1 = p + 1 by omega] at k1 k2
      have hsp : s₀ ^ (p + 1) * (E * s₀) ^ p ≤ E ^ p * s₀ ^ (p + 2) := by
        rw [mul_pow]
        have : s₀ ^ (p + 1) * s₀ ^ p ≤ s₀ ^ (p + 2) := by
          rw [← pow_add]; exact pow_le_pow_of_le_one h0 hs₀1 (by omega)
        nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E) p]
      have hsp' : s₀ ^ (p + 1) * (E * s₀) ^ (p + 1) ≤ E ^ (p + 1) * s₀ ^ (p + 2) := by
        rw [mul_pow]
        have : s₀ ^ (p + 1) * s₀ ^ (p + 1) ≤ s₀ ^ (p + 2) := by
          rw [← pow_add]; exact pow_le_pow_of_le_one h0 hs₀1 (by omega)
        nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E) (p + 1)]
      have hD0 : 0 ≤ D := by positivity
      have k1' : |st ^ (p + 1) - s₀ ^ (p + 1)| ≤ D * (p + 1) * (E ^ p * s₀ ^ (p + 2)) :=
        calc |st ^ (p + 1) - s₀ ^ (p + 1)| ≤ |st - s₀| * ((p + 1 : ℕ) : ℝ) * (E * s₀) ^ p := k1
          _ ≤ D * s₀ ^ (p + 1) * ((p + 1 : ℕ) : ℝ) * (E * s₀) ^ p := by gcongr
          _ = D * (p + 1) * (s₀ ^ (p + 1) * (E * s₀) ^ p) := by push_cast; ring
          _ ≤ D * (p + 1) * (E ^ p * s₀ ^ (p + 2)) := by gcongr
      have k2' : |st ^ (p + 2) - s₀ ^ (p + 2)| ≤ D * (p + 2) * (E ^ (p + 1) * s₀ ^ (p + 2)) :=
        calc |st ^ (p + 2) - s₀ ^ (p + 2)|
            ≤ |st - s₀| * ((p + 2 : ℕ) : ℝ) * (E * s₀) ^ (p + 1) := k2
          _ ≤ D * s₀ ^ (p + 1) * ((p + 2 : ℕ) : ℝ) * (E * s₀) ^ (p + 1) := by gcongr
          _ = D * (p + 2) * (s₀ ^ (p + 1) * (E * s₀) ^ (p + 1)) := by push_cast; ring
          _ ≤ D * (p + 2) * (E ^ (p + 1) * s₀ ^ (p + 2)) := by gcongr
      have : |(st ^ (p + 1) - s₀ ^ (p + 1)) - (st ^ (p + 2) - s₀ ^ (p + 2))| ≤
          D' * s₀ ^ (p + 2) :=
        calc _ ≤ |st ^ (p + 1) - s₀ ^ (p + 1)| + |st ^ (p + 2) - s₀ ^ (p + 2)| := abs_sub _ _
          _ ≤ D * (p + 1) * (E ^ p * s₀ ^ (p + 2)) +
              D * (p + 2) * (E ^ (p + 1) * s₀ ^ (p + 2)) := add_le_add k1' k2'
          _ = D' * s₀ ^ (p + 2) := by rw [hD']; ring
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (2 * Real.pi) ⟨hpi, le_rfl⟩
  simp only [Real.norm_eq_abs, mul_zero, sub_zero] at hmain
  have e : sqr (y (2 * Real.pi)) - s₀ - 4 * Real.pi * c * s₀ ^ (p + 1) =
      (sqr (y (2 * Real.pi)) - 2 * c * h₀ * (2 * Real.pi) - s₀) -
        4 * Real.pi * c * s₀ ^ (p + 2) := by rw [hh₀]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
    abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (pow_nonneg h0 _)]
  nlinarith [hmain, Real.pi_pos]

/-- `|L − 1| ≤ |L² − 1|` for `L ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem abs_sub_one_le {L : ℝ} (hL : 0 ≤ L) :
    |L - 1| ≤ |L ^ 2 - 1| := by
  rw [show L ^ 2 - 1 = (L - 1) * (L + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < L + 1)]
  nlinarith [abs_nonneg (L - 1)]

/-- **The transverse radial law in reciprocal form.** Along a solution of
`ż = ω J z + c s^p (1 − s) z` (`s = |z|²`, `s(0) > 0`), `d/dt s^{−p} = −2pc + 2p (c s)`; so if
`a ≤ c s ≤ b` on `[0, t]`, then
`s(0)^{−p} − 2pc t + 2pa t ≤ s(t)^{−p} ≤ s(0)^{−p} − 2pc t + 2pb t`. -/
@[tmio T, powerlib_foundation] theorem inv_sqr_pow_bounds {c : ℝ} {p : ℕ}
    (hy : IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0))
    (h0 : 0 < sqr (y 0)) {t a b : ℝ} (ht : 0 ≤ t)
    (hab : ∀ σ ∈ Icc 0 t, a ≤ c * sqr (y σ) ∧ c * sqr (y σ) ≤ b) :
    (sqr (y 0) ^ p)⁻¹ - p * (2 * c) * t + p * (2 * a) * t ≤ (sqr (y t) ^ p)⁻¹ ∧
      (sqr (y t) ^ p)⁻¹ ≤ (sqr (y 0) ^ p)⁻¹ - p * (2 * c) * t + p * (2 * b) * t := by
  have hg : Continuous (fun s : ℝ => c * s ^ p * (1 - s)) := by fun_prop
  have hpos : ∀ σ, 0 ≤ σ → 0 < sqr (y σ) := fun σ hσ => sqr_pos hg hy h0 hσ
  have hd : ∀ σ, 0 ≤ σ → HasDerivWithinAt (fun r => (sqr (y r) ^ p)⁻¹)
      (-(p * (2 * c)) + p * (2 * (c * sqr (y σ)))) (Ici 0) σ := by
    intro σ hσ
    have hs0 := hpos σ hσ
    have h := ((hasDerivWithinAt_sqr hy hσ).pow p).inv (pow_ne_zero p hs0.ne')
    convert h using 1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring
  have hcont : ContinuousOn (fun r => (sqr (y r) ^ p)⁻¹) (Icc 0 t) := fun σ hσ =>
    (hd σ hσ.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hint : ∀ σ ∈ interior (Icc 0 t), ∀ e : ℝ,
      HasDerivWithinAt (fun r => (sqr (y r) ^ p)⁻¹ + p * (2 * c) * r - p * (2 * e) * r)
        (p * (2 * (c * sqr (y σ))) - p * (2 * e)) (interior (Icc 0 t)) σ := by
    intro σ hσ e
    rw [interior_Icc] at hσ ⊢
    have h := (((hd σ hσ.1.le).mono
      (Ioo_subset_Icc_self.trans Icc_subset_Ici_self : Ioo 0 t ⊆ Ici 0)).fun_add
      ((hasDerivAt_id' σ).const_mul (p * (2 * c))).hasDerivWithinAt).fun_sub
      ((hasDerivAt_id' σ).const_mul (p * (2 * e))).hasDerivWithinAt
    convert h using 1
    ring
  have hcont' : ∀ e : ℝ, ContinuousOn
      (fun r => (sqr (y r) ^ p)⁻¹ + p * (2 * c) * r - p * (2 * e) * r) (Icc 0 t) := fun e =>
    (hcont.add (by fun_prop)).sub (by fun_prop)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (hcont' a) (hint · · a)
    (fun σ hσ => by
      rw [interior_Icc] at hσ
      have := (hab σ (Ioo_subset_Icc_self hσ)).1
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      nlinarith)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (hcont' b) (hint · · b)
    (fun σ hσ => by
      rw [interior_Icc] at hσ
      have := (hab σ (Ioo_subset_Icc_self hσ)).2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      nlinarith)
  have h1 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h2 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [mul_zero, add_zero, sub_zero] at h1 h2
  constructor <;> linarith

/-- **The exact algebraic rate of the transverse radius, `c < 0`.** Along a solution of
`ż = ω J z + c s^p (1 − s) z` with `0 < s(0) < 1`, `t s(t)^p → 1/(2p|c|)`:
`|z(t)|^{2p} ~ 1/(2p|c| t)` (`s^{−p}` grows with the slope `−2pc(1 − s) → 2p|c|`,
`inv_sqr_pow_bounds`). -/
@[tmio T, powerlib_foundation] theorem tendsto_mul_sqr_pow {c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c < 0)
    (hy : IsIntegralCurveOn y
      (fun _ => planarField (fun _ => ω) (fun s => c * s ^ p * (1 - s))) (Ici 0))
    (h0 : 0 < sqr (y 0)) (h1 : sqr (y 0) < 1) :
    Tendsto (fun t => t * sqr (y t) ^ p) atTop (𝓝 (1 / (p * -(2 * c)))) := by
  set L : ℝ := p * -(2 * c) with hLdef
  have hL : 0 < L := mul_pos (by exact_mod_cast hp) (by linarith)
  have hg : Continuous (fun s : ℝ => c * s ^ p * (1 - s)) := by fun_prop
  have hle := sqr_le_of_nonpos hc.le hy h1
  have hsq := tendsto_sqr_of_neg hc hy h1
  set u : ℝ → ℝ := fun t => (sqr (y t) ^ p)⁻¹ with hu
  have hu0 : ∀ t, 0 ≤ t → 0 < u t := fun t ht => inv_pos.2 (pow_pos (sqr_pos hg hy h0 ht) p)
  -- `u(t) ≤ u(0) + L t`
  have hup : ∀ t, 0 ≤ t → u t ≤ u 0 + L * t := fun t ht => by
    have h := (inv_sqr_pow_bounds hy h0 (a := c * sqr (y 0)) (b := 0) ht fun σ hσ =>
      ⟨mul_le_mul_of_nonpos_left (hle σ hσ.1) hc.le,
        mul_nonpos_of_nonpos_of_nonneg hc.le (sqr_nonneg _)⟩).2
    simp only [hu, hLdef]; linarith
  -- after `T₀`, `u(t) ≥ L (1 − ε) (t − T₀)` when `|z|² < ε` at `T₀`
  have hlow : ∀ ε > 0, ∃ T₀ ≥ 0, ∀ t ≥ T₀, L * (1 - ε) * (t - T₀) ≤ u t := by
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hsq.eventually (gt_mem_nhds hε))
    set T₀ := max T₁ 0
    refine ⟨T₀, le_max_right _ _, fun t ht => ?_⟩
    have hT₀ : 0 ≤ T₀ := le_max_right _ _
    have htail := isIntegralCurveOn_tail hy hT₀
    have hε₀ : sqr (y T₀) < ε := hT₁ T₀ (le_max_left _ _)
    have h1' : sqr (y (0 + T₀)) < 1 := by rw [zero_add]; exact (hle T₀ hT₀).trans_lt h1
    have hle' := sqr_le_of_nonpos hc.le htail h1'
    have h := (inv_sqr_pow_bounds htail (by rw [zero_add]; exact sqr_pos hg hy h0 hT₀)
      (a := c * ε) (b := 0) (t := t - T₀) (by linarith) fun σ hσ =>
        ⟨mul_le_mul_of_nonpos_left ((hle' σ hσ.1).trans (by rw [zero_add]; exact hε₀.le)) hc.le,
          mul_nonpos_of_nonpos_of_nonneg hc.le (sqr_nonneg _)⟩).1
    simp only [zero_add, sub_add_cancel] at h
    have := hu0 T₀ hT₀
    simp only [hu, hLdef] at this ⊢
    nlinarith
  have hut : Tendsto (fun t => u t / t) atTop (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases le_or_gt a' 0 with ha0 | ha0
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact ha0.trans_lt (div_pos (hu0 t ht.le) ht)
      set ε := (L - a') / (2 * L) with hε
      have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
      set m := L * (1 - ε) with hm
      have hm' : m = (L + a') / 2 := by rw [hm, hε]; field_simp; ring
      have hma : a' < m := by rw [hm']; linarith
      obtain ⟨T₀, hT₀, hT⟩ := hlow ε hε0
      filter_upwards [eventually_gt_atTop (max 0 (m * T₀ / (m - a')))] with t ht
      have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
      have ht1 : m * T₀ / (m - a') < t := (le_max_right _ _).trans_lt ht
      rw [div_lt_iff₀ (by linarith)] at ht1
      rw [lt_div_iff₀ ht0]
      have := hT t (by nlinarith)
      nlinarith
    · have h := (tendsto_const_nhds (x := u 0)).div_atTop tendsto_id
      filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < b' - L by linarith)),
        eventually_gt_atTop 0] with t h1 ht
      rw [div_lt_iff₀ ht]
      have h2 := hup t ht.le
      rw [id, div_lt_iff₀ ht] at h1
      linarith
  rw [one_div]
  refine (hut.inv₀ hL.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [hu, inv_div, div_inv_eq_mul]

/-- **The return map of `nsField ω c p`** (`p ≥ 1`). There is `C = C(c, p)` such that every
solution `x` of `nsField ω c p` on `[0, ∞)` with `z₁(0) ≠ 0` and `|w|² < 1`, `w = Z₂(0)`
(`Z = Transform.toComplex`, `μ = e^{2πiω}`), satisfies:
(i) `Z₁(2π) = λ₁ Z₁(0)` with `λ₁ > 0` (the solution is back on the section through `z₁(0)`);
(ii) for `w ≠ 0`, `Z₂(2π) = μ λ w` with `λ > 0`, `|λ − 1 − 2πc |w|^{2p}| ≤ C |w|^{2p+2}`;
(iii) `|Z₂(2π) − μ (w + 2πc |w|^{2p} w)| ≤ C |w|^{2p+3}`. The return map is
`w ↦ μ w + 2πc μ |w|^{2p} w + O(|w|^{2p+3})`: for `p = 1`, `ℓ₁ = Re(μ̄ · 2πc μ) = 2πc`. -/
@[tmio T, powerlib_foundation] theorem nsField_return (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℝ) (x : ℝ → Fin 4 → ℝ),
      IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
      0 < sqr (pr1 (x 0)) → sqr (pr2 (x 0)) < 1 →
      (∃ l₁ : ℝ, 0 < l₁ ∧
        toComplex (pr1 (x (2 * Real.pi))) = l₁ * toComplex (pr1 (x 0))) ∧
      (toComplex (pr2 (x 0)) ≠ 0 → ∃ l : ℝ, 0 < l ∧
        toComplex (pr2 (x (2 * Real.pi))) =
          Complex.exp (2 * Real.pi * ω * Complex.I) * l * toComplex (pr2 (x 0)) ∧
        |l - 1 - 2 * Real.pi * c * ‖toComplex (pr2 (x 0))‖ ^ (2 * p)| ≤
          C * ‖toComplex (pr2 (x 0))‖ ^ (2 * p + 2)) ∧
      ‖toComplex (pr2 (x (2 * Real.pi))) - Complex.exp (2 * Real.pi * ω * Complex.I) *
          (toComplex (pr2 (x 0)) + (2 * Real.pi * c * ‖toComplex (pr2 (x 0))‖ ^ (2 * p) : ℝ) *
            toComplex (pr2 (x 0)))‖ ≤ C * ‖toComplex (pr2 (x 0))‖ ^ (2 * p + 3) := by
  obtain ⟨C₀, hC₀, h2pi⟩ := sqr_two_pi c hp
  set A : ℝ := 4 * Real.pi * |c| + C₀ with hA
  refine ⟨(C₀ + A ^ 2) / 2, by positivity, fun ω x hx h1 h2 => ?_⟩
  obtain ⟨hx1, hx2⟩ := isIntegralCurveOn_pr hx
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hnn : ∀ z, 0 ≤ sqr z := fun z => by unfold sqr; positivity
  have hg2 : Continuous fun s : ℝ => c * s ^ p * (1 - s) := by fun_prop
  have hb := h2pi ω _ hx2 h2
  set w := toComplex (pr2 (x 0)) with hw
  set s₀ := sqr (pr2 (x 0)) with hs₀
  set s₁ := sqr (pr2 (x (2 * Real.pi))) with hs₁
  have hws : ‖w‖ ^ 2 = s₀ := sq_norm_toComplex _
  -- the radial factor
  have hfac : w ≠ 0 → ∃ l : ℝ, 0 < l ∧
      toComplex (pr2 (x (2 * Real.pi))) = Complex.exp (2 * Real.pi * ω * Complex.I) * l * w ∧
      |l - 1 - 2 * Real.pi * c * s₀ ^ p| ≤ (C₀ + A ^ 2) / 2 * s₀ ^ (p + 1) := by
    intro hw0
    have hs0 : 0 < s₀ := by rw [← hws]; positivity
    have hs1 : 0 < s₁ := sqr_pos hg2 hx2 hs0 hpi
    have hZ := toComplex_planar_eq hg2 hx2 hs0 hpi
    set L := Real.sqrt (s₁ / s₀) with hL
    have hL0 : 0 < L := Real.sqrt_pos.mpr (div_pos hs1 hs0)
    have hL2 : L ^ 2 = s₁ / s₀ := Real.sq_sqrt (div_pos hs1 hs0).le
    refine ⟨L, hL0, ?_, ?_⟩
    · rw [hZ]; congr 2; push_cast; ring_nf
    · -- `x = L² − 1`, `|x − 4πc s₀^p| ≤ C₀ s₀^{p+1}`
      have hx : |(L ^ 2 - 1) - 4 * Real.pi * c * s₀ ^ p| ≤ C₀ * s₀ ^ (p + 1) := by
        have e : (L ^ 2 - 1) - 4 * Real.pi * c * s₀ ^ p =
            (s₁ - s₀ - 4 * Real.pi * c * s₀ ^ (p + 1)) / s₀ := by
          rw [hL2]; field_simp; ring
        rw [e, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
        calc _ ≤ C₀ * s₀ ^ (p + 2) := hb
          _ = C₀ * s₀ ^ (p + 1) * s₀ := by ring
      have hs01 : s₀ ≤ 1 := h2.le
      have hpp : s₀ ^ (p + 1) ≤ s₀ ^ p := pow_le_pow_of_le_one hs0.le hs01 (by omega)
      have hp2 : s₀ ^ (2 * p) ≤ s₀ ^ (p + 1) := pow_le_pow_of_le_one hs0.le hs01 (by omega)
      have hxA : |L ^ 2 - 1| ≤ A * s₀ ^ p := by
        have := abs_sub_abs_le_abs_sub (L ^ 2 - 1) (4 * Real.pi * c * s₀ ^ p)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
          abs_of_nonneg (pow_nonneg hs0.le p)] at this
        rw [hA]
        nlinarith [mul_le_mul_of_nonneg_left hpp hC₀]
      have hL1 := (abs_sub_one_le hL0.le).trans hxA
      have hsq : (L - 1) ^ 2 ≤ A ^ 2 * s₀ ^ (p + 1) := by
        have : (L - 1) ^ 2 ≤ (A * s₀ ^ p) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL1 2
        rw [mul_pow, ← pow_mul, mul_comm p 2] at this
        nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg A)]
      have e : L - 1 - 2 * Real.pi * c * s₀ ^ p =
          ((L ^ 2 - 1) - 4 * Real.pi * c * s₀ ^ p) / 2 - (L - 1) ^ 2 / 2 := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_two, abs_div, abs_two, abs_of_nonneg (sq_nonneg (L - 1))]
      linarith
  refine ⟨?_, fun hw0 => ?_, ?_⟩
  · -- (i): the first plane turns by exactly `2π`
    have hg1 : Continuous fun s : ℝ => 1 - s := by fun_prop
    have hs1 : 0 < sqr (pr1 (x (2 * Real.pi))) := sqr_pos hg1 hx1 h1 hpi
    have hZ := toComplex_planar_eq hg1 hx1 h1 hpi
    refine ⟨Real.sqrt (sqr (pr1 (x (2 * Real.pi))) / sqr (pr1 (x 0))),
      Real.sqrt_pos.mpr (div_pos hs1 h1), ?_⟩
    rw [hZ, show ((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I, one_mul]
  · obtain ⟨l, hl, hZ, hle⟩ := hfac hw0
    refine ⟨l, hl, hZ, ?_⟩
    rw [pow_mul, hws, show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul, hws]
    exact hle
  · by_cases hw0 : w = 0
    · have hs0 : s₀ = 0 := by rw [← hws, hw0, norm_zero]; ring
      have hs1 : s₁ = 0 := by
        rw [hs0] at hb; simp at hb; exact hb
      have hZ : toComplex (pr2 (x (2 * Real.pi))) = 0 := by
        rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, sq_norm_toComplex]
        exact hs1
      rw [hZ, hw0]; simp
    · obtain ⟨l, -, hZ, hle⟩ := hfac hw0
      have e : toComplex (pr2 (x (2 * Real.pi))) - Complex.exp (2 * Real.pi * ω * Complex.I) *
          (w + (2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) * w) =
          Complex.exp (2 * Real.pi * ω * Complex.I) *
            ((l - 1 - 2 * Real.pi * c * s₀ ^ p : ℝ) * w) := by
        rw [hZ, pow_mul, hws]; push_cast; ring
      have hμ : ‖Complex.exp (2 * Real.pi * ω * Complex.I)‖ = 1 := by
        rw [show (2 * Real.pi * ω * Complex.I : ℂ) = ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [e, norm_mul, hμ, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, show 2 * p + 3 = 2 * (p + 1) + 1 by ring, pow_succ ‖w‖ (2 * (p + 1)),
        pow_mul, hws]
      have := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
      linarith

end powerlib.Periodic.NeimarkSackerCyclesReturn
