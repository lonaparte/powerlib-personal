import theorem.Map.ExactRate
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # A `C¹` map that misses the rate of its linear part

`theorem/Map/ExactRate.lean` shows that a fixed point with a quadratic Taylor remainder attains the
rate `ρ` of a power-bounded linear part, `‖Fᵏ(ξ) − p‖ ≤ C ρᵏ ‖ξ − p‖`. Its Scope notes that a
remainder that is only `o(‖ξ − p‖)` (`F` of class `C¹`) is in general not enough. This module
proves it on the scalar map, for `0 < ρ < 1`,
`F(x) = ρ x (1 + 1/log(1/|x|))`, `F(0) = 0` (`slowMap`; in Lean `log(1/|x|) = −log x`).

* **Regularity** (`hasDerivAt_slowMap`, `hasDerivAt_slowMap_zero`, `contDiffOn_slowMap`): `F` is
  of class `C¹` on `(−1, 1)`, with `F'(x) = ρ (1 + 1/L + 1/L²)`, `L = log(1/|x|)`, for `x ≠ 0`,
  and `F'(0) = ρ`. The linear part `D = ρ` is power bounded at `ρ` (`|ρᵏ| = ρᵏ`), but the
  remainder `F(x) − ρx = ρx/L` is not `O(x²)` (`not_isBigO_sq_slowMap`); correspondingly
  `F'(x) − ρ = ρ (1/L + 1/L²)` is not `O(|x|)`, so `F'` is not Lipschitz at `0` (not stated
  separately).
* **Every rate above `ρ`** (`rate_slowMap`): for `q > ρ` and `|x| < e^{−ρ/(q − ρ)}` one has
  `ρ (1 + 1/L) < q`, so `|Fᵏ x| ≤ qᵏ |x|` with the constant `1`.
* **Not the rate `ρ`** (`le_abs_iterate_slowMap`, `tendsto_slowMap`, `not_rate_slowMap`): along
  an orbit with `0 < |x| < e^{−ρ/(1 − ρ)}` the moduli `|x_j|` decrease and
  `L_{j+1} = L_j + log(1/ρ) − log(1 + 1/L_j) ≤ L_j + log(1/ρ)`, so `L_j ≤ L_0 + j log(1/ρ)` and
  `|Fᵏ x| = ρᵏ |x| ∏_{j<k} (1 + 1/L_j) ≥ ρᵏ |x| (1 + Σ_{j<k} 1/(L_0 + j log(1/ρ)))`. The sum
  dominates `H_k/(L_0 + log(1/ρ))`, `H_k` the harmonic sum, so `|Fᵏ x|/(ρᵏ |x|) → ∞` for every
  such `x`, and no bound `|Fᵏ x| ≤ C ρᵏ |x|` holds on any interval about `0`.

The theorem `slowMap_counterexample` collects these facts: the quadratic remainder (equivalently,
for maps of class `C¹`, a Lipschitz derivative) in `Map.exists_norm_iterate_le_iff` cannot be
weakened to differentiability with a continuous derivative.

Scope.
* The scalar map on `ℝ` with the absolute value; `0 < ρ < 1`. `F` is defined on all of `ℝ` (it has
  singularities at `x = ±1`, where `log(1/|x|) = 0`); only the interval `(−1, 1)` is used.
* The growth is not quantified beyond divergence (it is of the order `k^{1/log(1/ρ)}`).
* Generic mathematics; no model family.

Source: the open item of `theorem/Map/ExactRate.lean` (Scope: "for `F(x) = ρ x (1 +
1/log(1/|x|))` near `0` the iterates grow like `ρᵏ k^{1/log(1/ρ)}`; this example is not
formalized"); the divergence of the harmonic series (Mathlib
`Real.tendsto_sum_range_one_div_nat_succ_atTop`); Hartman, *Ordinary Differential Equations*,
Ch. IX (linearization at a fixed point needs more than `C¹` for exact rates).

Results.
* `slowMap`, `slowMap_eq`, `slowMap_zero`, `abs_slowMap` — the map and `|F x| = ρ |x| (1 + 1/L)`.
* `hasDerivAt_slowMap`, `hasDerivAt_slowMap_zero`, `contDiffOn_slowMap` — `C¹` on `(−1, 1)`.
* `not_isBigO_sq_slowMap` — the remainder is not quadratic.
* `rate_slowMap` — every rate `q > ρ`.
* `le_abs_iterate_slowMap`, `tendsto_slowMap`, `not_rate_slowMap` — not the rate `ρ`.
* **The theorem** `slowMap_counterexample`.

Corrections.
None: the example announced in the Scope of `theorem/Map/ExactRate.lean`, now proved.
-/

noncomputable section
namespace powerlib.Map.ExactRateCounterexample

open Set Filter Topology
open scoped ContDiff

/-- The map `F(x) = ρ x (1 + 1/log(1/|x|))`; at `x = 0` Lean's conventions give `F 0 = 0`. -/
def slowMap (ρ x : ℝ) : ℝ := ρ * x * (1 + 1 / Real.log (1 / |x|))

/-- `F(x) = ρ x (1 − (log x)⁻¹)`: `log(1/|x|) = −log |x| = −log x`. -/
@[tmio T, powerlib_foundation] theorem slowMap_eq (ρ x : ℝ) :
    slowMap ρ x = ρ * x * (1 - (Real.log x)⁻¹) := by
  have h : Real.log (1 / |x|) = -Real.log x := by rw [one_div, Real.log_inv, Real.log_abs]
  rw [slowMap, h, one_div, inv_neg, sub_eq_add_neg]

@[tmio T, powerlib_foundation] theorem slowMap_zero (ρ : ℝ) : slowMap ρ 0 = 0 := by
  simp [slowMap]

/-- For `0 < |x| < 1`, `L = log(1/|x|) > 0`. -/
@[tmio T, powerlib_foundation] theorem log_one_div_abs_pos {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : |x| < 1) : 0 < Real.log (1 / |x|) := by
  apply Real.log_pos
  rw [lt_one_div (by norm_num) (abs_pos.2 hx0), one_div_one]
  exact hx1

/-- `|F x| = ρ |x| (1 + 1/L)` for `0 < ρ` and `|x| < 1`. -/
@[tmio T, powerlib_foundation] theorem abs_slowMap {ρ x : ℝ} (hρ : 0 < ρ) (hx1 : |x| < 1) :
    |slowMap ρ x| = ρ * |x| * (1 + 1 / Real.log (1 / |x|)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [slowMap]
  have hL := log_one_div_abs_pos hx0 hx1
  have h1 : (0 : ℝ) < 1 + 1 / Real.log (1 / |x|) := by positivity
  rw [slowMap, abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos h1]

/-! ## Regularity -/

/-- The derivative `F'(x) = ρ (1 − (log x)⁻¹ + (log x)⁻²)`; it is `ρ (1 + 1/L + 1/L²)` for
`L = log(1/|x|)`, and `ρ` at `x = 0`. -/
def slowMapDeriv (ρ x : ℝ) : ℝ := ρ * (1 - (Real.log x)⁻¹ + ((Real.log x)⁻¹) ^ 2)

/-- **The derivative off `0`.** For `x ≠ 0`, `|x| ≠ 1`, `F` has the derivative
`ρ (1 − (log x)⁻¹ + (log x)⁻²)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_slowMap (ρ : ℝ) {x : ℝ} (hx0 : x ≠ 0)
    (hL : Real.log x ≠ 0) : HasDerivAt (slowMap ρ) (slowMapDeriv ρ x) x := by
  have hfun : slowMap ρ = fun y => ρ * y * (1 - (Real.log y)⁻¹) := funext (slowMap_eq ρ)
  have hinv : HasDerivAt (fun y => (Real.log y)⁻¹) (-(x⁻¹) / (Real.log x) ^ 2) x :=
    (Real.hasDerivAt_log hx0).inv hL
  have h : HasDerivAt (fun y => ρ * y * (1 - (Real.log y)⁻¹))
      (ρ * 1 * (1 - (Real.log x)⁻¹) + ρ * x * (0 - -(x⁻¹) / (Real.log x) ^ 2)) x :=
    ((hasDerivAt_id' x).const_mul ρ).mul ((hasDerivAt_const x (1 : ℝ)).sub hinv)
  rw [hfun]
  convert h using 1
  rw [slowMapDeriv]
  field_simp
  ring

/-- `(log x)⁻¹ → 0` as `x → 0` (with the value `0` at `0`). -/
@[tmio T, powerlib_foundation] theorem tendsto_inv_log_zero :
    Tendsto (fun x : ℝ => (Real.log x)⁻¹) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot
  have h2 : Tendsto (fun x : ℝ => (Real.log x)⁻¹) (pure 0) (𝓝 0) := by
    rw [tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs
  have := h1.sup h2
  rwa [nhdsNE_sup_pure] at this

/-- **The derivative at `0` is `ρ`.** `F(x) − ρx = −ρ x (log x)⁻¹ = o(x)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_slowMap_zero (ρ : ℝ) :
    HasDerivAt (slowMap ρ) ρ 0 := by
  rw [hasDerivAt_iff_isLittleO, slowMap_zero]
  have he : (fun x : ℝ => slowMap ρ x - 0 - (x - 0) • ρ) =
      fun x => (-ρ * (Real.log x)⁻¹) * x := by
    funext x; rw [slowMap_eq, smul_eq_mul]; ring
  rw [he]
  have h0 : (fun x : ℝ => -ρ * (Real.log x)⁻¹) =o[𝓝 0] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using tendsto_inv_log_zero.const_mul (-ρ)
  have := h0.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ => x) (𝓝 0))
  simpa using this

/-- **`F` is of class `C¹` on `(−1, 1)`.** -/
@[tmio T, powerlib_foundation] theorem contDiffOn_slowMap (ρ : ℝ) :
    ContDiffOn ℝ 1 (slowMap ρ) (Ioo (-1) 1) := by
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (slowMap ρ) (slowMapDeriv ρ x) x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [slowMapDeriv] using hasDerivAt_slowMap_zero ρ
    · refine hasDerivAt_slowMap ρ hx0 ?_
      rw [← Real.log_abs]
      exact (Real.log_neg (abs_pos.2 hx0) (abs_lt.2 hx)).ne
  have hcont : ContinuousOn (slowMapDeriv ρ) (Ioo (-1) 1) := by
    intro x hx
    have hinv : ContinuousAt (fun y : ℝ => (Real.log y)⁻¹) x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa [ContinuousAt] using tendsto_inv_log_zero
      · refine (Real.continuousAt_log hx0).inv₀ ?_
        rw [← Real.log_abs]
        exact (Real.log_neg (abs_pos.2 hx0) (abs_lt.2 hx)).ne
    exact (continuousAt_const.mul ((continuousAt_const.sub hinv).add
      (hinv.pow 2))).continuousWithinAt
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr fun x hx => (hderiv x hx).deriv

/-- **The remainder is not quadratic.** No `c`, `r > 0` satisfy `|F x − ρ x| ≤ c x²` for
`|x| ≤ r` (for `ρ ≠ 0`): `|F x − ρ x| = |ρ| |x|/L` and `|x| L → 0`. -/
@[tmio T, powerlib_foundation] theorem not_isBigO_sq_slowMap {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ c r : ℝ, 0 < r ∧ ∀ x, |x| ≤ r → |slowMap ρ x - ρ * x| ≤ c * x ^ 2 := by
  rintro ⟨c, r, hr, h⟩
  have hml : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_mul_log.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), |x * Real.log x| < |ρ| / (|c| + 1) ∧ x < min r 1 := by
    refine ((hml.abs).eventually (gt_mem_nhds ?_)).and ?_
    · simpa using div_pos (abs_pos.2 hρ) (by positivity : (0 : ℝ) < |c| + 1)
    · exact nhdsWithin_le_nhds (gt_mem_nhds (lt_min hr one_pos))
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hx0' : (0 : ℝ) < x := hx0
  have hxr : x < r := hx2.trans_le (min_le_left _ _)
  have hx1' : x < 1 := hx2.trans_le (min_le_right _ _)
  have hlog : Real.log x < 0 := Real.log_neg hx0' hx1'
  have hb := h x (by rw [abs_of_pos hx0']; exact hxr.le)
  have he : slowMap ρ x - ρ * x = -(ρ * x * (Real.log x)⁻¹) := by rw [slowMap_eq]; ring
  rw [he, abs_neg, abs_mul, abs_mul, abs_of_pos hx0', abs_inv] at hb
  -- `|ρ| x / |log x| ≤ c x²` gives `|ρ| ≤ c x |log x| < |ρ|`
  have hl0 : 0 < |Real.log x| := abs_pos.2 hlog.ne
  have h1 : |ρ| ≤ c * x * |Real.log x| := by
    have := mul_le_mul_of_nonneg_right hb hl0.le
    rw [mul_assoc, inv_mul_cancel₀ hl0.ne', mul_one] at this
    have h2 : |ρ| * x ≤ c * x ^ 2 * |Real.log x| := this
    have h3 : |ρ| * x ≤ (c * x * |Real.log x|) * x := by nlinarith
    exact le_of_mul_le_mul_right h3 hx0'
  have h4 : c * x * |Real.log x| ≤ |c| * |x * Real.log x| := by
    rw [abs_mul, abs_of_pos hx0', mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h5 : |c| * |x * Real.log x| ≤ |c| * (|ρ| / (|c| + 1)) :=
    mul_le_mul_of_nonneg_left hx1.le (abs_nonneg c)
  have h6 : |c| * (|ρ| / (|c| + 1)) < |ρ| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_pos.2 hρ]
  linarith

/-! ## Every rate above `ρ` -/

/-- One step at a rate `q > ρ`: for `|x| < e^{−ρ/(q − ρ)}`, `|F x| ≤ q |x|`. -/
@[tmio T, powerlib_foundation] theorem abs_slowMap_le {ρ q x : ℝ} (hρ : 0 < ρ) (hq : ρ < q)
    (hx : |x| < Real.exp (-(ρ / (q - ρ)))) : |slowMap ρ x| ≤ q * |x| := by
  have hqρ : 0 < q - ρ := sub_pos.2 hq
  have hx1 : |x| < 1 := hx.trans (Real.exp_lt_one_iff.2 (by
    have : 0 < ρ / (q - ρ) := div_pos hρ hqρ
    linarith))
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [slowMap]
  rw [abs_slowMap hρ hx1]
  have hL : ρ / (q - ρ) < Real.log (1 / |x|) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log (abs_pos.2 hx0) hx
    rw [Real.log_exp] at this
    linarith
  have hL0 : 0 < Real.log (1 / |x|) := (div_pos hρ hqρ).trans hL
  have h1 : ρ * (1 / Real.log (1 / |x|)) ≤ q - ρ := by
    rw [mul_one_div, div_le_iff₀ hL0]
    rw [div_lt_iff₀ hqρ] at hL
    linarith
  have h2 : ρ * (1 + 1 / Real.log (1 / |x|)) ≤ q := by nlinarith
  calc ρ * |x| * (1 + 1 / Real.log (1 / |x|)) = (ρ * (1 + 1 / Real.log (1 / |x|))) * |x| := by
        ring
    _ ≤ q * |x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg x)

/-- **Every rate above `ρ`.** For every `q > ρ` there is `δ > 0` with `|Fᵏ x| ≤ qᵏ |x|` for all
`k` and `|x| < δ`. -/
@[tmio T, powerlib_foundation] theorem rate_slowMap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {q : ℝ}
    (hq : ρ < q) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| < δ → ∀ k : ℕ,
      |(slowMap ρ)^[k] x| ≤ q ^ k * |x| := by
  set q₁ := min q 1 with hq₁
  have hρq₁ : ρ < q₁ := lt_min hq hρ1
  have hq₁0 : 0 ≤ q₁ := hρ0.le.trans hρq₁.le
  have hq₁1 : q₁ ≤ 1 := min_le_right _ _
  refine ⟨Real.exp (-(ρ / (q₁ - ρ))), Real.exp_pos _, fun x hx k => ?_⟩
  have key : ∀ k : ℕ, |(slowMap ρ)^[k] x| ≤ q₁ ^ k * |x| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hin : |(slowMap ρ)^[k] x| < Real.exp (-(ρ / (q₁ - ρ))) :=
        (ih.trans (mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hq₁0 hq₁1))).trans_lt hx
      calc |slowMap ρ ((slowMap ρ)^[k] x)| ≤ q₁ * |(slowMap ρ)^[k] x| :=
            abs_slowMap_le hρ0 hρq₁ hin
        _ ≤ q₁ * (q₁ ^ k * |x|) := mul_le_mul_of_nonneg_left ih hq₁0
        _ = q₁ ^ (k + 1) * |x| := by ring
  refine (key k).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg x))
  exact pow_le_pow_left₀ hq₁0 (min_le_left _ _) k

/-! ## Not the rate `ρ` -/

/-- **The lower bound along an orbit.** For `0 < |x| < e^{−ρ/(1 − ρ)}`, with
`L₀ = log(1/|x|)` and `a = log(1/ρ)`, every iterate satisfies
`|Fᵏ x| ≥ ρᵏ |x| (1 + Σ_{j<k} 1/(L₀ + j a))`. -/
@[tmio T, powerlib_foundation] theorem le_abs_iterate_slowMap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.exp (-(ρ / (1 - ρ)))) (k : ℕ) :
    ρ ^ k * |x| * (1 + ∑ j ∈ Finset.range k,
      1 / (Real.log (1 / |x|) + j * Real.log (1 / ρ))) ≤ |(slowMap ρ)^[k] x| := by
  set L₀ := Real.log (1 / |x|) with hL₀
  set a := Real.log (1 / ρ) with ha
  have ha0 : 0 < a := by
    rw [ha]; exact Real.log_pos (by rw [lt_one_div one_pos hρ0, one_div_one]; exact hρ1)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hx1 : |x| < 1 := hx.trans (Real.exp_lt_one_iff.2 (by
    have : 0 < ρ / (1 - ρ) := div_pos hρ0 h1ρ
    linarith))
  have hL₀ρ : ρ / (1 - ρ) < L₀ := by
    rw [hL₀, one_div, Real.log_inv]
    have := Real.log_lt_log (abs_pos.2 hx0) hx
    rw [Real.log_exp] at this
    linarith
  have hL₀0 : 0 < L₀ := (div_pos hρ0 h1ρ).trans hL₀ρ
  -- one step from a point `y` with `0 < |y| ≤ |x|`
  have hstep : ∀ y : ℝ, y ≠ 0 → |y| ≤ |x| →
      L₀ ≤ Real.log (1 / |y|) ∧ |slowMap ρ y| = ρ * |y| * (1 + 1 / Real.log (1 / |y|)) ∧
      slowMap ρ y ≠ 0 ∧ |slowMap ρ y| ≤ |y| ∧
      Real.log (1 / |slowMap ρ y|) ≤ Real.log (1 / |y|) + a := by
    intro y hy0 hyx
    have hy1 : |y| < 1 := hyx.trans_lt hx1
    have hLy : L₀ ≤ Real.log (1 / |y|) := by
      rw [hL₀]
      exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le (abs_pos.2 hy0) hyx)
    have hLy0 : 0 < Real.log (1 / |y|) := hL₀0.trans_le hLy
    have habs := abs_slowMap hρ0 hy1
    have hpos : 0 < |slowMap ρ y| := by rw [habs]; have := abs_pos.2 hy0; positivity
    refine ⟨hLy, habs, abs_pos.1 hpos, ?_, ?_⟩
    · rw [habs]
      have h1 : 1 / Real.log (1 / |y|) ≤ 1 / L₀ := one_div_le_one_div_of_le hL₀0 hLy
      have h2 : ρ * (1 + 1 / L₀) ≤ 1 := by
        rw [div_lt_iff₀ h1ρ] at hL₀ρ
        rw [mul_add, mul_one, mul_one_div, add_comm, ← le_sub_iff_add_le,
          div_le_iff₀ hL₀0]
        linarith
      have h3 : ρ * (1 + 1 / Real.log (1 / |y|)) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) hρ0.le) h2
      calc ρ * |y| * (1 + 1 / Real.log (1 / |y|)) = (ρ * (1 + 1 / Real.log (1 / |y|))) * |y| := by
            ring
        _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right h3 (abs_nonneg y)
        _ = |y| := one_mul _
    · have hlog1 : ∀ z : ℝ, Real.log (1 / z) = -Real.log z := fun z => by
        rw [one_div, Real.log_inv]
      have hc : (0 : ℝ) < 1 + 1 / Real.log (1 / |y|) := by positivity
      have hnn : 0 ≤ Real.log (1 + 1 / Real.log (1 / |y|)) :=
        Real.log_nonneg (by have : 0 < 1 / Real.log (1 / |y|) := by positivity
                            linarith)
      rw [hlog1 |slowMap ρ y|, habs, Real.log_mul (by positivity) hc.ne',
        Real.log_mul hρ0.ne' (abs_pos.2 hy0).ne', ha, hlog1 ρ]
      rw [hlog1 |y|] at hnn ⊢
      linarith
  -- the invariant along the orbit
  have hinv : ∀ k : ℕ, (slowMap ρ)^[k] x ≠ 0 ∧ |(slowMap ρ)^[k] x| ≤ |x| ∧
      Real.log (1 / |(slowMap ρ)^[k] x|) ≤ L₀ + k * a ∧
      ρ ^ k * |x| * (1 + ∑ j ∈ Finset.range k, 1 / (L₀ + j * a)) ≤ |(slowMap ρ)^[k] x| := by
    intro k
    induction k with
    | zero => exact ⟨hx0, le_rfl, by rw [Nat.cast_zero, zero_mul, add_zero]; rfl, by simp⟩
    | succ k ih =>
      obtain ⟨hk0, hkx, hkL, hkb⟩ := ih
      obtain ⟨hLy, habs, hne, hle, hlog⟩ := hstep _ hk0 hkx
      rw [Function.iterate_succ_apply']
      refine ⟨hne, hle.trans hkx, ?_, ?_⟩
      · push_cast; linarith
      · set S := ∑ j ∈ Finset.range k, 1 / (L₀ + j * a) with hS
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
        rw [Finset.sum_range_succ, habs]
        have hLk0 : 0 < Real.log (1 / |(slowMap ρ)^[k] x|) := hL₀0.trans_le hLy
        have hu : 1 / (L₀ + k * a) ≤ 1 / Real.log (1 / |(slowMap ρ)^[k] x|) :=
          one_div_le_one_div_of_le hLk0 hkL
        have hu0 : 0 ≤ 1 / (L₀ + k * a) := by positivity
        have hρx : 0 ≤ ρ ^ k * |x| := by positivity
        calc ρ ^ (k + 1) * |x| * (1 + (S + 1 / (L₀ + k * a)))
            ≤ ρ * (ρ ^ k * |x| * (1 + S)) * (1 + 1 / (L₀ + k * a)) := by
              rw [pow_succ]; nlinarith [mul_nonneg hρx (mul_nonneg hS0 hu0), hρ0.le]
          _ ≤ ρ * |(slowMap ρ)^[k] x| * (1 + 1 / Real.log (1 / |(slowMap ρ)^[k] x|)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hkb hρ0.le) (by linarith)
                (by positivity) (by positivity)
  exact (hinv k).2.2.2

/-- **The ratio to the linear rate diverges.** For `0 < |x| < e^{−ρ/(1 − ρ)}`,
`|Fᵏ x|/(ρᵏ |x|) → ∞` as `k → ∞`. -/
@[tmio T, powerlib_foundation] theorem tendsto_slowMap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.exp (-(ρ / (1 - ρ)))) :
    Tendsto (fun k : ℕ => |(slowMap ρ)^[k] x| / (ρ ^ k * |x|)) atTop atTop := by
  set L₀ := Real.log (1 / |x|) with hL₀
  set a := Real.log (1 / ρ) with ha
  have ha0 : 0 < a := by
    rw [ha]; exact Real.log_pos (by rw [lt_one_div one_pos hρ0, one_div_one]; exact hρ1)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hL₀0 : 0 < L₀ := by
    have hx1 : |x| < 1 := hx.trans (Real.exp_lt_one_iff.2 (by
      have : 0 < ρ / (1 - ρ) := div_pos hρ0 h1ρ
      linarith))
    exact log_one_div_abs_pos hx0 hx1
  -- the harmonic lower bound
  have hH : Tendsto (fun k : ℕ => 1 + (1 / (L₀ + a)) *
      ∑ j ∈ Finset.range k, (1 / (j + 1) : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono (fun k => ?_) hH
  have hpos : 0 < ρ ^ k * |x| := by have := abs_pos.2 hx0; positivity
  rw [le_div_iff₀ hpos]
  refine le_trans ?_ (le_abs_iterate_slowMap hρ0 hρ1 hx0 hx k)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hpos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [mul_one_div, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith

/-- **Not the rate `ρ`.** There are no `δ > 0`, `C` with `|Fᵏ x| ≤ C ρᵏ |x|` for all `k` and all
`|x| < δ`. -/
@[tmio T, powerlib_foundation] theorem not_rate_slowMap {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x, |x| < δ → ∀ k : ℕ,
      |(slowMap ρ)^[k] x| ≤ C * ρ ^ k * |x| := by
  rintro ⟨δ, C, hδ, h⟩
  set x := min δ (Real.exp (-(ρ / (1 - ρ)))) / 2 with hxd
  have hm : 0 < min δ (Real.exp (-(ρ / (1 - ρ)))) := lt_min hδ (Real.exp_pos _)
  have hx0 : 0 < x := by positivity
  have hxa : |x| = x := abs_of_pos hx0
  have hxδ : |x| < δ := by rw [hxa]; linarith [min_le_left δ (Real.exp (-(ρ / (1 - ρ))))]
  have hxe : |x| < Real.exp (-(ρ / (1 - ρ))) := by
    rw [hxa]; linarith [min_le_right δ (Real.exp (-(ρ / (1 - ρ))))]
  obtain ⟨k, hk⟩ := ((tendsto_slowMap hρ0 hρ1 hx0.ne' hxe).eventually_gt_atTop C).exists
  have hpos : 0 < ρ ^ k * |x| := by positivity
  rw [lt_div_iff₀ hpos] at hk
  have := h x hxδ k
  linarith [mul_assoc C (ρ ^ k) |x|]

/-- **A `C¹` map that misses the rate of its linear part.** For `0 < ρ < 1` the map
`F(x) = ρ x (1 + 1/log(1/|x|))` fixes `0`, has the derivative `ρ` there and is of class `C¹` on
`(−1, 1)`; its remainder is not `O(x²)`; its iterates converge at every rate `q > ρ`,
`|Fᵏ x| ≤ qᵏ |x|` near `0`, but not at the rate `ρ` of its (power-bounded) linear part. -/
@[tmio T, powerlib_foundation] theorem slowMap_counterexample {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    slowMap ρ 0 = 0 ∧ HasDerivAt (slowMap ρ) ρ 0 ∧ ContDiffOn ℝ 1 (slowMap ρ) (Ioo (-1) 1) ∧
      (¬ ∃ c r : ℝ, 0 < r ∧ ∀ x, |x| ≤ r → |slowMap ρ x - ρ * x| ≤ c * x ^ 2) ∧
      (∀ q, ρ < q → ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| < δ → ∀ k : ℕ,
        |(slowMap ρ)^[k] x| ≤ q ^ k * |x|) ∧
      ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x, |x| < δ → ∀ k : ℕ,
        |(slowMap ρ)^[k] x| ≤ C * ρ ^ k * |x| :=
  ⟨slowMap_zero ρ, hasDerivAt_slowMap_zero ρ, contDiffOn_slowMap ρ,
    not_isBigO_sq_slowMap hρ0.ne', fun _ hq => rate_slowMap hρ0 hρ1 hq, not_rate_slowMap hρ0 hρ1⟩

end powerlib.Map.ExactRateCounterexample
