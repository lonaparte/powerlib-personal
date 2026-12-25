import theorem.Map.StrongResonanceFastCurveSlope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Strong resonance `1:4` on the band `|d| = |c₁|`: the fast curve is `C¹`

`theorem/Map/StrongResonanceFastCurve.lean` (`resonance14_fast_curve`) shows that near `0` the set
`𝓕` of starts with fast orbits meets each segment `r ζ (1 + iτ)`, `|τ| ≤ 1`, across a fast
half-ray `ℝ₊ ζ` (`η ζ⁴ = 1`, `η = μ² c̄₁/d`) exactly at `τ = φ r`, with `φ` Lipschitz on
`(0, r₁)`; `theorem/Map/StrongResonanceFastCurveSlope.lean` gives the slope of `φ` at `0` under a
second-order expansion of `U`. This module proves the `C¹` regularity of `φ`.

* **`C¹` on `(0, r₁)`** (**`resonance14_fast_curve_contDiff`**, first part): if in addition `F`
  and `U` are `C¹` on a ball around `0`, `φ` is `C¹` on `(0, r₁)`. This is the `C¹` section
  theorem of invariant-manifold theory, by a cone field for the derivative cocycle. In the frame
  `zₙ(y) = ξ (μ̄ⁿ U(Fⁿ y))²` (`frameZ`, `ξ = ζ⁻²`) with `xₙ = Re zₙ(y)`, the cocycle
  `Tₙ = Dzₙ(y)` at a point `y` of `𝓕` satisfies the limits of the one-step bounds of
  `pair_step` (`frame_setup`): `|Im Tₙ₊₁u − Im Tₙu| ≤ C₂ xₙ² |Tₙu|₁` and
  `|Re Tₙ₊₁u| ≤ (1 − 7a xₙ)|Re Tₙu| + c₁ xₙ |Im Tₙu|`, with `xₙ₊₁ ≤ xₙ − 2a xₙ²`. A direction `h`
  in all the cones `|Im Tₙh| ≤ C xₙ |Tₙh|₁` is unique up to scale (`cocycle_parallel`): in the
  cones `Re Tₙh` does not grow and `Im Tₙh = O(xₙ)` (`cone_bound`), while a vector with
  `Re T₀u = 0` keeps `|Im Tₙu| ≥ |Im T₀u| / 2` because `∑ xₙ² < ∞` (`no_decay`); so
  `Re T₀h · Im T₀h' = Im T₀h · Re T₀h'`, and `T₀` is injective. For the curve
  `P r = r ζ (1 + iφ r)` and `g r = r φ r` (`3`-Lipschitz), every cluster value `σ` of the
  secant slopes of `g` at `r` makes `ζ (1 + iσ)` a limit of secant directions of the curve; the
  second-order separation of fast orbits (`pair_lin`, from every time `n`) puts these directions
  in all the cones, so the cluster value is unique and `g` is differentiable; the cone condition
  is closed in the point and the direction (the `zₙ` are `C¹`), so `g'` is continuous
  (`curve_c1`), and `φ = g / r` is `C¹`.
* **`φ'` at `0⁺` and `C¹` up to `0`** (second part): if moreover `x ↦ D(U − cplx)(x)` is
  differentiable at `0` with derivative `B` (`U` twice differentiable at `0`), then
  `φ' r → −½ Im(ζ̄ B(ζ, ζ))` as `r → 0⁺` and `φ`, with `φ 0 = 0`, is `C¹` on `[0, r₁)`. Proof:
  `U − cplx = ½ B(x, x) + o(‖x‖²)` (`taylor2_at`: the mean value inequality along rays), so the
  slope theorem `resonance14_fast_curve_slope` for `½ B` gives `φ r / r → −½ Im(ζ̄ B(ζ, ζ))`; the
  cone at time `0` for the tangent `ζ (1 + iσ)`, `σ = g' r`, reads
  `Im(ξ U(P r) DU(P r)(ζ (1 + iσ))) = O(r³)`, and the expansions of `U` and `DU` at `0` turn it
  into `r (φ + σ) + (3/2) r² Im(ζ̄ B(ζ, ζ)) = o(r²)` (`slope_alg`), so
  `φ' = (σ − φ)/r → −½ Im(ζ̄ B(ζ, ζ))`.
* **Under the jet hypotheses** (**`resonance14_fast_curve_contDiff_of_jet`**): with `U − cplx`
  of class `C²`, `U ∘ F − nf14 ∘ U` of class `C⁶` (`lipschitz_of_jet`) and `F` continuous, all
  the above hypotheses hold, so `φ` is `C¹` on `[0, r₁)`, `φ'(0) = −½ Im(ζ̄ D²(U − cplx)(0)(ζ, ζ))`.

Scope.
* The setting of `resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`, `F`, `U`
  continuous, the two Lipschitz hypotheses on the remainders) plus exactly one extra
  smoothness hypothesis for `C¹` on `(0, r₁)`: `F` and `U` of class `C¹` on some ball around
  `0`. Some extra hypothesis is needed: `resonance14_fast_curve_not_differentiable` satisfies
  all hypotheses of `resonance14_fast_curve` (`U` Lipschitz, not `C¹`) with
  `φ r = −r |sin log r|`, not differentiable on any `(0, r₂)`. Under the `C²`/`C⁶` hypotheses of
  `StrongResonanceFastCurve.lipschitz_of_jet` (and `F` continuous) both extra hypotheses hold
  (`resonance14_fast_curve_contDiff_of_jet`): `U` is `C²`, and `F` is `C²` near `0` by the
  inverse function theorem (`F = U⁻¹ ∘ (U ∘ F)` near `0`, `U ∘ F = nf14 ∘ U + R` of class `C²`,
  `DU(0) = cplx` invertible).
* For `C¹` up to `0` the extra hypothesis is that `D(U − cplx)` is differentiable at `0` (it
  holds when `U − cplx` is `C²`, e.g. under `lipschitz_of_jet`, with `B = D²(U − cplx)(0)`). It
  is needed: in `resonance14_fast_curve_no_slope` (`F`, `U` of class `C¹`, remainder `0`, all
  hypotheses of the first part hold) `φ r = −r sin log r` is `C¹` on `(0, ε)` but `φ'` has no
  limit at `0⁺`, so `φ` has no `C¹` extension to `[0, ε)`.
* `Cⁿ` regularity in the rectified class: `theorem/Map/StrongResonanceFastCurveHigher.lean`;
  `C²` up to `0` for a general remainder (`F` of class `C⁶`):
  `theorem/Map/StrongResonanceFastCurveGeneralC2.lean`; `Cᴺ` (`F` of class `C^{N+4}`) and `C^∞`
  on a fixed `[0, r₀)` for a general remainder:
  `theorem/Map/StrongResonanceFastCurveGeneralSmooth.lean`,
  `theorem/Map/StrongResonanceFastCurveGeneralSmoothInterval.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: wave-16 brief J2, items 1 (`C¹` on `(0, r₁)` by the derivative cocycle) and 2 (the
limit of `φ'` at `0⁺` and the `C¹` extension); the open items in the Scope texts of
`theorem/Map/StrongResonanceFastCurve.lean` and `theorem/Map/StrongResonanceFastCurveSlope.lean`;
Hirsch, Pugh and Shub, *Invariant Manifolds*, Lecture Notes in Math. 583 (1977), the `Cʳ`
section theorem; Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5.4.

Results.
* `sum_sq_le`, `le_x0`, `cone_bound`, `no_decay`, `cocycle_parallel` — a cocycle with the
  two step bounds has at most one cone direction (private).
* `frameZ` — the coordinate `zₙ(y) = ξ (μ̄ⁿ U(Fⁿ y))²` (definition).
* `frame_setup` — the frame along fast orbits: decay of `xₙ`, the step bounds of the cocycle,
  the cones of fast pairs, `T₀` injective (private).
* `curve_c1` — a curve through the fast set with these data is `C¹`; the tangent is in the
  cone at time `0` (private).
* `taylor2_at` — `f = ½ B(x, x) + o(‖x‖²)` when `f 0 = 0`, `Df(0) = 0`, `Df` differentiable at
  `0` with derivative `B` (private).
* `slope_alg` — the cone at time `0` and the expansions at `0` give `(σ − φ)/r → −½ Im(ζ̄ q)`
  (private).
* **`resonance14_fast_curve_contDiff`** — `φ` is `C¹` on `(0, r₁)`; with `D(U − cplx)`
  differentiable at `0`, `φ' r → −½ Im(ζ̄ B(ζ, ζ))` and `φ` is `C¹` on `[0, r₁)`.
* **`resonance14_fast_curve_contDiff_of_jet`** — under the `C²`/`C⁶` hypotheses of
  `lipschitz_of_jet` and `F` continuous: `φ` is `C¹` on `[0, r₁)` and
  `φ' r → −½ Im(ζ̄ D²(U − cplx)(0)(ζ, ζ))`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurve.lean` and
`theorem/Map/StrongResonanceFastCurveSlope.lean` (their Scope texts now point here).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics

namespace powerlib.Map.StrongResonanceFastCurveSmooth

open Filter Topology ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve
  StrongResonanceFastCurveSlope

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Along `x (n + 1) ≤ x n − 2 a (x n)²`: `2 a ∑_{k < N} (x k)² ≤ x 0 − x N`. -/
@[tmio T, powerlib_foundation] private theorem sum_sq_le {x : ℕ → ℝ} {a : ℝ}
    (hx : ∀ n, x (n + 1) ≤ x n - 2 * a * x n ^ 2) (N : ℕ) :
    2 * a * ∑ k ∈ Finset.range N, x k ^ 2 ≤ x 0 - x N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [hx N]

@[tmio T, powerlib_foundation] private theorem le_x0 {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : ∀ n, x (n + 1) ≤ x n - 2 * a * x n ^ 2)
    (n : ℕ) : x n ≤ x 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => nlinarith [hx n, sq_nonneg (x n)]

/-- The cone along the derivative cocycle keeps the radial part bounded. -/
@[tmio T, powerlib_foundation] private theorem cone_bound {X Y x : ℕ → ℝ} {a c₁ C : ℝ}
    (ha : 0 < a) (hc₁ : 0 ≤ c₁) (hC : 0 ≤ C)
    (hx0 : ∀ n, 0 ≤ x n) (hx : ∀ n, x (n + 1) ≤ x n - 2 * a * x n ^ 2)
    (hs1 : C * x 0 ≤ 1 / 2) (hs2 : 2 * c₁ * C * x 0 ≤ 7 * a)
    (hstep : ∀ n, |X (n + 1)| ≤ (1 - 7 * a * x n) * |X n| + c₁ * x n * |Y n|)
    (hcone : ∀ n, |Y n| ≤ C * x n * (|X n| + |Y n|)) :
    ∀ n, |X n| ≤ |X 0| ∧ |Y n| ≤ 2 * C * x n * |X 0| := by
  have hdec := le_x0 ha hx
  have hY : ∀ n, |Y n| ≤ 2 * C * x n * |X n| := by
    intro n
    have h1 : C * x n ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hdec n) hC).trans hs1
    have h2 := hcone n
    have h3 : 0 ≤ C * x n := mul_nonneg hC (hx0 n)
    nlinarith [abs_nonneg (X n), abs_nonneg (Y n)]
  have hX : ∀ n, |X n| ≤ |X 0| := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h1 := hstep n
      have h2 : c₁ * x n * |Y n| ≤ c₁ * x n * (2 * C * x n * |X n|) :=
        mul_le_mul_of_nonneg_left (hY n) (mul_nonneg hc₁ (hx0 n))
      have h3 : 2 * c₁ * C * x n ≤ 7 * a :=
        (mul_le_mul_of_nonneg_left (hdec n) (by positivity)).trans hs2
      have h4 : (2 * c₁ * C * x n) * (x n * |X n|) ≤ 7 * a * (x n * |X n|) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg (hx0 n) (abs_nonneg _))
      nlinarith [abs_nonneg (X n)]
  exact fun n => ⟨hX n, (hY n).trans (mul_le_mul_of_nonneg_left (hX n) (by
    have := hx0 n; positivity))⟩

/-- A vector with no radial part keeps its transversal part: `|Y 0| ≤ 2 |Y n|`. -/
@[tmio T, powerlib_foundation] private theorem no_decay {X Y x : ℕ → ℝ} {a c₁ C₂ : ℝ}
    (ha : 0 < a) (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hx0 : ∀ n, 0 ≤ x n) (hx : ∀ n, x (n + 1) ≤ x n - 2 * a * x n ^ 2)
    (hs1 : 7 * a * x 0 ≤ 1) (hs2 : (1 + c₁ / (7 * a)) * C₂ * x 0 ≤ a / 2)
    (hstepI : ∀ n, |Y (n + 1) - Y n| ≤ C₂ * x n ^ 2 * (|X n| + |Y n|))
    (hstepR : ∀ n, |X (n + 1)| ≤ (1 - 7 * a * x n) * |X n| + c₁ * x n * |Y n|)
    (hX0 : X 0 = 0) : ∀ n, |Y 0| ≤ 2 * |Y n| := by
  have hdec := le_x0 ha hx
  set c := c₁ / (7 * a) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcc : c₁ = 7 * a * c := by rw [hc]; field_simp
  set m := |Y 0| with hm
  have hm0 : 0 ≤ m := abs_nonneg _
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, x k ^ 2 with hS
  have hSb : ∀ n, 2 * a * S n ≤ x 0 := fun n => by
    have := sum_sq_le hx n; linarith [hx0 n]
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hkey : ∀ n, 2 * (1 + c) * C₂ * m * S n ≤ m / 2 := by
    intro n
    have h1 : (1 + c) * C₂ * (2 * a * S n) ≤ (1 + c) * C₂ * x 0 :=
      mul_le_mul_of_nonneg_left (hSb n) (by positivity)
    have h2 : (1 + c) * C₂ * S n ≤ 1 / 4 := by
      have : a * ((1 + c) * C₂ * S n) ≤ a * (1 / 4) := by nlinarith
      exact le_of_mul_le_mul_left this ha
    have : m * ((1 + c) * C₂ * S n) ≤ m * (1 / 4) := mul_le_mul_of_nonneg_left h2 hm0
    nlinarith
  have hind : ∀ n, |X n| ≤ 2 * c * m ∧ |Y n - Y 0| ≤ 2 * (1 + c) * C₂ * m * S n := by
    intro n
    induction n with
    | zero => simp [hX0, hS]; positivity
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hYn : |Y n| ≤ 2 * m := by
        have := abs_sub_abs_le_abs_sub (Y n) (Y 0)
        linarith [hkey n]
      have hxn : 7 * a * x n ≤ 1 := (mul_le_mul_of_nonneg_left (hdec n) (by positivity)).trans hs1
      refine ⟨?_, ?_⟩
      · have h1 := hstepR n
        have h2 : (1 - 7 * a * x n) * |X n| ≤ (1 - 7 * a * x n) * (2 * c * m) :=
          mul_le_mul_of_nonneg_left ih1 (by linarith)
        have h3 : c₁ * x n * |Y n| ≤ c₁ * x n * (2 * m) :=
          mul_le_mul_of_nonneg_left hYn (mul_nonneg hc₁ (hx0 n))
        rw [hcc] at h1 h3
        nlinarith
      · have h1 := hstepI n
        have h2 : C₂ * x n ^ 2 * (|X n| + |Y n|) ≤ C₂ * x n ^ 2 * (2 * c * m + 2 * m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : |Y (n + 1) - Y 0| ≤ |Y (n + 1) - Y n| + |Y n - Y 0| := by
          have := abs_add_le (Y (n + 1) - Y n) (Y n - Y 0)
          rwa [sub_add_sub_cancel] at this
        have e : S (n + 1) = S n + x n ^ 2 := by simp [hS, Finset.sum_range_succ]
        rw [e]
        nlinarith
  intro n
  have h1 := (hind n).2
  have h2 := abs_sub_abs_le_abs_sub (Y 0) (Y n)
  rw [abs_sub_comm] at h2
  linarith [hkey n]

/-- **Two directions in the cone along the cocycle are parallel.** -/
@[tmio T, powerlib_foundation] private theorem cocycle_parallel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {T : ℕ → E →L[ℝ] ℂ} {x : ℕ → ℝ} {a c₁ C₂ C : ℝ} (ha : 0 < a) (hc₁ : 0 ≤ c₁)
    (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hx0 : ∀ n, 0 ≤ x n)
    (hx : ∀ n, x (n + 1) ≤ x n - 2 * a * x n ^ 2) (hs1 : 7 * a * x 0 ≤ 1)
    (hs2 : (1 + c₁ / (7 * a)) * C₂ * x 0 ≤ a / 2) (hs3 : C * x 0 ≤ 1 / 2)
    (hs4 : 2 * c₁ * C * x 0 ≤ 7 * a)
    (hstep : ∀ n u, |(T (n + 1) u).im - (T n u).im| ≤
        C₂ * x n ^ 2 * (|(T n u).re| + |(T n u).im|) ∧
      |(T (n + 1) u).re| ≤ (1 - 7 * a * x n) * |(T n u).re| + c₁ * x n * |(T n u).im|)
    {h h' : E} (hh : ∀ n, |(T n h).im| ≤ C * x n * (|(T n h).re| + |(T n h).im|))
    (hh' : ∀ n, |(T n h').im| ≤ C * x n * (|(T n h').re| + |(T n h').im|)) :
    (T 0 h).re * (T 0 h').im = (T 0 h).im * (T 0 h').re := by
  obtain hb := cone_bound ha hc₁ hC hx0 hx hs3 hs4 (fun n => (hstep n h).2) hh
  obtain hb' := cone_bound ha hc₁ hC hx0 hx hs3 hs4 (fun n => (hstep n h').2) hh'
  set u := (T 0 h').re • h - (T 0 h).re • h' with hu
  have hTu : ∀ n, T n u = (T 0 h').re • T n h - (T 0 h).re • T n h' := fun n => by
    rw [hu, map_sub, map_smul, map_smul]
  have hre : ∀ n, (T n u).re = (T 0 h').re * (T n h).re - (T 0 h).re * (T n h').re :=
    fun n => by rw [hTu]; simp
  have him : ∀ n, (T n u).im = (T 0 h').re * (T n h).im - (T 0 h).re * (T n h').im :=
    fun n => by rw [hTu]; simp
  have hnd := no_decay (X := fun n => (T n u).re) (Y := fun n => (T n u).im) ha hc₁ hC₂ hx0 hx
    hs1 hs2 (fun n => (hstep n u).1) (fun n => (hstep n u).2) (by simp only [hre]; ring)
  set K := 4 * C * |(T 0 h).re| * |(T 0 h').re| with hK
  have hK0 : 0 ≤ K := by positivity
  have hub : ∀ n, |(T 0 u).im| ≤ 2 * K * x n := by
    intro n
    have h1 := hnd n
    have h2 : |(T n u).im| ≤ K * x n := by
      rw [him]
      calc _ ≤ |(T 0 h').re * (T n h).im| + |(T 0 h).re * (T n h').im| := abs_sub _ _
        _ = |(T 0 h').re| * |(T n h).im| + |(T 0 h).re| * |(T n h').im| := by
          rw [abs_mul, abs_mul]
        _ ≤ |(T 0 h').re| * (2 * C * x n * |(T 0 h).re|) +
            |(T 0 h).re| * (2 * C * x n * |(T 0 h').re|) := by
          gcongr
          · exact (hb n).2
          · exact (hb' n).2
        _ = K * x n := by rw [hK]; ring
    linarith
  -- `x n → 0`: the squares are summable
  have hz : (T 0 u).im = 0 := by
    by_contra hne
    have hm : 0 < |(T 0 u).im| := abs_pos.2 hne
    have hK1 : 0 < K := by
      rcases hK0.lt_or_eq with h | h
      · exact h
      · have := hub 0; rw [← h] at this; linarith
    set e := |(T 0 u).im| / (2 * K) with he
    have he0 : 0 < e := by positivity
    have hxe : ∀ n, e ≤ x n := fun n => by
      rw [he, div_le_iff₀ (by positivity)]; linarith [hub n]
    obtain ⟨N, hN⟩ := exists_nat_gt (x 0 / (2 * a * e ^ 2))
    have h1 := sum_sq_le hx N
    have h2 : (N : ℝ) * e ^ 2 ≤ ∑ k ∈ Finset.range N, x k ^ 2 := by
      have : ∑ k ∈ Finset.range N, e ^ 2 ≤ ∑ k ∈ Finset.range N, x k ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ he0.le (hxe k) 2
      simpa using this
    rw [div_lt_iff₀ (by positivity)] at hN
    nlinarith [hx0 N]
  rw [him] at hz
  linarith

/-! ## The frame along the orbits and the derivative cocycle -/

section Frame

/-- The coordinate `z = ξ w²` of the `n`-th point of the orbit of `y`, read in `U` and in the
rotating frame `w = μ̄ⁿ U(Fⁿ y)`. -/
def frameZ (F : ℝ² → ℝ²) (U : ℝ² → ℂ) (μ ξ : ℂ) (n : ℕ) (y : ℝ²) : ℂ :=
  ξ * (conj μ ^ n * U (F^[n] y)) ^ 2

set_option maxHeartbeats 4000000 in
/-- **The frame along the fast orbits.** Under the hypotheses of `transversal_unique` and `F`, `U`
of class `C¹` on a ball, there are `r₀, a > 0` and `c₁, C₂, C ≥ 0` (small `r₀`) such that for
every fast half-ray `ℝ₊ ζ` (`ξ = ζ⁻²`), with `zₙ(y) = frameZ F U μ ξ n y`, every `zₙ` is `C¹` on
the ball of radius `r₀`, and for every `‖y‖ < r₀` in `𝓕` with `Re z₀(y) > 0`:
`xₙ = Re zₙ(y) > 0`, `xₙ₊₁ ≤ xₙ − 2 a xₙ²` (`pair_step` with one orbit); the derivative cocycle
`Tₙ = Dzₙ(y)` satisfies the limits of `pair_step` (`|Im Tₙ₊₁u − Im Tₙu| ≤ C₂ xₙ² |Tₙu|₁`,
`|Re Tₙ₊₁u| ≤ (1 − 7 a xₙ) |Re Tₙu| + c₁ xₙ |Im Tₙu|`); points `y'` of `𝓕` near `y` satisfy
`|Im (zₙ(y') − zₙ(y))| ≤ C xₙ |zₙ(y') − zₙ(y)|₁` (`pair_lin` from time `n`); and `T₀` is
injective. -/
@[tmio T, powerlib_foundation] private theorem frame_setup {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    {K₀ K₁ K₃ K₄ ρ : ℝ} (hρ : 0 < ρ)
    (hU0 : ∀ x : ℝ², ‖x‖ < ρ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2)
    (hR0 : ∀ x : ℝ², ‖x‖ < ρ → ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K₁ * ‖x‖ ^ 6)
    (hDL : ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K₃ * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K₄ * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    (hF1 : ContDiffOn ℝ 1 F (Metric.ball 0 ρ)) (hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 ρ)) :
    ∃ r₀ > 0, ∃ a > 0, ∃ c₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      7 * a * (4 * r₀ ^ 2) ≤ 1 ∧ (1 + c₁ / (7 * a)) * C₂ * (4 * r₀ ^ 2) ≤ a / 2 ∧
      C * (4 * r₀ ^ 2) ≤ 1 / 2 ∧ 2 * c₁ * C * (4 * r₀ ^ 2) ≤ 7 * a ∧
      ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 →
      (∀ n, ContDiffOn ℝ 1 (frameZ F U μ (ζ ^ 2)⁻¹ n) (Metric.ball 0 r₀)) ∧
      ∀ y : ℝ², ‖y‖ < r₀ → (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
          (U (F^[j] y)) ≤ lam * quartic (-c / d) (U (F^[j] y))) →
        0 < (frameZ F U μ (ζ ^ 2)⁻¹ 0 y).re →
        (frameZ F U μ (ζ ^ 2)⁻¹ 0 y).re ≤ 4 * r₀ ^ 2 ∧
        (∀ n, 0 < (frameZ F U μ (ζ ^ 2)⁻¹ n y).re ∧
          (frameZ F U μ (ζ ^ 2)⁻¹ (n + 1) y).re ≤
            (frameZ F U μ (ζ ^ 2)⁻¹ n y).re - 2 * a * (frameZ F U μ (ζ ^ 2)⁻¹ n y).re ^ 2) ∧
        (∀ n u, |(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ (n + 1)) y u).im -
            (fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ n) y u).im| ≤
          C₂ * (frameZ F U μ (ζ ^ 2)⁻¹ n y).re ^ 2 *
            (|(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ n) y u).re| +
              |(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ n) y u).im|) ∧
          |(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ (n + 1)) y u).re| ≤
            (1 - 7 * a * (frameZ F U μ (ζ ^ 2)⁻¹ n y).re) *
              |(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ n) y u).re| +
            c₁ * (frameZ F U μ (ζ ^ 2)⁻¹ n y).re *
              |(fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ n) y u).im|) ∧
        (∀ n, ∀ᶠ y' in 𝓝 y, (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
            (U (F^[j] y')) ≤ lam * quartic (-c / d) (U (F^[j] y'))) →
          |(frameZ F U μ (ζ ^ 2)⁻¹ n y' - frameZ F U μ (ζ ^ 2)⁻¹ n y).im| ≤
            C * (frameZ F U μ (ζ ^ 2)⁻¹ n y).re *
              (|(frameZ F U μ (ζ ^ 2)⁻¹ n y' - frameZ F U μ (ζ ^ 2)⁻¹ n y).re| +
                |(frameZ F U μ (ζ ^ 2)⁻¹ n y' - frameZ F U μ (ζ ^ 2)⁻¹ n y).im|)) ∧
        (∀ u, fderiv ℝ (frameZ F U μ (ζ ^ 2)⁻¹ 0) y u = 0 → u = 0) := by
  -- the rotating frame (as in `transversal_unique`)
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  set A := conj μ * c with hAdef
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hc0 : c ≠ 0 := fun h => hA0 (by rw [hAdef, h, mul_zero])
  have hd0 : d ≠ 0 := fun h => hc0 (norm_eq_zero.mp (by rw [← hdc, h, norm_zero]))
  have hdb0 : conj d ≠ 0 := (map_ne_zero _).mpr hd0
  have hcd : c * conj c = d * conj d := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hdc]
  set κ := -c / d with hκdef
  have hk : κ * conj κ = 1 := by
    rw [hκdef, map_div₀, map_neg]; field_simp; linear_combination hcd
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  set p := conj μ * c₂
  set q := conj μ * e₁
  set s := conj μ * e₀
  have hnf : ∀ w : ℂ, conj μ * nf14 μ c d c₂ e₁ e₀ w - w = cub A κ w + quint p q s w := by
    intro w
    have hB : A * conj κ = -(conj μ * d) := by
      rw [hAdef, hκdef, map_div₀, map_neg]; field_simp; linear_combination (-conj μ) * hcd
    simp only [nf14, cub, quint]
    linear_combination w * hμc + (conj w ^ 3) * hB
  set η := μ ^ 2 * conj c / d with hηdef
  have hηn : ‖η‖ = 1 := by
    rw [hηdef, norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
      div_self (norm_ne_zero_iff.2 hc0)]
  have hAη : A * η = -(conj A * κ) := by
    rw [hAdef, hηdef, hκdef, map_mul, Complex.conj_conj]
    field_simp
    linear_combination (μ * conj c) * hμc
  -- local bounds
  set C₀ := |K₀| with hC₀
  set r₀' := min (ρ / 2) (1 / (2 * C₀ + 2)) with hr₀'
  have hr₀'0 : 0 < r₀' := lt_min (by positivity) (by positivity)
  set K := 64 * |K₁| with hK
  have hloc : ∀ x : ℝ², ‖x‖ < r₀' → (‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖) ∧
      ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K * ‖U x‖ ^ 6 := by
    intro x hx
    have hxρ : ‖x‖ < ρ := hx.trans_le ((min_le_left _ _).trans (by linarith))
    have h1 := hU0 x hxρ
    have h2 := hR0 x hxρ
    have h1' : ‖U x - Map.cplx x‖ ≤ C₀ * ‖x‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hxK : C₀ * ‖x‖ ≤ 1 / 2 := by
      have := hx.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [abs_nonneg K₀, norm_nonneg x]
    have hsm : ‖U x - Map.cplx x‖ ≤ ‖x‖ / 2 := by
      have : C₀ * ‖x‖ ^ 2 ≤ ‖x‖ / 2 := by nlinarith [norm_nonneg x]
      linarith
    have hn1 := norm_sub_norm_le (U x) (Map.cplx x)
    have hn2 := norm_sub_norm_le (Map.cplx x) (U x)
    rw [Map.norm_cplx] at hn1 hn2
    rw [norm_sub_rev] at hn2
    have hcomp : ‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖ := by
      constructor <;> linarith [norm_nonneg x]
    refine ⟨hcomp, ?_⟩
    have h6 : ‖x‖ ^ 6 ≤ 64 * ‖U x‖ ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hcomp.1 6
      calc ‖x‖ ^ 6 = 64 * (‖x‖ / 2) ^ 6 := by ring
        _ ≤ 64 * ‖U x‖ ^ 6 := by gcongr
    calc ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ |K₁| * ‖x‖ ^ 6 :=
          h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ |K₁| * (64 * ‖U x‖ ^ 6) := by gcongr
      _ = K * ‖U x‖ ^ 6 := by rw [hK]; ring
  set C₄ := |K₄| with hC₄
  set KK := K + 32 * |K₃| with hKK
  have hKK0 : 0 ≤ KK := by positivity
  obtain ⟨rs, hrs, ss, hss, θ, hθ, C₂, hC₂, -, hstep⟩ :=
    pair_step (A := A) (κ := κ) (p := p) (q := q) (s := s) hl hk hKK0
  obtain ⟨rl, hrl, sl, hsl, β, hβ, Cl, hCl, -, hlin⟩ :=
    pair_lin (A := A) (κ := κ) (p := p) (q := q) (s := s) hl hk hKK0
  set a := -A.re with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set c₁ := 4 * ‖A‖ + a with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set sg := min (min ss sl) 1 / 2 with hsg
  have hsg0 : 0 < sg := by positivity
  have hsgs : 2 * sg ≤ ss := by
    have : min (min ss sl) 1 ≤ ss := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hsgl : sg ≤ sl := by
    have : min (min ss sl) 1 ≤ sl := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hsg1 : sg ≤ 1 := by
    have : min (min ss sl) 1 ≤ 1 := min_le_right _ _
    linarith
  set lam := sg ^ 2 / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 2 := by
    have : sg ^ 2 ≤ 1 := by nlinarith
    rw [hlam]; linarith
  obtain ⟨-, -, hpart3, -⟩ := resonance14_boundary_dichotomy hμ h4 hUx hD hFx hl hdc hΛ
  obtain ⟨δ₃, hδ₃, hfast⟩ := hpart3 lam hlam0
  have hLAS := ((resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ).1
  set εb := min (min r₀' ρ) (min rs rl / 2) with hεb
  have hεb0 : 0 < εb := lt_min (lt_min hr₀'0 hρ) (by positivity)
  obtain ⟨δL, hδL, hstay⟩ := hLAS.1 εb hεb0
  -- the smallness of `Re z₀`
  set W := (1 + c₁ / (7 * a)) * C₂ with hW
  have hW0 : 0 ≤ W := by positivity
  set X := min (min (1 / (7 * a + 1)) ((a / 2) / (W + 1)))
    (min ((1 / 2) / (Cl + 1)) (7 * a / (2 * c₁ * Cl + 1))) with hX
  have hX0 : 0 < X := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  set r₀ := min (min δL δ₃) (min r₀' (min (1 / (4 * C₄ + 1)) (min 1 (X / 4)))) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min hδL hδ₃) (lt_min hr₀'0 (lt_min (by positivity)
    (lt_min one_pos (by positivity))))
  have hr₀L : r₀ ≤ δL := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀3 : r₀ ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀' : r₀ ≤ r₀' := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀4 : r₀ ≤ 1 / (4 * C₄ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀1 : r₀ ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hr₀X : r₀ ≤ X / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hr₀ρ : r₀ < ρ := hr₀'.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h4X : 4 * r₀ ^ 2 ≤ X := by nlinarith
  have h4X0 : 0 ≤ 4 * r₀ ^ 2 := by positivity
  have hXa : X ≤ 1 / (7 * a + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hXW : X ≤ (a / 2) / (W + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hXC : X ≤ (1 / 2) / (Cl + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hXc : X ≤ 7 * a / (2 * c₁ * Cl + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₀, hr₀0, a, ha0, c₁, hc₁0, C₂, hC₂, Cl, hCl, ?_, ?_, ?_, ?_, fun ζ hζ => ?_⟩
  · have h := (h4X.trans hXa); rw [le_div_iff₀ (by positivity)] at h; nlinarith
  · have h := (h4X.trans hXW); rw [le_div_iff₀ (by positivity)] at h; nlinarith
  · have h := (h4X.trans hXC); rw [le_div_iff₀ (by positivity)] at h; nlinarith
  · have h := (h4X.trans hXc); rw [le_div_iff₀ (by positivity)] at h; nlinarith
  -- the half-ray and the coordinate `ξ`
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ξ := (ζ ^ 2)⁻¹ with hξdef
  have hξ : ‖ξ‖ = 1 := by rw [hξdef, norm_inv, norm_pow, hζn, one_pow, inv_one]
  have hξη : ξ ^ 2 = η := by
    have : η = (ζ ^ 4)⁻¹ := eq_inv_of_mul_eq_one_left hζ
    rw [this, hξdef, ← inv_pow, ← pow_mul, inv_pow]
  have hAξ : A * ξ ^ 2 = -(conj A * κ) := by rw [hξη]; exact hAη
  set Z := frameZ F U μ ξ with hZ
  set V : ℕ → ℝ² → ℂ := fun n y => conj μ ^ n * U (F^[n] y) with hV
  set R : ℕ → ℝ² → ℂ := fun n y =>
    conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))) with hR
  have hZf : ∀ n, Z n = fun y => ξ * V n y ^ 2 := fun n => rfl
  have hcμn : ∀ n : ℕ, ‖conj μ ^ n‖ = 1 := fun n => by
    rw [norm_pow, Complex.norm_conj, hμ, one_pow]
  have hrec : ∀ (y : ℝ²) (n : ℕ),
      V (n + 1) y = V n y + cub A κ (V n y) + quint p q s (V n y) + R n y := by
    intro y n
    simp only [hV, hR]
    have hU : U (F^[n] y) = μ ^ n * (conj μ ^ n * U (F^[n] y)) := by
      rw [← mul_assoc, ← mul_pow, hμc, one_pow, one_mul]
    rw [Function.iterate_succ_apply', ← nf14_frame hμ h4 hnf n, ← hU]
    ring
  have horb : ∀ y : ℝ², ‖y‖ < r₀ → ∀ n, ‖F^[n] y‖ < εb := fun y hy n => by
    have := hstay y (by rw [sub_zero]; exact hy.trans_le hr₀L) n; rwa [sub_zero] at this
  have hball' : ∀ y : ℝ², ‖y‖ < r₀ → ∀ n, ‖F^[n] y‖ < r₀' ∧ ‖F^[n] y‖ < ρ ∧
      2 * ‖F^[n] y‖ ≤ min rs rl := fun y hy n => by
    have h := horb y hy n
    refine ⟨h.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    have := h.trans_le (min_le_right _ _); linarith
  have hvn : ∀ n y, ‖V n y‖ = ‖U (F^[n] y)‖ := fun n y => by
    simp only [hV]; rw [norm_mul, hcμn, one_mul]
  have hvr : ∀ y : ℝ², ‖y‖ < r₀ → ∀ n, ‖V n y‖ ≤ min rs rl := by
    intro y hy n
    obtain ⟨h1, -, h3⟩ := hball' y hy n
    rw [hvn]
    linarith [(hloc _ h1).1.2]
  have hRb : ∀ y : ℝ², ‖y‖ < r₀ → ∀ n, ‖R n y‖ ≤ KK * ‖V n y‖ ^ 6 := by
    intro y hy n
    obtain ⟨h1, -, -⟩ := hball' y hy n
    simp only [hR]
    rw [norm_mul, hcμn, one_mul, hvn]
    have h2 := (hloc _ h1).2
    have h3 : K * ‖U (F^[n] y)‖ ^ 6 ≤ KK * ‖U (F^[n] y)‖ ^ 6 :=
      mul_le_mul_of_nonneg_right (by rw [hKK]; linarith [abs_nonneg K₃]) (by positivity)
    linarith
  have hRRb : ∀ y y' : ℝ², ‖y‖ < r₀ → ‖y'‖ < r₀ → ∀ n,
      ‖R n y' - R n y‖ ≤ KK * max ‖V n y‖ ‖V n y'‖ ^ 5 * ‖V n y' - V n y‖ := by
    intro z z' hz hz' n
    obtain ⟨h1, h1', -⟩ := hball' z hz n
    obtain ⟨h2, h2', -⟩ := hball' z' hz' n
    simp only [hR, hV, ← mul_sub, norm_mul, hcμn, one_mul]
    have hD := hDL _ _ h1' h2'
    generalize F^[n] z = x at h1 hD ⊢
    generalize F^[n] z' = x' at h2 hD ⊢
    have hm : max ‖x‖ ‖x'‖ ≤ 2 * max ‖U x‖ ‖U x'‖ := by
      have a1 := (hloc x h1).1.1
      have a2 := (hloc x' h2).1.1
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact max_le_max (by linarith) (by linarith)
    have hm5 : max ‖x‖ ‖x'‖ ^ 5 ≤ 32 * max ‖U x‖ ‖U x'‖ ^ 5 :=
      (pow_le_pow_left₀ (by positivity) hm 5).trans_eq (by ring)
    have hK3 : 32 * |K₃| ≤ KK := by rw [hKK]; linarith [abs_nonneg K₁]
    calc _ ≤ K₃ * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖ := hD
      _ ≤ |K₃| * (32 * max ‖U x‖ ‖U x'‖ ^ 5) * ‖U x' - U x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (le_abs_self _) hm5 (by positivity) (abs_nonneg _)
      _ = (32 * |K₃|) * (max ‖U x‖ ‖U x'‖ ^ 5 * ‖U x' - U x‖) := by ring
      _ ≤ KK * (max ‖U x‖ ‖U x'‖ ^ 5 * ‖U x' - U x‖) :=
        mul_le_mul_of_nonneg_right hK3 (by positivity)
      _ = _ := by ring
  -- the sector, read on the rotating frame
  have hsec : ∀ y : ℝ², ‖y‖ < r₀ → (∀ lam' > 0, ∀ᶠ j : ℕ in atTop,
      quartic η (U (F^[j] y)) ≤ lam' * quartic κ (U (F^[j] y))) →
      ∀ n, |(Z n y).im| ≤ sg * |(Z n y).re| := by
    intro y hy hF n
    have hq := (hfast y (hy.trans_le hr₀3)).1 hF n
    rw [← quartic_conj_pow hμ h4 n η, ← quartic_conj_pow hμ h4 n κ] at hq
    have h := im_sq_le_of_quartic hξ hξη hκn hlam1 hlam0.le hq
    have h2 : |(Z n y).im| ^ 2 ≤ (sg * |(Z n y).re|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs]
      calc (Z n y).im ^ 2 ≤ 2 * lam * (Z n y).re ^ 2 := h
        _ = sg ^ 2 * (Z n y).re ^ 2 := by rw [hlam]; ring
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h2
  -- smoothness of `zₙ`
  have hmaps : ∀ n, Set.MapsTo (F^[n]) (Metric.ball 0 r₀) (Metric.ball 0 ρ) := fun n y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact (horb y hy n).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hFn : ∀ n, ContDiffOn ℝ 1 (F^[n]) (Metric.ball 0 r₀) := by
    intro n
    induction n with
    | zero => exact contDiffOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hF1.comp ih (hmaps n)
  have hVc : ∀ n, ContDiffOn ℝ 1 (V n) (Metric.ball 0 r₀) := fun n =>
    contDiffOn_const.mul (hU1.comp (hFn n) (hmaps n))
  have hZc : ∀ n, ContDiffOn ℝ 1 (Z n) (Metric.ball 0 r₀) := fun n => by
    rw [hZf]; exact contDiffOn_const.mul ((hVc n).pow 2)
  refine ⟨hZc, fun y hy hF hx0 => ?_⟩
  have hyb : y ∈ Metric.ball (0 : ℝ²) r₀ := by rwa [Metric.mem_ball, dist_zero_right]
  have hyn : Metric.ball (0 : ℝ²) r₀ ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hyb
  have hdiff : ∀ n, DifferentiableAt ℝ (Z n) y := fun n =>
    ((hZc n).differentiableOn one_ne_zero y hyb).differentiableAt hyn
  have hVca : ∀ n, ContinuousAt (V n) y := fun n =>
    ((hVc n).continuousOn y hyb).continuousAt hyn
  have hZca : ∀ n, ContinuousAt (Z n) y := fun n => (hdiff n).continuousAt
  have hsec' := hsec y hy hF
  -- positivity and decrease of `xₙ` (`pair_step` with one orbit)
  have hone : ∀ n, 0 < (Z n y).re →
      0 < (Z (n + 1) y).re ∧ (Z (n + 1) y).re ≤ (Z n y).re - 2 * a * (Z n y).re ^ 2 := by
    intro n hpos
    have hs1 : |(ξ * V n y ^ 2).im| ≤ ss * (ξ * V n y ^ 2).re := by
      have h := hsec' n
      rw [abs_of_pos hpos] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le)
    have hs2 : |(ξ * V n y ^ 2).im| ≤ ss * |(ξ * V n y ^ 2).re| := by
      rw [abs_of_pos (show 0 < (ξ * V n y ^ 2).re from hpos)]; exact hs1
    obtain ⟨-, h2, h3, -, -, -⟩ := hstep ξ hξ hAξ (V n y) (V n y) (R n y) (R n y)
      ((hvr y hy n).trans (min_le_left _ _)) (by rw [sub_self, norm_zero]; positivity)
      (hRb y hy n) (hRb y hy n) (by rw [sub_self, norm_zero]; positivity) hpos hs1 hs2
      (by rw [sub_self, Complex.zero_re, Complex.zero_im, abs_zero, add_zero]; positivity)
    rw [← hrec y n] at h2 h3
    exact ⟨h2, h3⟩
  have hxn : ∀ n, 0 < (Z n y).re := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih => exact (hone n ih).1
  have hvne : ∀ n, V n y ≠ 0 := fun n h => by
    have := hxn n; rw [hZf] at this; simp only [h] at this; simp at this
  have hhalf : ∀ n, ∀ᶠ y' in 𝓝 y, ‖V n y' - V n y‖ ≤ ‖V n y‖ / 2 := fun n => by
    have h : Tendsto (fun y' => ‖V n y' - V n y‖) (𝓝 y) (𝓝 0) := by
      simpa using ((hVca n).tendsto.sub_const (V n y)).norm
    exact h.eventually (ge_mem_nhds (by have := norm_pos_iff.2 (hvne n); positivity))
  have hnear : ∀ n, ∀ ε > 0, ∀ᶠ y' in 𝓝 y,
      |(Z n y' - Z n y).re| + |(Z n y' - Z n y).im| ≤ ε := fun n ε hε => by
    have h : Tendsto (fun y' => |(Z n y' - Z n y).re| + |(Z n y' - Z n y).im|) (𝓝 y) (𝓝 0) := by
      have h1 := (hZca n).tendsto.sub_const (Z n y)
      rw [sub_self] at h1
      simpa using ((Complex.continuous_re.tendsto _).comp h1).abs.add
        ((Complex.continuous_im.tendsto _).comp h1).abs
    exact h.eventually (ge_mem_nhds hε)
  have hsecn : ∀ n, ∀ᶠ y' in 𝓝 y, |(Z n y').im| ≤ ss * |(Z n y').re| := fun n => by
    have hx := hxn n
    have h : Tendsto (fun y' => |(Z n y').im| - ss * |(Z n y').re|) (𝓝 y)
        (𝓝 (|(Z n y).im| - ss * |(Z n y).re|)) :=
      ((Complex.continuous_im.tendsto _).comp (hZca n).tendsto).abs.sub
        (((Complex.continuous_re.tendsto _).comp (hZca n).tendsto).abs.const_mul ss)
    have hneg : |(Z n y).im| - ss * |(Z n y).re| < 0 := by
      have h1 := hsec' n
      rw [abs_of_pos hx] at h1 ⊢
      nlinarith
    filter_upwards [h.eventually (gt_mem_nhds hneg)] with y' h'
    linarith
  have hRR2 : ∀ n, ∀ y' : ℝ², ‖y'‖ < r₀ → ‖V n y' - V n y‖ ≤ ‖V n y‖ / 2 →
      ‖R n y' - R n y‖ ≤ KK * (2 * ‖V n y‖) ^ 5 * ‖V n y' - V n y‖ := by
    intro n y' hy' h1
    have hmax : max ‖V n y‖ ‖V n y'‖ ≤ 2 * ‖V n y‖ := by
      have := norm_sub_norm_le (V n y') (V n y)
      exact max_le (by linarith [norm_nonneg (V n y)]) (by linarith [norm_nonneg (V n y)])
    refine (hRRb y y' hy hy' n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 5) hKK0)
      (norm_nonneg _))
  refine ⟨?_, fun n => ⟨hxn n, (hone n (hxn n)).2⟩, fun n u => ?_, fun n => ?_, fun u hu => ?_⟩
  · -- `Re z₀ ≤ 4 r₀²`
    have h1 : (Z 0 y).re ≤ ‖Z 0 y‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖Z 0 y‖ = ‖U y‖ ^ 2 := by
      rw [hZf]; simp only [hV]; rw [norm_mul, hξ, one_mul, norm_pow]; simp
    have h3 := (hloc y (hy.trans_le hr₀')).1.2
    have h4 : ‖U y‖ ^ 2 ≤ (2 * r₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h3.trans (by linarith)) 2
    nlinarith
  · -- the step of the derivative cocycle: the limit of `pair_step` along `y + t u`
    have hx := hxn n
    have hpath : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by
      have : Continuous (fun t : ℝ => y + t • u) := by fun_prop
      simpa using this.tendsto 0
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y + t • u‖ < r₀ ∧
        ‖V n (y + t • u) - V n y‖ ≤ ‖V n y‖ / 2 ∧
        |(Z n (y + t • u)).im| ≤ ss * |(Z n (y + t • u)).re| ∧
        |(Z n (y + t • u) - Z n y).re| + |(Z n (y + t • u) - Z n y).im| ≤ θ * (Z n y).re := by
      have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y + t • u‖ < r₀ := by
        filter_upwards [hpath.eventually hyn] with t ht
        simpa [Metric.mem_ball, dist_zero_right] using ht
      exact hb.and ((hpath.eventually (hhalf n)).and ((hpath.eventually (hsecn n)).and
        (hpath.eventually (hnear n _ (by positivity)))))
    have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |(Z (n + 1) (y + t • u) - Z (n + 1) y).im - (Z n (y + t • u) - Z n y).im| ≤
          C₂ * (Z n y).re ^ 2 *
            (|(Z n (y + t • u) - Z n y).re| + |(Z n (y + t • u) - Z n y).im|) ∧
        |(Z (n + 1) (y + t • u) - Z (n + 1) y).re| ≤
          (1 - 7 * a * (Z n y).re) * |(Z n (y + t • u) - Z n y).re| +
            c₁ * (Z n y).re * |(Z n (y + t • u) - Z n y).im| := by
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with t ⟨h1, h2, h3, h4⟩
      have hs1 : |(ξ * V n y ^ 2).im| ≤ ss * (ξ * V n y ^ 2).re := by
        have h := hsec' n
        rw [abs_of_pos hx] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le)
      obtain ⟨-, -, -, -, hI, hRe⟩ := hstep ξ hξ hAξ (V n y) (V n (y + t • u)) (R n y)
        (R n (y + t • u)) ((hvr y hy n).trans (min_le_left _ _)) h2 (hRb y hy n)
        (hRb _ h1 n) (hRR2 n _ h1 h2) hx hs1 h3 h4
      rw [← hrec y n, ← hrec (y + t • u) n] at hI hRe
      exact ⟨hI, hRe⟩
    have f₁ := (HasFDerivAt.hasLineDerivAt (hdiff n).hasFDerivAt u).tendsto_slope_zero_right
    have f₂ := (HasFDerivAt.hasLineDerivAt (hdiff (n + 1)).hasFDerivAt u).tendsto_slope_zero_right
    have r₁ := (Complex.continuous_re.tendsto _).comp f₁
    have i₁ := (Complex.continuous_im.tendsto _).comp f₁
    have r₂ := (Complex.continuous_re.tendsto _).comp f₂
    have i₂ := (Complex.continuous_im.tendsto _).comp f₂
    refine ⟨le_of_tendsto_of_tendsto ((i₂.sub i₁).abs) ((r₁.abs.add i₁.abs).const_mul _) ?_,
      le_of_tendsto_of_tendsto r₂.abs ((r₁.abs.const_mul _).add (i₁.abs.const_mul _)) ?_⟩
    · filter_upwards [hpair, self_mem_nhdsWithin] with t ht (htp : 0 < t)
      have hti : 0 < t⁻¹ := inv_pos.2 htp
      simp only [Function.comp_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← mul_sub,
        abs_mul, abs_of_pos hti]
      have := mul_le_mul_of_nonneg_left ht.1 hti.le
      nlinarith
    · filter_upwards [hpair, self_mem_nhdsWithin] with t ht (htp : 0 < t)
      have hti : 0 < t⁻¹ := inv_pos.2 htp
      simp only [Function.comp_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        abs_mul, abs_of_pos hti]
      have := mul_le_mul_of_nonneg_left ht.2 hti.le
      nlinarith
  · -- pairs of points of `𝓕` from time `n` on (`pair_lin`)
    have hx := hxn n
    have hyb' : ∀ᶠ y' in 𝓝 y, ‖y'‖ < r₀ := by
      filter_upwards [hyn] with y' h'
      rwa [Metric.mem_ball, dist_zero_right] at h'
    filter_upwards [hhalf n, hnear n _ (by positivity : 0 < β * (Z n y).re), hyb'] with
      y' h1 h3 h4 hF'
    exact hlin ξ hξ hAξ (fun m => V (n + m) y) (fun m => V (n + m) y')
      (fun m => R (n + m) y) (fun m => R (n + m) y') (fun m => hrec y (n + m))
      (fun m => hrec y' (n + m)) (fun m => (hvr y hy (n + m)).trans (min_le_right _ _))
      (fun m => hRb y hy (n + m)) (fun m => hRb y' h4 (n + m))
      (fun m => hRRb y y' hy h4 (n + m))
      (fun m => (hsec y hy hF (n + m)).trans (mul_le_mul_of_nonneg_right hsgl (abs_nonneg _)))
      (fun m => (hsec y' h4 hF' (n + m)).trans
        (mul_le_mul_of_nonneg_right hsgl (abs_nonneg _))) h1 hx h3
  · -- `T₀` is injective
    by_contra hne
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hne
    have hUy : 0 < ‖U y‖ := by
      have := hvne 0; simp only [hV, pow_zero, one_mul, Function.iterate_zero, id] at this
      exact norm_pos_iff.2 this
    have hZ0 : ∀ z, Z 0 z = ξ * U z ^ 2 := fun z => by
      rw [hZf]; simp only [hV, pow_zero, one_mul, Function.iterate_zero, id]
    have hUc : ContinuousAt U y := by
      have := hVca 0; simpa [hV] using this
    have hpath : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by
      have : Continuous (fun t : ℝ => y + t • u) := by fun_prop
      simpa using this.tendsto 0
    have hUt : ∀ᶠ t in 𝓝 (0 : ℝ), ‖U (y + t • u) - U y‖ ≤ ‖U y‖ ∧ ‖y + t • u‖ < r₀ := by
      have h : Tendsto (fun t : ℝ => ‖U (y + t • u) - U y‖) (𝓝 0) (𝓝 0) := by
        simpa using ((hUc.tendsto.comp hpath).sub_const (U y)).norm
      refine (h.eventually (ge_mem_nhds hUy)).and ?_
      filter_upwards [hpath.eventually hyn] with t ht
      simpa [Metric.mem_ball, dist_zero_right] using ht
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖u‖ * ‖U y‖ / 2 ≤ ‖t⁻¹ • (Z 0 (y + t • u) - Z 0 y)‖ := by
      filter_upwards [hUt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ⟨h1, h2⟩
        (htp : 0 < t)
      set y' := y + t • u with hy'
      have hyy : ‖y' - y‖ = t * ‖u‖ := by
        rw [hy', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le]
      have hL := hUL y y' (hy.trans hr₀ρ) (h2.trans hr₀ρ)
      have hmax : K₄ * max ‖y‖ ‖y'‖ ≤ 1 / 4 := by
        have hm : max ‖y‖ ‖y'‖ ≤ r₀ := max_le hy.le h2.le
        have : r₀ * (4 * C₄ + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hr₀4
        nlinarith [le_abs_self K₄, abs_nonneg K₄, le_max_left ‖y‖ ‖y'‖, norm_nonneg y]
      have hcp : ‖Map.cplx y' - Map.cplx y‖ = ‖y' - y‖ := by
        rw [← Map.cplx_sub, Map.norm_cplx]
      have hd : 3 / 4 * ‖y' - y‖ ≤ ‖U y' - U y‖ := by
        have e : U y' - U y = (Map.cplx y' - Map.cplx y) +
            ((U y' - Map.cplx y') - (U y - Map.cplx y)) := by ring
        have := norm_sub_norm_le (Map.cplx y' - Map.cplx y)
          (-((U y' - Map.cplx y') - (U y - Map.cplx y)))
        rw [sub_neg_eq_add, ← e, norm_neg, hcp] at this
        have h5 : K₄ * max ‖y‖ ‖y'‖ * ‖y' - y‖ ≤ 1 / 4 * ‖y' - y‖ :=
          mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
        linarith
      have hs : ‖U y‖ ≤ ‖U y' + U y‖ := by
        have := norm_sub_norm_le (U y + U y) (U y - U y')
        have e : U y + U y - (U y - U y') = U y' + U y := by ring
        rw [e, norm_sub_rev] at this
        have e2 : ‖U y + U y‖ = 2 * ‖U y‖ := by rw [← two_mul, norm_mul]; norm_num
        linarith
      have hZd : Z 0 y' - Z 0 y = ξ * ((U y' - U y) * (U y' + U y)) := by
        rw [hZ0, hZ0]; ring
      rw [hyy] at hd
      rw [norm_smul, hZd, norm_mul, hξ, one_mul, norm_mul, norm_inv, Real.norm_of_nonneg htp.le]
      have h6 : 3 / 4 * (t * ‖u‖) * ‖U y‖ ≤ ‖U y' - U y‖ * ‖U y' + U y‖ :=
        mul_le_mul hd hs (norm_nonneg _) (norm_nonneg _)
      rw [le_inv_mul_iff₀ htp]
      have h7 : 0 ≤ t * ‖u‖ * ‖U y‖ := by positivity
      nlinarith
    have hlim := (HasFDerivAt.hasLineDerivAt (hdiff 0).hasFDerivAt u).tendsto_slope_zero_right.norm
    rw [hu, norm_zero] at hlim
    have := ge_of_tendsto hlim hlow
    have : 0 < ‖u‖ * ‖U y‖ / 2 := by positivity
    linarith

end Frame

/-! ## The fast curve is `C¹` -/

section Curve

set_option maxHeartbeats 4000000 in
/-- **A curve through the fast set is `C¹` (abstract form).** Let `zₙ` be `C¹` on a ball and,
at every point `y` of a set `𝓕` in the ball with `Re z₀(y) > 0`, let the data of `frame_setup`
hold: `xₙ = Re zₙ(y) > 0` decreasing like `xₙ₊₁ ≤ xₙ − 2 a xₙ²`, the cocycle `Tₙ = Dzₙ(y)` with
the two step bounds, the cone `|Im Δzₙ| ≤ C xₙ |Δzₙ|₁` for pairs in `𝓕` near `y`, `T₀`
injective, and the smallness of `x₀`. If `φ` is continuous, `r ↦ r φ r` is `3`-Lipschitz and the
points `r ζ (1 + i φ r)` lie in `𝓕`, then `φ` is `C¹` on `(0, r₁)`: at each `r` the slopes of
`g = r φ r` have a unique cluster value (every cluster value `σ` makes `T₀ (ζ (1 + iσ))` a limit
direction of the curve, which lies in the cones for all `n`, and two such directions are parallel,
`cocycle_parallel`), and `g'` is continuous because the cone conditions are closed in the point
and the direction. The cone condition at time `0` holds for the tangent `ζ (1 + i g'(r))`. -/
@[tmio T, powerlib_foundation] private theorem curve_c1 {Z : ℕ → ℝ² → ℂ} {Fs : Set ℝ²}
    {r₀ a c₁ C₂ C r₁ : ℝ} {ζ : ℂ} {φ : ℝ → ℝ} (ha : 0 < a) (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hC : 0 ≤ C) (hs1 : 7 * a * (4 * r₀ ^ 2) ≤ 1)
    (hs2 : (1 + c₁ / (7 * a)) * C₂ * (4 * r₀ ^ 2) ≤ a / 2)
    (hs3 : C * (4 * r₀ ^ 2) ≤ 1 / 2) (hs4 : 2 * c₁ * C * (4 * r₀ ^ 2) ≤ 7 * a) (hζn : ‖ζ‖ = 1)
    (hZc : ∀ n, ContDiffOn ℝ 1 (Z n) (Metric.ball 0 r₀))
    (hpt : ∀ y : ℝ², ‖y‖ < r₀ → y ∈ Fs → 0 < (Z 0 y).re →
        (Z 0 y).re ≤ 4 * r₀ ^ 2 ∧
        (∀ n, 0 < (Z n y).re ∧ (Z (n + 1) y).re ≤ (Z n y).re - 2 * a * (Z n y).re ^ 2) ∧
        (∀ n u, |(fderiv ℝ (Z (n + 1)) y u).im - (fderiv ℝ (Z n) y u).im| ≤
            C₂ * (Z n y).re ^ 2 * (|(fderiv ℝ (Z n) y u).re| + |(fderiv ℝ (Z n) y u).im|) ∧
          |(fderiv ℝ (Z (n + 1)) y u).re| ≤
            (1 - 7 * a * (Z n y).re) * |(fderiv ℝ (Z n) y u).re| +
              c₁ * (Z n y).re * |(fderiv ℝ (Z n) y u).im|) ∧
        (∀ n, ∀ᶠ y' in 𝓝 y, y' ∈ Fs → |(Z n y' - Z n y).im| ≤
            C * (Z n y).re * (|(Z n y' - Z n y).re| + |(Z n y' - Z n y).im|)) ∧
        (∀ u, fderiv ℝ (Z 0) y u = 0 → u = 0))
    (hφc : ContinuousOn φ (Set.Ioo 0 r₁))
    (hφL : LipschitzOnWith 3 (fun r => r * φ r) (Set.Ioo 0 r₁))
    (hφr : ∀ r ∈ Set.Ioo 0 r₁, ‖Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I))‖ < r₀ ∧
      Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) ∈ Fs ∧
      0 < (Z 0 (Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)))).re) :
    ContDiffOn ℝ 1 φ (Set.Ioo 0 r₁) ∧ ∀ r ∈ Set.Ioo 0 r₁,
      HasDerivAt (fun r => r * φ r) (deriv (fun r => r * φ r) r) r ∧
      |deriv (fun r => r * φ r) r| ≤ 3 ∧
      let y := Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I))
      let w := Map.ofCplx (ζ * (1 + ((deriv (fun r => r * φ r) r : ℝ) : ℂ) * Complex.I))
      |(fderiv ℝ (Z 0) y w).im| ≤
        C * (Z 0 y).re * (|(fderiv ℝ (Z 0) y w).re| + |(fderiv ℝ (Z 0) y w).im|) := by
  set g : ℝ → ℝ := fun r => r * φ r with hg
  set P : ℝ → ℝ² := fun r => Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) with hP
  set H : ℝ → ℝ² := fun σ => Map.ofCplx (ζ * (1 + (σ : ℂ) * Complex.I)) with hH
  -- the cone predicate at a point, for a direction
  set κ : ℕ → ℝ² → ℝ → ℝ := fun n y σ => |(fderiv ℝ (Z n) y (H σ)).im| -
    C * (Z n y).re * (|(fderiv ℝ (Z n) y (H σ)).re| + |(fderiv ℝ (Z n) y (H σ)).im|) with hκ
  have hIoo : ∀ r ∈ Set.Ioo 0 r₁, Set.Ioo 0 r₁ ∈ 𝓝 r := fun r hr => Ioo_mem_nhds hr.1 hr.2
  have hPc : ∀ r ∈ Set.Ioo 0 r₁, ContinuousAt P r := by
    intro r hr
    have h1 : ContinuousAt φ r := (hφc r hr).continuousAt (hIoo r hr)
    have h2 : ContinuousAt (fun r : ℝ => (r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) r := by
      fun_prop
    exact (Complex.orthonormalBasisOneI.repr.continuous.continuousAt).comp h2
  have hHc : Continuous H := by
    have : Continuous (fun σ : ℝ => ζ * (1 + (σ : ℂ) * Complex.I)) := by fun_prop
    exact Complex.orthonormalBasisOneI.repr.continuous.comp this
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  have hHn : ∀ σ, ‖H σ‖ ≤ 1 + |σ| := fun σ => by
    simp only [hH]
    rw [Map.norm_ofCplx, norm_mul, hζn, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hH0 : ∀ σ, H σ ≠ 0 := fun σ h => by
    have h1 : ‖H σ‖ = 0 := by rw [h, norm_zero]
    simp only [hH] at h1
    rw [Map.norm_ofCplx, norm_eq_zero] at h1
    have h2 : (1 : ℂ) + (σ : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    exact mul_ne_zero hζ0 h2 h1
  have hlin : ∀ (s t : ℝ) (w w' : ℂ),
      s • Map.ofCplx w - t • Map.ofCplx w' = Map.ofCplx (s * w - t * w') := by
    intro s t w w'
    unfold Map.ofCplx
    rw [← map_smul, ← map_smul, ← map_sub, Complex.real_smul, Complex.real_smul]
  have hPsub : ∀ r r', r ≠ r' → P r' - P r = (r' - r) • H (slope g r r') := by
    intro r r' hne
    have hne' : (r' : ℂ) - r ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact_mod_cast sub_ne_zero.2 (Ne.symm hne)
    have e1 : P r' - P r =
        (1 : ℝ) • Map.ofCplx ((r' : ℂ) * ζ * (1 + (φ r' : ℂ) * Complex.I)) -
          (1 : ℝ) • Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) := by
      simp [hP]
    have e2 : (r' - r) • H (slope g r r') =
        (r' - r) • Map.ofCplx (ζ * (1 + (slope g r r' : ℂ) * Complex.I)) -
          (0 : ℝ) • Map.ofCplx 0 := by
      simp [hH]
    rw [e1, e2, hlin, hlin]
    congr 1
    rw [slope_def_field]
    simp only [hg]
    push_cast
    field_simp
    ring
  have hsl3 : ∀ r ∈ Set.Ioo 0 r₁, ∀ r' ∈ Set.Ioo 0 r₁, |slope g r r'| ≤ 3 := by
    intro r hr r' hr'
    rcases eq_or_ne r r' with h | h
    · subst h; simp [slope]
    · have hd := hφL.dist_le_mul r' hr' r hr
      rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 (Ne.symm h)))]
      simpa [Real.dist_eq, hg] using hd
  -- every cluster value of the slopes gives a direction in all the cones
  have hcl : ∀ r ∈ Set.Ioo 0 r₁, ∀ σ, MapClusterPt σ (𝓝[≠] r) (slope g r) →
      ∀ n, κ n (P r) σ ≤ 0 := by
    intro r hr σ hσ n
    obtain ⟨hyr, hyF, hyx⟩ := hφr r hr
    obtain ⟨-, hxd, -, hconeE, -⟩ := hpt (P r) hyr hyF hyx
    set y := P r with hy
    set T := fderiv ℝ (Z n) y with hT
    set x := (Z n y).re with hx
    have hx0 : 0 < x := (hxd n).1
    set L := 1 + 2 * C * x with hL
    have hL0 : 0 < L := by positivity
    set k : ℂ → ℝ := fun w => |w.im| - C * x * (|w.re| + |w.im|) with hk
    have hkL : ∀ w w', k w ≤ k w' + L * ‖w - w'‖ := by
      intro w w'
      simp only [hk]
      have b1 : |(w - w').re| ≤ ‖w - w'‖ := Complex.abs_re_le_norm _
      have b2 : |(w - w').im| ≤ ‖w - w'‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_re] at b1
      rw [Complex.sub_im] at b2
      have a1 := abs_sub_abs_le_abs_sub w.im w'.im
      have a2 := abs_sub_abs_le_abs_sub w'.re w.re
      have a3 := abs_sub_abs_le_abs_sub w'.im w.im
      rw [abs_sub_comm] at a2 a3
      have hCx : 0 ≤ C * x := by positivity
      have a4 := mul_le_mul_of_nonneg_left (a2.trans b1) hCx
      have a5 := mul_le_mul_of_nonneg_left (a3.trans b2) hCx
      rw [hL]
      nlinarith
    have hkh : ∀ (t : ℝ) (w : ℂ), k (t • w) = |t| * k w := by
      intro t w
      simp only [hk, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul]
      ring
    show k (T (H σ)) ≤ 0
    by_contra hpos
    push Not at hpos
    set δ := k (T (H σ)) with hδ
    have hopen : ∀ᶠ σ' in 𝓝 σ, δ / 2 < k (T (H σ')) := by
      have hc : Continuous (fun σ' => k (T (H σ'))) := by
        simp only [hk]
        have : Continuous (fun σ' => T (H σ')) := T.continuous.comp hHc
        fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by linarith))
    have hfreq := (mapClusterPt_iff_frequently.1 hσ) _ hopen
    have hyb : y ∈ Metric.ball (0 : ℝ²) r₀ := mem_ball_zero_iff.2 hyr
    have hdiff : HasFDerivAt (Z n) T y :=
      (((hZc n).differentiableOn one_ne_zero y hyb).differentiableAt
        (Metric.isOpen_ball.mem_nhds hyb)).hasFDerivAt
    set ε := δ / (2 * L * 4) with hε
    have hε0 : 0 < ε := by positivity
    have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hdiff).def hε0
    have hPt : Tendsto (fun r' => P r' - y) (𝓝 r) (𝓝 0) := by
      have := (hPc r hr).tendsto.sub_const y
      simpa [hy] using this
    have hev : ∀ᶠ r' in 𝓝[≠] r, k (T (H (slope g r r'))) ≤ δ / 2 := by
      have h1 : ∀ᶠ r' in 𝓝 r,
          ‖Z n (y + (P r' - y)) - Z n y - T (P r' - y)‖ ≤ ε * ‖P r' - y‖ := hPt.eventually hlo
      have h2 := (hPc r hr).tendsto.eventually (hconeE n)
      filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and (hIoo r hr))), self_mem_nhdsWithin] with
        r' ⟨e1, e2, e3⟩ hne
      have hne' : r ≠ r' := fun h => hne h.symm
      set s := slope g r r' with hs
      have hsub := hPsub r r' hne'
      rw [add_sub_cancel] at e1
      have hcone := e2 (hφr r' e3).2.1
      have hTs : T (P r' - y) = (r' - r) • T (H s) := by rw [hsub, map_smul]
      rw [hTs] at e1
      have hkD : k (Z n (P r') - Z n y) ≤ 0 := by simp only [hk]; linarith
      have hnorm : ‖P r' - y‖ ≤ |r' - r| * 4 := by
        rw [hsub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hHn s).trans (by linarith [hsl3 r hr r' e3]))
          (abs_nonneg _)
      have h4 := hkL ((r' - r) • T (H s)) (Z n (P r') - Z n y)
      rw [hkh, norm_sub_rev] at h4
      have hpos' : 0 < |r' - r| := abs_pos.2 (sub_ne_zero.2 hne)
      have h5 : |r' - r| * k (T (H s)) ≤ |r' - r| * (δ / 2) := by
        have h6 : ‖Z n (P r') - Z n y - (r' - r) • T (H s)‖ ≤ ε * (|r' - r| * 4) :=
          e1.trans (mul_le_mul_of_nonneg_left hnorm hε0.le)
        have h7 : L * ‖Z n (P r') - Z n y - (r' - r) • T (H s)‖ ≤ L * (ε * (|r' - r| * 4)) :=
          mul_le_mul_of_nonneg_left h6 hL0.le
        have e : L * (ε * (|r' - r| * 4)) = |r' - r| * (δ / 2) := by
          rw [hε]; field_simp
        linarith
      exact le_of_mul_le_mul_left h5 hpos'
    obtain ⟨r', h1, h2⟩ := (hfreq.and_eventually hev).exists
    have h1' : δ / 2 < k (T (H (slope g r r'))) := h1
    linarith
  -- two directions in all the cones coincide
  have huniq : ∀ r ∈ Set.Ioo 0 r₁, ∀ σ σ', (∀ n, κ n (P r) σ ≤ 0) → (∀ n, κ n (P r) σ' ≤ 0) →
      σ = σ' := by
    intro r hr σ σ' hσ hσ'
    obtain ⟨hyr, hyF, hyx⟩ := hφr r hr
    obtain ⟨hx0b, hxd, hstep, -, hinj⟩ := hpt (P r) hyr hyF hyx
    set y := P r with hy
    have hW0 : 0 ≤ (1 + c₁ / (7 * a)) * C₂ := by positivity
    have hpar := cocycle_parallel (T := fun n => fderiv ℝ (Z n) y) (x := fun n => (Z n y).re)
      (h := H σ) (h' := H σ') ha hc₁ hC₂ hC (fun n => (hxd n).1.le) (fun n => (hxd n).2)
      ((mul_le_mul_of_nonneg_left hx0b (by positivity)).trans hs1)
      ((mul_le_mul_of_nonneg_left hx0b hW0).trans hs2)
      ((mul_le_mul_of_nonneg_left hx0b hC).trans hs3)
      ((mul_le_mul_of_nonneg_left hx0b (by positivity)).trans hs4) hstep
      (fun n => by have := hσ n; simp only [hκ] at this; linarith)
      (fun n => by have := hσ' n; simp only [hκ] at this; linarith)
    set T₀ := fderiv ℝ (Z 0) y with hT₀
    have hCx : C * (Z 0 y).re ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hx0b hC).trans hs3
    have hX : (T₀ (H σ)).re ≠ 0 := by
      intro h0
      have hc := hσ 0
      simp only [hκ] at hc
      rw [← hT₀, h0, abs_zero, zero_add] at hc
      have hY : (T₀ (H σ)).im = 0 := by
        have h1 : |(T₀ (H σ)).im| ≤ C * (Z 0 y).re * |(T₀ (H σ)).im| := by linarith
        have h2 := mul_le_mul_of_nonneg_right hCx (abs_nonneg (T₀ (H σ)).im)
        exact abs_eq_zero.1 (by linarith [abs_nonneg (T₀ (H σ)).im])
      exact hH0 σ (hinj _ (Complex.ext h0 hY))
    have hcomb : T₀ ((T₀ (H σ')).re • H σ - (T₀ (H σ)).re • H σ') = 0 := by
      rw [map_sub, map_smul, map_smul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]; ring
      · simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, Complex.zero_im]; linarith
    have hv := hinj _ hcomb
    simp only [hH] at hv
    rw [hlin] at hv
    have hw : ((T₀ (H σ')).re : ℂ) * (ζ * (1 + (σ : ℂ) * Complex.I)) -
        ((T₀ (H σ)).re : ℂ) * (ζ * (1 + (σ' : ℂ) * Complex.I)) = 0 := by
      have := congrArg norm hv
      rwa [Map.norm_ofCplx, norm_zero, norm_eq_zero] at this
    have hw' : ((T₀ (H σ')).re : ℂ) * (1 + (σ : ℂ) * Complex.I) -
        ((T₀ (H σ)).re : ℂ) * (1 + (σ' : ℂ) * Complex.I) = 0 := by
      have : ζ * (((T₀ (H σ')).re : ℂ) * (1 + (σ : ℂ) * Complex.I) -
          ((T₀ (H σ)).re : ℂ) * (1 + (σ' : ℂ) * Complex.I)) = 0 := by rw [← hw]; ring
      exact (mul_eq_zero.1 this).resolve_left hζ0
    have hre := congrArg Complex.re hw'
    have him := congrArg Complex.im hw'
    simp at hre him
    have h3 : (T₀ (H σ)).re * (σ - σ') = 0 := by
      have e : (T₀ (H σ')).re = (T₀ (H σ)).re := by linarith
      rw [e] at him; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hX)
  -- the derivative of `g = r φ r`
  have hderiv : ∀ r ∈ Set.Ioo 0 r₁, HasDerivAt g (deriv g r) r ∧
      deriv g r ∈ Set.Icc (-3 : ℝ) 3 ∧ ∀ n, κ n (P r) (deriv g r) ≤ 0 := by
    intro r hr
    have hmem : ∀ᶠ r' in 𝓝[≠] r, slope g r r' ∈ Set.Icc (-3 : ℝ) 3 := by
      filter_upwards [nhdsWithin_le_nhds (hIoo r hr)] with r' hr'
      exact abs_le.1 (hsl3 r hr r' hr')
    obtain ⟨σ, hσI, hσc⟩ := isCompact_Icc.exists_mapClusterPt (Filter.tendsto_principal.2 hmem)
    have hcone := hcl r hr σ hσc
    have htend : Tendsto (slope g r) (𝓝[≠] r) (𝓝 σ) :=
      isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem fun σ' _ hc =>
        huniq r hr σ' σ (hcl r hr σ' hc) hcone
    have hd : HasDerivAt g σ r := hasDerivAt_iff_tendsto_slope.2 htend
    rw [hd.deriv]
    exact ⟨hd, hσI, hcone⟩
  -- its continuity: the cones are closed in the point and the direction
  have hcont : ∀ r ∈ Set.Ioo 0 r₁, ContinuousAt (deriv g) r := by
    intro r hr
    have hmem : ∀ᶠ r' in 𝓝 r, deriv g r' ∈ Set.Icc (-3 : ℝ) 3 := by
      filter_upwards [hIoo r hr] with r' hr' using (hderiv r' hr').2.1
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem fun σ _ hσ => ?_
    refine huniq r hr σ (deriv g r) (fun n => ?_) (hderiv r hr).2.2
    by_contra hpos
    push Not at hpos
    obtain ⟨hyr, -, -⟩ := hφr r hr
    have hyb : P r ∈ Metric.ball (0 : ℝ²) r₀ := mem_ball_zero_iff.2 hyr
    have hTc : ContinuousAt (fun r' => fderiv ℝ (Z n) (P r')) r :=
      (((hZc n).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
        (Metric.isOpen_ball.mem_nhds hyb)).comp (hPc r hr)
    have hZc' : ContinuousAt (fun r' => Z n (P r')) r :=
      (((hZc n).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyb))).comp (hPc r hr)
    have hΨ : ContinuousAt (fun p : ℝ × ℝ => κ n (P p.1) p.2) (r, σ) := by
      have hA : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (Z n) (P p.1)) (r, σ) :=
        ContinuousAt.comp (x := (r, σ)) (f := Prod.fst)
          (g := fun r' => fderiv ℝ (Z n) (P r')) hTc continuousAt_fst
      have hB : ContinuousAt (fun p : ℝ × ℝ => H p.2) (r, σ) :=
        hHc.continuousAt.comp continuousAt_snd
      have h1 : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (Z n) (P p.1) (H p.2)) (r, σ) :=
        hA.clm_apply hB
      have h2 : ContinuousAt (fun p : ℝ × ℝ => (Z n (P p.1)).re) (r, σ) :=
        Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (x := (r, σ)) (f := Prod.fst)
          (g := fun r' => Z n (P r')) hZc' continuousAt_fst)
      have h3 := Complex.continuous_im.continuousAt.comp h1
      have h4 := Complex.continuous_re.continuousAt.comp h1
      simp only [hκ]
      exact h3.abs.sub ((continuousAt_const.mul h2).mul (h4.abs.add h3.abs))
    have hev := hΨ.eventually (lt_mem_nhds hpos)
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hall⟩ := Filter.eventually_prod_iff.1 hev
    have hfreq := (mapClusterPt_iff_frequently.1 hσ) _ hpb
    obtain ⟨r', h1, h2, h3⟩ := (hfreq.and_eventually (hpa.and (hIoo r hr))).exists
    have h4 := hall h2 h1
    linarith [(hderiv r' h3).2.2 n]
  have hgC : ContDiffOn ℝ 1 g (Set.Ioo 0 r₁) := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) (f := g) isOpen_Ioo).2
      ⟨fun r hr => (hderiv r hr).1.differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 fun r hr => (hcont r hr).continuousWithinAt⟩
    simpa using h
  have hφC : ContDiffOn ℝ 1 φ (Set.Ioo 0 r₁) :=
    (hgC.div contDiffOn_id fun r hr => hr.1.ne').congr fun r hr => by
      show φ r = r * φ r / r
      rw [mul_div_cancel_left₀ _ hr.1.ne']
  refine ⟨hφC, fun r hr => ⟨(hderiv r hr).1, abs_le.2 (hderiv r hr).2.1, ?_⟩⟩
  have := (hderiv r hr).2.2 0
  simp only [hκ, hH] at this
  linarith

end Curve

/-! ## Second order at  -/

section SecondOrder

/-- **Second-order expansion from a second derivative at one point.** If `f 0 = 0`, `Df(0) = 0`,
`f` is differentiable near `0` and `Df` is differentiable at `0` with derivative `B`, then
`f x = ½ B(x, x) + o(‖x‖²)` (mean value inequality for `t ↦ f(t x) − (t²/2) B(x, x)`). -/
@[tmio T, powerlib_foundation] private theorem taylor2_at {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {B : E →L[ℝ] E →L[ℝ] G}
    (hf0 : f 0 = 0) (hd : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x) (hf1 : fderiv ℝ f 0 = 0)
    (hB : HasFDerivAt (fderiv ℝ f) B 0) :
    (fun x => f x - (1 / 2 : ℝ) • B x x) =o[𝓝 0] fun x => ‖x‖ ^ 2 := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hB).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and h1)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • x‖ < δ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δ := by rw [one_mul]; exact hx
  set g : ℝ → G := fun t => f (t • x) - (t ^ 2 / 2) • B x x with hg
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g
      (fderiv ℝ f (t • x) x - t • B x x) (Set.Icc 0 1) t := by
    intro t ht
    have hdt := (hball (by rw [dist_zero_right]; exact hseg t ht)).1
    have h2 : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f (t • x) x) t := by
      have := hdt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
      simp only [one_smul] at this
      exact this
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • B x x) (t • B x x) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).smul_const (B x x)
      convert this using 2; ring
    exact (h2.sub h3).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (t • x) x - t • B x x‖ ≤ ε * ‖x‖ ^ 2 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have h4 := (hball (by rw [dist_zero_right]; exact hseg t ht')).2
    rw [zero_add, hf1, sub_zero] at h4
    have e : fderiv ℝ f (t • x) x - t • B x x = (fderiv ℝ f (t • x) - B (t • x)) x := by
      rw [map_smul]; simp
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ f (t • x) - B (t • x)‖ * ‖x‖ ≤ ε * ‖t • x‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ ≤ ε * ‖x‖ * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε.le) (norm_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg ht'.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
      _ = ε * ‖x‖ ^ 2 := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 (by simp)
  simp only [hg, one_smul, zero_smul, hf0, one_pow, zero_pow two_ne_zero, zero_div,
    sub_zero, sub_self, mul_one] at this
  rw [Real.norm_of_nonneg (by positivity)]
  convert this using 3


/-- **The limit of `φ'` from the cone at time `0`.** Along `r → 0⁺`, let `φ = O(r)` with
`φ r / r → −½ Im(ζ̄ q)`, `|σ| ≤ 3`, `u = r ζ (1 + iφ) + e`, `v = ζ (1 + iσ) + D` with
`e = (r²/2) q + o(r²)` and `D = r q + r σ q' + o(r)`, and the cone
`|Im(ξ u v)| ≤ K ‖u‖² ‖ξ u v‖` (`ξ ζ = ζ̄`, `‖ζ‖ = 1`). Then `(σ − φ)/r → −½ Im(ζ̄ q)`: first
`φ + σ = O(r)`, then `r (φ + σ) + (3/2) r² Im(ζ̄ q) = o(r²)`. -/
@[tmio T, powerlib_foundation] private theorem slope_alg {φ σ : ℝ → ℝ} {u v e D : ℝ → ℂ}
    {ζ ξ q q' : ℂ} {K : ℝ}
    (hζ : ‖ζ‖ = 1) (hξ : ξ * ζ = conj ζ)
    (hφ : (fun r => φ r) =O[𝓝[>] 0] fun r => r)
    (hφlim : Tendsto (fun r => φ r / r) (𝓝[>] 0) (𝓝 (-((conj ζ * q).im / 2))))
    (hσ : ∀ᶠ r in 𝓝[>] (0 : ℝ), |σ r| ≤ 3)
    (huv : ∀ᶠ r in 𝓝[>] (0 : ℝ), u r = r * ζ * (1 + φ r * Complex.I) + e r ∧
      v r = ζ * (1 + σ r * Complex.I) + D r)
    (he : (fun r => e r - ((r ^ 2 / 2 : ℝ) : ℂ) * q) =o[𝓝[>] 0] fun r => r ^ 2)
    (hD : (fun r => D r - (r : ℂ) * q - ((r * σ r : ℝ) : ℂ) * q') =o[𝓝[>] 0] fun r => r)
    (hcone : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(ξ * (u r * v r)).im| ≤ K * ‖u r‖ ^ 2 * ‖ξ * (u r * v r)‖) :
    Tendsto (fun r => (σ r - φ r) / r) (𝓝[>] 0) (𝓝 (-((conj ζ * q).im / 2))) := by
  set l := 𝓝[>] (0 : ℝ) with hl
  set m := (conj ζ * q).im with hm
  have hcz : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  have hpos : ∀ᶠ r in l, 0 < r := self_mem_nhdsWithin
  have hr0 : Tendsto (fun r : ℝ => r) l (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr1 : (fun r : ℝ => r) =O[l] fun _ => (1 : ℝ) := hr0.isBigO_one ℝ
  have hr32 : (fun r : ℝ => r ^ 3) =o[l] fun r => r ^ 2 :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).mono nhdsWithin_le_nhds
  have hr21 : (fun r : ℝ => r ^ 2) =O[l] fun r => r :=
    ((isBigO_refl (fun r : ℝ => r) l).mul hr1).congr (fun r => by ring) (fun r => by ring)
  have hcast : ∀ f : ℝ → ℝ, (fun r => (f r : ℂ)) =O[l] f :=
    fun f => isBigO_of_le _ fun r => by rw [Complex.norm_real]
  have hc : (fun r : ℝ => (r : ℂ)) =O[l] fun r => r := hcast fun r => r
  have hK : ∀ c : ℂ, (fun _ : ℝ => c) =O[l] fun _ => (1 : ℝ) := fun c => isBigO_const_one ℝ c l
  have hφ0 : Tendsto φ l (𝓝 0) := hφ.trans_tendsto hr0
  have hφ1 : ∀ᶠ r in l, |φ r| ≤ 1 := by
    have := hφ0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with r hr
    simpa [Metric.mem_closedBall, Real.dist_eq] using hr
  have hP : (fun r => 1 + (φ r : ℂ) * Complex.I) =O[l] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hφ1] with r hr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_one]
    linarith
  have hQ : (fun r => 1 + (σ r : ℂ) * Complex.I) =O[l] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [hσ] with r hr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_one]
    linarith
  have hσ1 : (fun r => σ r) =O[l] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 3 ?_
    filter_upwards [hσ] with r hr
    simpa using hr
  -- crude sizes
  have hq2 : (fun r => ((r ^ 2 / 2 : ℝ) : ℂ) * q) =O[l] fun r => r ^ 2 := by
    refine IsBigO.of_bound ‖q‖ ?_
    filter_upwards with r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg q, sq_nonneg r]
  have he' : e =O[l] fun r => r ^ 2 :=
    (he.isBigO.add hq2).congr (fun r => by ring) (fun r => rfl)
  have hD' : D =O[l] fun r => r := by
    have h1 : (fun r => (r : ℂ) * q) =O[l] fun r => r :=
      (hc.mul (hK q)).congr_right fun r => by ring
    have h2 : (fun r => ((r * σ r : ℝ) : ℂ) * q') =O[l] fun r => r :=
      (((hcast _).trans (isBigO_refl _ _ |>.mul hσ1)).mul (hK q')).congr_right
        fun r => by ring
    exact ((hD.isBigO.add h1).add h2).congr (fun r => by ring) (fun r => rfl)
  have hu' : u =O[l] fun r => r := by
    have h1 : (fun r => (r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) =O[l] fun r => r :=
      ((hc.mul (hK ζ)).mul hP).congr_right fun r => by ring
    refine ((h1.add (he'.trans hr21))).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [huv] with r h
    rw [h.1]
  have hv' : v =O[l] fun _ => (1 : ℝ) := by
    have h1 : (fun r => ζ * (1 + (σ r : ℂ) * Complex.I)) =O[l] fun _ => (1 : ℝ) :=
      ((hK ζ).mul hQ).congr_right fun r => by ring
    refine ((h1.add (hD'.trans hr1))).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [huv] with r h
    rw [h.2]
  have hX : (fun r => ξ * (u r * v r)) =O[l] fun r => r :=
    ((hK ξ).mul (hu'.mul hv')).congr_right fun r => by ring
  have hImX : (fun r => (ξ * (u r * v r)).im) =o[l] fun r => r ^ 2 := by
    have h1 : (fun r => (ξ * (u r * v r)).im) =O[l]
        fun r => ‖u r‖ ^ 2 * ‖ξ * (u r * v r)‖ := by
      refine IsBigO.of_bound |K| ?_
      filter_upwards [hcone] with r h
      rw [Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖u r‖ ^ 2 * ‖ξ * (u r * v r)‖)]
      refine h.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    have h2 := (hu'.norm_left.pow 2).mul hX.norm_left
    exact (h1.trans h2).trans_isLittleO (hr32.congr_left fun r => by ring)
  -- the identity
  set P : ℝ → ℂ := fun r => 1 + (φ r : ℂ) * Complex.I with hPdef
  set Q : ℝ → ℂ := fun r => 1 + (σ r : ℂ) * Complex.I with hQdef
  set D₀ : ℝ → ℂ := fun r => D r - (r : ℂ) * q - ((r * σ r : ℝ) : ℂ) * q' with hD₀
  have hid : ∀ᶠ r in l, ξ * (u r * v r) - (r : ℂ) * P r * Q r =
      (r : ℂ) * conj ζ * P r * D r + conj ζ * Q r * e r + ξ * e r * D r := by
    filter_upwards [huv] with r h
    rw [h.1, h.2]
    simp only [hPdef, hQdef]
    linear_combination (ζ * (r : ℂ) * P r * Q r + (r : ℂ) * P r * D r + Q r * e r) * hξ +
      (r : ℂ) * P r * Q r * hcz
  have hImPQ : ∀ r : ℝ, ((r : ℂ) * P r * Q r).im = r * (φ r + σ r) := by
    intro r
    simp only [hPdef, hQdef, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    ring
  have hIm : ∀ z : ℝ → ℂ, (fun r => (z r).im) =O[l] z :=
    fun z => isBigO_of_le _ fun r => by
      rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
  -- stage 1: `φ + σ = O(r)`, hence `σ = O(r)`
  have hY1 : (fun r => (r : ℂ) * conj ζ * P r * D r + conj ζ * Q r * e r + ξ * e r * D r)
      =O[l] fun r => r ^ 2 := by
    have t1 : (fun r => (r : ℂ) * conj ζ * P r * D r) =O[l] fun r => r ^ 2 :=
      (((hc.mul (hK (conj ζ))).mul hP).mul hD').congr_right fun r => by ring
    have t2 : (fun r => conj ζ * Q r * e r) =O[l] fun r => r ^ 2 :=
      (((hK (conj ζ)).mul hQ).mul he').congr_right fun r => by ring
    have t3 : (fun r => ξ * e r * D r) =O[l] fun r => r ^ 2 :=
      ((((hK ξ).mul he').mul hD').congr_right (g₂ := fun r => r ^ 3) fun r => by ring).trans
        hr32.isBigO
    exact (t1.add t2).add t3
  have hs : (fun r => r * (φ r + σ r)) =O[l] fun r => r ^ 2 := by
    have h1 := hImX.isBigO.sub ((hIm _).trans hY1)
    refine h1.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [hid] with r h
    rw [← h, Complex.sub_im, hImPQ]; ring
  have hs' : (fun r => φ r + σ r) =O[l] fun r => r := by
    obtain ⟨c, hcb⟩ := hs.bound
    refine IsBigO.of_bound c ?_
    filter_upwards [hcb, hpos] with r h hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_of_pos (pow_pos hr 2),
      pow_two] at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    exact le_of_mul_le_mul_left (by nlinarith : r * |φ r + σ r| ≤ r * (c * r)) hr
  have hσO : (fun r => σ r) =O[l] fun r => r :=
    (hs'.sub hφ).congr_left fun r => by ring
  -- stage 2
  have hY2 : (fun r => (r : ℂ) * conj ζ * P r * D r + conj ζ * Q r * e r + ξ * e r * D r -
      ((3 / 2 * r ^ 2 : ℝ) : ℂ) * (conj ζ * q)) =o[l] fun r => r ^ 2 := by
    have o1 : (fun r => (r : ℂ) * conj ζ * P r * D₀ r) =o[l] fun r => r ^ 2 :=
      (((hc.mul (hK (conj ζ))).mul hP).mul_isLittleO hD).congr_right fun r => by ring
    have o2 : (fun r => conj ζ * (e r - ((r ^ 2 / 2 : ℝ) : ℂ) * q)) =o[l] fun r => r ^ 2 :=
      ((hK (conj ζ)).mul_isLittleO he).congr_right fun r => by ring
    have b1 : (fun r => (r : ℂ) * conj ζ * (φ r : ℂ) * Complex.I * (r : ℂ) * q) =O[l]
        fun r => r ^ 3 :=
      (((((hc.mul (hK (conj ζ))).mul (hcast φ |>.trans hφ)).mul (hK Complex.I)).mul
        hc).mul (hK q)).congr_right fun r => by ring
    have b2 : (fun r => (r : ℂ) * conj ζ * P r * ((r * σ r : ℝ) : ℂ) * q') =O[l]
        fun r => r ^ 3 :=
      ((((hc.mul (hK (conj ζ))).mul hP).mul
        ((hcast _).trans ((isBigO_refl (fun r : ℝ => r) l).mul hσO))).mul (hK q')).congr_right
        fun r => by ring
    have b3 : (fun r => conj ζ * (σ r : ℂ) * Complex.I * e r) =O[l] fun r => r ^ 3 :=
      ((((hK (conj ζ)).mul ((hcast _).trans hσO)).mul (hK Complex.I)).mul
        he').congr_right fun r => by ring
    have b4 : (fun r => ξ * e r * D r) =O[l] fun r => r ^ 3 :=
      (((hK ξ).mul he').mul hD').congr_right fun r => by ring
    have hb := (((b1.add b2).add b3).add b4).trans_isLittleO hr32
    refine ((o1.add o2).add hb).congr' (Eventually.of_forall fun r => ?_)
      (EventuallyEq.refl _ _)
    simp only [hD₀, hPdef, hQdef]
    push_cast
    ring
  have hW : (fun r => r * (φ r + σ r) + 3 / 2 * r ^ 2 * m) =o[l] fun r => r ^ 2 := by
    have h1 := hImX.sub ((hIm _).trans_isLittleO hY2)
    refine h1.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [hid] with r h
    rw [← h]
    simp only [Complex.sub_im, hImPQ, hm]
    rw [Complex.im_ofReal_mul]
    ring
  have hT := hW.tendsto_div_nhds_zero
  have hT2 : Tendsto (fun r => (φ r + σ r) / r + 3 / 2 * m) l (𝓝 0) := by
    refine hT.congr' ?_
    filter_upwards [hpos] with r hr
    field_simp
  have h3 := (hT2.sub (hφlim.const_mul 2)).sub_const (3 / 2 * m)
  have e : (0 : ℝ) - 2 * -(m / 2) - 3 / 2 * m = -(m / 2) := by ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [hpos] with r hr
  field_simp
  ring


end SecondOrder

/-! ## The main theorem -/

section Main

set_option maxHeartbeats 8000000 in
/-- **The fast curve is `C¹` on `(0, r₁)`, and `C¹` up to `0` under a second derivative of `U` at
`0`.** In the setting of `resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`, `F`, `U`
continuous, the Lipschitz hypotheses on the remainders), assume further that `F` and `U` are `C¹`
on a ball around `0`. Then for small `r₁` and every fast half-ray `ℝ₊ ζ` (`η ζ⁴ = 1`) the fast set
meets the segments `r ζ (1 + iτ)`, `|τ| ≤ 1`, exactly at `τ = φ r` (`0 < r < r₁`), with `φ` of
class `C¹` on `(0, r₁)` and `φ 0 = 0`. If moreover `x ↦ D(U − cplx)(x)` is differentiable at `0`
with derivative `B`, then `φ' r → −½ Im(ζ̄ B(ζ, ζ))` as `r → 0⁺` and `φ` is `C¹` on `[0, r₁)`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_contDiff {F : ℝ² → ℝ²}
    {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    (hF1 : ∃ ρ > 0, ContDiffOn ℝ 1 F (Metric.ball 0 ρ))
    (hU1 : ∃ ρ > 0, ContDiffOn ℝ 1 U (Metric.ball 0 ρ)) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r)) ∧
      ContDiffOn ℝ 1 φ (Set.Ioo 0 r₁) ∧
      ∀ B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℂ, HasFDerivAt (fderiv ℝ (fun x => U x - Map.cplx x)) B 0 →
        Tendsto (deriv φ) (𝓝[>] 0)
          (𝓝 (-((conj ζ * B (Map.ofCplx ζ) (Map.ofCplx ζ)).im / 2))) ∧
        ContDiffOn ℝ 1 φ (Set.Ico 0 r₁) := by
  obtain ⟨r₁s, hr₁s, hcurve⟩ := resonance14_fast_curve hμ h4 hUx hD hFx hl hdc hΛ hFc hUc hDL hUL
  obtain ⟨r₂, hr₂, Cτ, hτ⟩ := fast_tau_rate hμ h4 hUx hD hFx hl hdc hΛ
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  obtain ⟨K₁, hK₁⟩ := hD.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hK₀.and hK₁)
  obtain ⟨K₃, ρ₃, hρ₃, hDL'⟩ := hDL
  obtain ⟨K₄, ρ₄, hρ₄, hUL'⟩ := hUL
  obtain ⟨ρF, hρF, hF1'⟩ := hF1
  obtain ⟨ρU, hρU, hU1'⟩ := hU1
  set ρ := min (min ε ρF) (min (min ρ₃ ρ₄) ρU) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hε hρF) (lt_min (lt_min hρ₃ hρ₄) hρU)
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρFl : ρ ≤ ρF := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ ρ₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ρ₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρUl : ρ ≤ ρU := (min_le_right _ _).trans (min_le_right _ _)
  have hbρ : ∀ x : ℝ², ‖x‖ < ρ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2 ∧
      ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K₁ * ‖x‖ ^ 6 := fun x hx => by
    have hxε : dist x 0 < ε := by
      rw [dist_zero_right]; exact hx.trans_le hρε
    obtain ⟨h1, h2⟩ := hball hxε
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨r₀, hr₀, a, ha, c₁, hc₁, C₂, hC₂, C, hC, hs1, hs2, hs3, hs4, hfr⟩ :=
    frame_setup hμ h4 hUx hD hFx hl hdc hΛ hρ0 (fun x hx => (hbρ x hx).1)
      (fun x hx => (hbρ x hx).2)
      (fun x x' hx hx' => hDL' x x' (hx.trans_le hρ3) (hx'.trans_le hρ3))
      (fun x x' hx hx' => hUL' x x' (hx.trans_le hρ4) (hx'.trans_le hρ4))
      (hF1'.mono (Metric.ball_subset_ball hρFl)) (hU1'.mono (Metric.ball_subset_ball hρUl))
  set r₁ := min (min r₁s r₂) (min (r₀ / 2) (min (ρ / 2)
    (min (1 / (32 * |K₀| + 32)) (1 / (2 * |Cτ| + 2))))) with hr₁def
  have hr₁ : 0 < r₁ := lt_min (lt_min hr₁s hr₂) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have hrs : ∀ r ∈ Set.Ioo 0 r₁, r < r₁s ∧ r < r₂ ∧ r < r₀ / 2 ∧ r < ρ / 2 ∧
      r * (32 * |K₀| + 32) ≤ 1 ∧ r * (2 * |Cτ| + 2) ≤ 1 := by
    intro r hr
    have h1 := hr.2
    simp only [hr₁def, lt_min_iff] at h1
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h1
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)] at h5; rw [mul_comm] at h5; linarith
    · rw [lt_div_iff₀ (by positivity)] at h6; rw [mul_comm] at h6; linarith
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, hφc, hφL, -, -, ⟨Cφ, hCφ⟩, -, hφchar⟩ := hcurve ζ hζ
  have hc0 : c ≠ 0 := fun h => by
    rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    have hηn : ‖μ ^ 2 * conj c / d‖ = 1 := by
      rw [norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
        div_self (norm_ne_zero_iff.2 hc0)]
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ξ := (ζ ^ 2)⁻¹ with hξdef
  have hξ : ‖ξ‖ = 1 := by rw [hξdef, norm_inv, norm_pow, hζn, one_pow, inv_one]
  have hξζ : ξ * ζ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hζ0)
  have hξζc : ξ * ζ = conj ζ := by
    have h1 : conj ζ * ζ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
    calc ξ * ζ = ξ * ζ * (conj ζ * ζ) := by rw [h1, mul_one]
      _ = (ξ * ζ ^ 2) * conj ζ := by ring
      _ = conj ζ := by rw [hξζ, one_mul]
  set P : ℝ → ℝ² := fun r => Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)) with hPdef
  have hφI : ∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] (P r))) ≤
        lam * quartic (-c / d) (U (F^[j] (P r))) := by
    intro r hr
    have hr' : r ∈ Set.Ioo 0 r₁s := ⟨hr.1, (hrs r hr).1⟩
    obtain ⟨hm, hiff⟩ := hφchar r hr'
    exact ⟨hm, (hiff (φ r) hm).2 rfl⟩
  have hPn : ∀ r ∈ Set.Ioo 0 r₁, ‖P r‖ ≤ 2 * r := by
    intro r hr
    have hτ1 : |φ r| ≤ 1 := abs_le.2 (hφI r hr).1
    simp only [hPdef]
    rw [Map.norm_ofCplx, norm_mul, norm_mul, hζn, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, mul_one]
    have := norm_add_le (1 : ℂ) ((φ r : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at this
    nlinarith [hr.1]
  have hφs : ∀ r ∈ Set.Ioo 0 r₁, |φ r| ≤ 1 / 2 := by
    intro r hr
    obtain ⟨h1, h2, -, -, -, h6⟩ := hrs r hr
    have := (hτ ζ hζ r hr.1 h2 (φ r) (hφI r hr).1 (hφI r hr).2).2
    have h7 : Cτ * r ≤ |Cτ| * r := mul_le_mul_of_nonneg_right (le_abs_self _) hr.1.le
    nlinarith [abs_nonneg Cτ, hr.1]
  have hZ0 : ∀ y, frameZ F U μ ξ 0 y = ξ * U y ^ 2 := fun y => by
    simp [frameZ]
  have hre : ∀ r ∈ Set.Ioo 0 r₁, 0 < (frameZ F U μ ξ 0 (P r)).re := by
    intro r hr
    obtain ⟨-, -, -, h4', h5, -⟩ := hrs r hr
    have hPρ : ‖P r‖ < ρ := by linarith [hPn r hr]
    set w : ℂ := (r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I) with hw
    set e := U (P r) - w with he
    have hcw : Map.cplx (P r) = w := Map.cplx_ofCplx _
    have hen : ‖e‖ ≤ 4 * |K₀| * r ^ 2 := by
      have h1 := (hbρ (P r) hPρ).1
      rw [hcw] at h1
      have h2 : ‖P r‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hPn r hr) 2
      calc ‖e‖ ≤ K₀ * ‖P r‖ ^ 2 := h1
        _ ≤ |K₀| * (2 * r) ^ 2 := mul_le_mul (le_abs_self _) h2 (by positivity) (abs_nonneg _)
        _ = 4 * |K₀| * r ^ 2 := by ring
    have hwn : ‖w‖ ≤ 2 * r := by
      have := hPn r hr; simp only [hPdef, Map.norm_ofCplx] at this; exact this
    have hU : U (P r) = w + e := by rw [he]; ring
    rw [hZ0, hU]
    have hmain : (ξ * w ^ 2).re = r ^ 2 * (1 - φ r ^ 2) := by
      have : ξ * w ^ 2 = (r : ℂ) ^ 2 * (1 + (φ r : ℂ) * Complex.I) ^ 2 := by
        rw [hw]; linear_combination ((r : ℂ) ^ 2 * (1 + (φ r : ℂ) * Complex.I) ^ 2) * hξζ
      rw [this]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im]
      ring
    have hrest : ‖ξ * (2 * w * e + e ^ 2)‖ ≤ 16 * (|K₀| * r) * r ^ 2 +
        16 * (|K₀| * r) ^ 2 * r ^ 2 := by
      rw [norm_mul, hξ, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      have h1 : 2 * ‖w‖ * ‖e‖ ≤ 2 * (2 * r) * (4 * |K₀| * r ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwn (by norm_num)) hen (norm_nonneg _)
          (by linarith [hr.1])
      have h2 : ‖e‖ ^ 2 ≤ (4 * |K₀| * r ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hen 2
      nlinarith
    have hsplit : ξ * (w + e) ^ 2 = ξ * w ^ 2 + ξ * (2 * w * e + e ^ 2) := by ring
    rw [hsplit, Complex.add_re, hmain]
    have hre' := Complex.abs_re_le_norm (ξ * (2 * w * e + e ^ 2))
    have hk : |K₀| * r ≤ 1 / 32 := by nlinarith [abs_nonneg K₀, hr.1]
    have hk0 : 0 ≤ |K₀| * r := by have := hr.1; positivity
    have hφ2 : φ r ^ 2 ≤ 1 / 4 := by
      have := hφs r hr; nlinarith [abs_nonneg (φ r), sq_abs (φ r)]
    have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
    have h7 := abs_le.1 hre'
    have h5 : 16 * (|K₀| * r) * r ^ 2 + 16 * (|K₀| * r) ^ 2 * r ^ 2 ≤ (1 / 2 + 1 / 64) * r ^ 2 := by
      have h8 : 16 * (|K₀| * r) ≤ 1 / 2 := by linarith
      have h9 : 16 * (|K₀| * r) ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith
    have h6 : 3 / 4 * r ^ 2 ≤ r ^ 2 * (1 - φ r ^ 2) := by nlinarith
    linarith [h7.1, hrest]
  obtain ⟨hZc, hpt⟩ := hfr ζ hζ
  have hsub : Set.Ioo 0 r₁ ⊆ Set.Ioo 0 r₁s := fun r hr => ⟨hr.1, (hrs r hr).1⟩
  obtain ⟨hC1, hcone⟩ := curve_c1 (Z := frameZ F U μ ξ)
    (Fs := {y | ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
      lam * quartic (-c / d) (U (F^[j] y))}) ha hc₁ hC₂ hC hs1 hs2 hs3 hs4 hζn hZc
    (fun y hy hF hx => hpt y hy hF hx) (hφc.mono hsub) (hφL.mono hsub)
    (fun r hr => ⟨by linarith [hPn r hr, (hrs r hr).2.2.1], (hφI r hr).2, hre r hr⟩)
  -- the curve, extended by `0` at `0`
  set ψ : ℝ → ℝ := Function.update φ 0 0 with hψ
  have hψr : ∀ r, r ≠ 0 → ψ r = φ r := fun r hr => Function.update_of_ne hr _ _
  have hψφ : ∀ r ∈ Set.Ioo 0 r₁, ψ =ᶠ[𝓝 r] φ := fun r hr => by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr' using hψr r' hr'.1.ne'
  have hψC1 : ContDiffOn ℝ 1 ψ (Set.Ioo 0 r₁) := hC1.congr fun r hr => hψr r hr.1.ne'
  refine ⟨ψ, Function.update_self _ _ _, fun r hr => ?_, hψC1, fun B hB2 => ?_⟩
  · rw [hψr r hr.1.ne']; exact hφchar r (hsub hr)
  -- `E = U − cplx` and its derivatives
  set E : ℝ² → ℂ := fun x => U x - Map.cplx x with hEdef
  set L : ℝ² →L[ℝ] ℂ :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℂ) with hLdef
  have hLx : ∀ x, L x = Map.cplx x := fun x => by
    have h := Map.cplx_ofCplx (Complex.orthonormalBasisOneI.repr.symm x)
    rw [Map.ofCplx, LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]; rfl
  have hLd : ∀ y, HasFDerivAt Map.cplx L y := fun y =>
    L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x => (hLx x).symm)
  have hUd : ∀ y : ℝ², ‖y‖ < ρ → HasFDerivAt U (fderiv ℝ U y) y := fun y hy => by
    have hyb : y ∈ Metric.ball (0 : ℝ²) ρU := mem_ball_zero_iff.2 (hy.trans_le hρUl)
    exact ((hU1'.differentiableOn one_ne_zero y hyb).differentiableAt
      (Metric.isOpen_ball.mem_nhds hyb)).hasFDerivAt
  have hEd : ∀ y : ℝ², ‖y‖ < ρ → HasFDerivAt E (fderiv ℝ U y - L) y :=
    fun y hy => (hUd y hy).sub (hLd y)
  have hE0 : E 0 = 0 := by
    have h := (hbρ 0 (by rw [norm_zero]; exact hρ0)).1
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hE1 : HasFDerivAt E (0 : ℝ² →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (hUx.trans_isLittleO (isLittleO_norm_pow_id (E' := ℝ²) one_lt_two)).congr_left
      fun x => ?_
    rw [zero_add, hE0, sub_zero, _root_.zero_apply, sub_zero]
  have hEdev : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ E x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) hρ0] with x hx
    exact (hEd x (mem_ball_zero_iff.1 hx)).differentiableAt
  have hT2 := taylor2_at hE0 hEdev hE1.fderiv hB2
  have hDE : (fun x => fderiv ℝ E x - B x) =o[𝓝 0] fun x => x := by
    refine (hasFDerivAt_iff_isLittleO_nhds_zero.1 hB2).congr_left fun x => ?_
    rw [zero_add, hE1.fderiv, sub_zero]
  -- the slope `φ r / r → −½ Im(ζ̄ B(ζ, ζ))`
  set z₁ := Map.ofCplx ζ with hz₁
  set z₂ := Map.ofCplx (ζ * Complex.I) with hz₂
  have hz₂n : ‖z₂‖ = 1 := by rw [hz₂, Map.norm_ofCplx, norm_mul, hζn, Complex.norm_I, one_mul]
  have hBh : (fun x => U x - Map.cplx x - ((1 / 2 : ℝ) • B) x x) =o[𝓝 0]
      fun x => ‖x‖ ^ 2 :=
    hT2.congr_left fun x => by
      rw [_root_.smul_apply, _root_.smul_apply]
  obtain ⟨hφlim0, -⟩ := resonance14_fast_curve_slope hμ h4 hUx hD hFx hl hdc hΛ
    ((1 / 2 : ℝ) • B) hBh hζ hr₁ hφI
  have hφlim : Tendsto (fun r => φ r / r) (𝓝[>] 0) (𝓝 (-((conj ζ * B z₁ z₁).im / 2))) := by
    convert hφlim0 using 3
    rw [_root_.smul_apply, _root_.smul_apply, Complex.real_smul,
      Complex.mul_im, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    simp
    ring
  -- the functions of `r` along the curve
  set σ : ℝ → ℝ := deriv (fun r => r * φ r) with hσdef
  set W : ℝ → ℝ² := fun r => Map.ofCplx (ζ * (1 + (σ r : ℂ) * Complex.I)) with hWdef
  have hWdec : ∀ r, W r = z₁ + σ r • z₂ := fun r => by
    have h := ofCplx_segment 1 (σ r) ζ
    simp only [Complex.ofReal_one, one_mul, one_smul] at h
    exact h
  have hPdec : ∀ r, P r = r • z₁ + (r * φ r) • z₂ := fun r => ofCplx_segment r (φ r) ζ
  have hIl : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 r₁ := Ioo_mem_nhdsGT hr₁
  have hσ3 : ∀ r ∈ Set.Ioo 0 r₁, |σ r| ≤ 3 := fun r hr => (hcone r hr).2.1
  have hWn : ∀ r ∈ Set.Ioo 0 r₁, ‖W r‖ ≤ 4 := by
    intro r hr
    simp only [hWdef]
    rw [Map.norm_ofCplx, norm_mul, hζn, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [hσ3 r hr]
  have hφC : ∀ r ∈ Set.Ioo 0 r₁, |φ r| ≤ |Cφ| * r := fun r hr =>
    (hCφ r (hsub hr)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.1.le)
  have hPO : P =O[𝓝[>] 0] fun r => r := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hIl] with r hr
    rw [Real.norm_of_nonneg hr.1.le]; exact hPn r hr
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) :=
    hPO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hr32 : (fun r : ℝ => r ^ 3) =o[𝓝[>] 0] fun r => r ^ 2 :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).mono nhdsWithin_le_nhds
  have hr21 : (fun r : ℝ => r ^ 2) =o[𝓝[>] 0] fun r => r := by
    have := (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 2)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [pow_one] using this
  have he : (fun r => E (P r) - ((r ^ 2 / 2 : ℝ) : ℂ) * B z₁ z₁) =o[𝓝[>] 0]
      fun r => r ^ 2 := by
    have h1 : (fun r => E (P r) - (1 / 2 : ℝ) • B (P r) (P r)) =o[𝓝[>] 0] fun r => r ^ 2 :=
      (hT2.comp_tendsto hP0).trans_isBigO (hPO.norm_left.pow 2)
    have h2 : (fun r => (1 / 2 : ℝ) • B (P r) (P r) - ((r ^ 2 / 2 : ℝ) : ℂ) * B z₁ z₁)
        =O[𝓝[>] 0] fun r => r ^ 3 := by
      refine IsBigO.of_bound (3 / 2 * ‖B‖ * |Cφ|) ?_
      filter_upwards [hIl] with r hr
      have hid : (1 / 2 : ℝ) • B (P r) (P r) - ((r ^ 2 / 2 : ℝ) : ℂ) * B z₁ z₁ =
          (1 / 2 : ℝ) • (B ((r * φ r) • z₂) (P r) + B (r • z₁) ((r * φ r) • z₂)) := by
        rw [hPdec r]
        simp only [map_add, map_smul, _root_.add_apply,
          _root_.smul_apply, Complex.real_smul]
        push_cast
        ring
      rw [hid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by have := hr.1; positivity)]
      have hδ : ‖(r * φ r) • z₂‖ ≤ |Cφ| * r ^ 2 := by
        rw [norm_smul, hz₂n, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        have := hφC r hr
        nlinarith [hr.1]
      have hrz : ‖r • z₁‖ = r := by
        rw [norm_smul, hz₁, Map.norm_ofCplx, hζn, mul_one, Real.norm_of_nonneg hr.1.le]
      have b1 := B.le_opNorm₂ ((r * φ r) • z₂) (P r)
      have b2 := B.le_opNorm₂ (r • z₁) ((r * φ r) • z₂)
      have hB0 := norm_nonneg B
      have hPr := hPn r hr
      have b3 : ‖B‖ * ‖(r * φ r) • z₂‖ * ‖P r‖ ≤ ‖B‖ * (|Cφ| * r ^ 2) * (2 * r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ hB0) hPr (norm_nonneg _) (by positivity)
      have b4 : ‖B‖ * ‖r • z₁‖ * ‖(r * φ r) • z₂‖ ≤ ‖B‖ * r * (|Cφ| * r ^ 2) := by
        rw [hrz]; exact mul_le_mul_of_nonneg_left hδ (by have := hr.1; positivity)
      have := norm_add_le (B ((r * φ r) • z₂) (P r)) (B (r • z₁) ((r * φ r) • z₂))
      nlinarith
    exact (h1.add (h2.trans_isLittleO hr32)).congr_left fun r => by ring
  have hD : (fun r => fderiv ℝ E (P r) (W r) - (r : ℂ) * B z₁ z₁ -
      ((r * σ r : ℝ) : ℂ) * B z₁ z₂) =o[𝓝[>] 0] fun r => r := by
    have h1 : (fun r => (fderiv ℝ E (P r) - B (P r)) (W r)) =o[𝓝[>] 0] fun r => r := by
      have h0 := (hDE.comp_tendsto hP0).trans_isBigO hPO
      refine IsBigO.trans_isLittleO ?_ h0
      refine IsBigO.of_bound 4 ?_
      filter_upwards [hIl] with r hr
      refine ((fderiv ℝ E (P r) - B (P r)).le_opNorm (W r)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hWn r hr) (norm_nonneg _)
    have h2 : (fun r => B ((r * φ r) • z₂) (W r)) =O[𝓝[>] 0] fun r => r ^ 2 := by
      refine IsBigO.of_bound (4 * ‖B‖ * |Cφ|) ?_
      filter_upwards [hIl] with r hr
      rw [Real.norm_of_nonneg (by have := hr.1; positivity)]
      have hδ : ‖(r * φ r) • z₂‖ ≤ |Cφ| * r ^ 2 := by
        rw [norm_smul, hz₂n, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        have := hφC r hr
        nlinarith [hr.1]
      have b1 := B.le_opNorm₂ ((r * φ r) • z₂) (W r)
      have b3 : ‖B‖ * ‖(r * φ r) • z₂‖ * ‖W r‖ ≤ ‖B‖ * (|Cφ| * r ^ 2) * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδ (norm_nonneg B)) (hWn r hr) (norm_nonneg _)
          (by positivity)
      nlinarith
    refine (h1.add (h2.trans_isLittleO hr21)).congr_left fun r => ?_
    rw [_root_.sub_apply]
    generalize fderiv ℝ E (P r) = T
    rw [hPdec r, hWdec r]
    simp only [map_add, map_smul, _root_.add_apply,
      _root_.smul_apply, Complex.real_smul]
    push_cast
    ring
  -- the cone at time `0`, in terms of `U`
  have huv : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      U (P r) = r * ζ * (1 + φ r * Complex.I) + E (P r) ∧
      fderiv ℝ U (P r) (W r) = ζ * (1 + σ r * Complex.I) + fderiv ℝ E (P r) (W r) := by
    filter_upwards [hIl] with r hr
    have hPρ : ‖P r‖ < ρ := by linarith [hPn r hr, (hrs r hr).2.2.2.1]
    refine ⟨?_, ?_⟩
    · simp only [hEdef, hPdef, Map.cplx_ofCplx]; ring
    · rw [(hEd (P r) hPρ).fderiv, _root_.sub_apply, hLx]
      simp only [hWdef, Map.cplx_ofCplx]; ring
  have hcone' : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(ξ * (U (P r) * fderiv ℝ U (P r) (W r))).im| ≤
        2 * C * ‖U (P r)‖ ^ 2 * ‖ξ * (U (P r) * fderiv ℝ U (P r) (W r))‖ := by
    filter_upwards [hIl] with r hr
    have hPρ : ‖P r‖ < ρ := by linarith [hPn r hr, (hrs r hr).2.2.2.1]
    have hc := (hcone r hr).2.2
    have hZf : frameZ F U μ ξ 0 = fun y => ξ * U y ^ 2 := funext hZ0
    have hTd : HasFDerivAt (frameZ F U μ ξ 0)
        (ξ • ((2 : ℕ) • U (P r) ^ (2 - 1)) • fderiv ℝ U (P r)) (P r) := by
      rw [hZf]; exact ((hUd (P r) hPρ).pow 2).const_mul ξ
    have hTw : fderiv ℝ (frameZ F U μ ξ 0) (P r) (W r) =
        2 * (ξ * (U (P r) * fderiv ℝ U (P r) (W r))) := by
      rw [hTd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    simp only at hc
    rw [hTw, hZ0] at hc
    set X := ξ * (U (P r) * fderiv ℝ U (P r) (W r)) with hX
    have hx0 : (ξ * U (P r) ^ 2).re ≤ ‖U (P r)‖ ^ 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hξ, one_mul, norm_pow]
    have hxp := hre r hr
    rw [hZ0] at hxp
    have h2X : |(2 * X).im| = 2 * |X.im| := by
      rw [show (2 * X).im = 2 * X.im by simp, abs_mul, abs_two]
    have h2R : |(2 * X).re| = 2 * |X.re| := by
      rw [show (2 * X).re = 2 * X.re by simp, abs_mul, abs_two]
    rw [h2X, h2R] at hc
    have hR := Complex.abs_re_le_norm X
    have hI := Complex.abs_im_le_norm X
    have hCx : C * (ξ * U (P r) ^ 2).re ≤ C * ‖U (P r)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hx0 hC
    have hCx0 : 0 ≤ C * (ξ * U (P r) ^ 2).re := mul_nonneg hC hxp.le
    have h3 : C * (ξ * U (P r) ^ 2).re * (2 * |X.re| + 2 * |X.im|) ≤
        C * ‖U (P r)‖ ^ 2 * (4 * ‖X‖) :=
      mul_le_mul hCx (by linarith) (by positivity) (by positivity)
    nlinarith
  have hσφ := slope_alg (φ := φ) (σ := σ) (u := fun r => U (P r))
    (v := fun r => fderiv ℝ U (P r) (W r)) (e := fun r => E (P r))
    (D := fun r => fderiv ℝ E (P r) (W r)) (q := B z₁ z₁) (q' := B z₁ z₂) (K := 2 * C)
    hζn hξζc (by
      refine IsBigO.of_bound |Cφ| ?_
      filter_upwards [hIl] with r hr
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le]; exact hφC r hr)
    hφlim (by filter_upwards [hIl] with r hr using hσ3 r hr) huv he hD hcone'
  -- `φ' = (σ − φ) / r`
  have hL : Tendsto (deriv ψ) (𝓝[>] 0) (𝓝 (-((conj ζ * B z₁ z₁).im / 2))) := by
    refine hσφ.congr' ?_
    filter_upwards [hIl] with r hr
    have hdφ : DifferentiableAt ℝ φ r :=
      (hC1.differentiableOn one_ne_zero r hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)
    have hg : HasDerivAt (fun r => r * φ r) (1 * φ r + r * deriv φ r) r :=
      (hasDerivAt_id r).mul hdφ.hasDerivAt
    rw [(hψφ r hr).deriv_eq]
    simp only [hσdef, hg.deriv]
    field_simp [hr.1.ne']
    ring
  refine ⟨hL, ?_⟩
  -- `C¹` on `[0, r₁)`
  have hdI : ∀ r ∈ Set.Ioo 0 r₁, HasDerivAt ψ (deriv ψ r) r := fun r hr =>
    ((hψC1.differentiableOn one_ne_zero r hr).differentiableAt
      (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt
  have hdw : ∀ r ∈ Set.Ioo 0 r₁, derivWithin ψ (Set.Ico 0 r₁) r = deriv ψ r := fun r hr =>
    derivWithin_of_mem_nhds (Ico_mem_nhds hr.1 hr.2)
  have hd0 : HasDerivWithinAt ψ (-((conj ζ * B z₁ z₁).im / 2)) (Set.Ico 0 r₁) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have e : Set.Ico 0 r₁ \ {0} = Set.Ioo 0 r₁ := by
      ext r
      simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm h3), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1.ne'⟩
    rw [e, nhdsWithin_Ioo_eq_nhdsGT hr₁]
    refine hφlim.congr' ?_
    filter_upwards [hIl] with r hr
    have h0 : ψ 0 = 0 := Function.update_self _ _ _
    rw [slope_def_field, hψr r hr.1.ne', h0, sub_zero, sub_zero]
  have hdw0 : derivWithin ψ (Set.Ico 0 r₁) 0 = -((conj ζ * B z₁ z₁).im / 2) :=
    hd0.derivWithin (uniqueDiffOn_Ico 0 r₁ 0 ⟨le_rfl, hr₁⟩)
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 r₁)]
  constructor
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst h; exact hd0.differentiableWithinAt
    · exact (hdI r ⟨h, hr.2⟩).differentiableAt.differentiableWithinAt
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst h
      have h1 : ContinuousWithinAt (derivWithin ψ (Set.Ico 0 r₁)) (Set.Ioo 0 r₁) 0 := by
        rw [ContinuousWithinAt, hdw0, nhdsWithin_Ioo_eq_nhdsGT hr₁]
        refine hL.congr' ?_
        filter_upwards [hIl] with r hr using (hdw r hr).symm
      have h2 := continuousWithinAt_insert_self.2 h1
      rwa [Set.Ioo_insert_left hr₁] at h2
    · have hc : ContinuousAt (deriv ψ) r :=
        (hψC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
          (Ioo_mem_nhds h hr.2)
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds h hr.2] with r' hr' using (hdw r' hr').symm

/-- **The fast curve under the jet hypotheses.** Under the hypotheses of
`StrongResonanceFastCurve.lipschitz_of_jet` (`U − cplx` of class `C²`, `U ∘ F − nf14 ∘ U` of
class `C⁶`, with the value bounds) and `F` continuous, the extra hypotheses of
`resonance14_fast_curve_contDiff` hold: `U` is `C²`, `F` is `C²` near `0` (inverse function
theorem: `F = U⁻¹ ∘ (U ∘ F)` near `0`, `DU(0) = cplx` invertible) and `D(U − cplx)` is
differentiable at `0`. So `φ`, with `φ 0 = 0`, is `C¹` on `[0, r₁)` and
`φ' r → −½ Im(ζ̄ D²(U − cplx)(0)(ζ, ζ))` as `r → 0⁺`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_contDiff_of_jet {F : ℝ² → ℝ²}
    {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hU : ContDiff ℝ 2 (fun x => U x - Map.cplx x))
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hR : ContDiff ℝ 6 (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)))
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r)) ∧
      ContDiffOn ℝ 1 φ (Set.Ico 0 r₁) ∧
      Tendsto (deriv φ) (𝓝[>] 0) (𝓝 (-((conj ζ * fderiv ℝ (fderiv ℝ
        (fun x => U x - Map.cplx x)) 0 (Map.ofCplx ζ) (Map.ofCplx ζ)).im / 2))) := by
  set E : ℝ² → ℂ := fun x => U x - Map.cplx x with hEdef
  set Le : ℝ² ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    with hLedef
  have hLx : ∀ x, Le x = Map.cplx x := fun x => by
    have h := Map.cplx_ofCplx (Complex.orthonormalBasisOneI.repr.symm x)
    rw [Map.ofCplx, LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]; rfl
  have hUeq : U = fun x => E x + Le x := funext fun x => by rw [hLx]; simp [hEdef]
  have hU2 : ContDiff ℝ 2 U := by
    rw [hUeq]; exact hU.add (Le : ℝ² →L[ℝ] ℂ).contDiff
  -- `E 0 = 0`, `DE(0) = 0`, so `DU(0) = cplx`
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  have hE0 : E 0 = 0 := by
    have h := hK₀.self_of_nhds
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hE1 : HasFDerivAt E (0 : ℝ² →L[ℝ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (hUx.trans_isLittleO (isLittleO_norm_pow_id (E' := ℝ²) one_lt_two)).congr_left
      fun x => ?_
    rw [zero_add, hE0, sub_zero, _root_.zero_apply, sub_zero]
  have hDU0 : HasFDerivAt U ((Le : ℝ² →L[ℝ] ℂ)) 0 := by
    have h := hE1.add (Le : ℝ² →L[ℝ] ℂ).hasFDerivAt
    rw [zero_add] at h
    rw [hUeq]; exact h
  have hU0 : U 0 = 0 := by
    rw [hUeq]; simp only [hE0, map_zero, add_zero]
  -- `F` is `C²` near `0`: `F = U⁻¹ ∘ (U ∘ F)`
  have hUa : ContDiffAt ℝ 2 U 0 := hU2.contDiffAt
  set g := hUa.localInverse hDU0 two_ne_zero with hgdef
  have hg : ContDiffAt ℝ 2 g (U 0) := hUa.to_localInverse hDU0 two_ne_zero
  have hgev : ∀ᶠ w in 𝓝 (U 0), ContDiffAt ℝ 2 g w := hg.eventually (by simp)
  have hleft : ∀ᶠ x in 𝓝 (0 : ℝ²), g (U x) = x :=
    (hUa.hasStrictFDerivAt' hDU0 two_ne_zero).eventually_left_inverse
  have hnf : ContDiff ℝ 2 (nf14 μ c d c₂ e₁ e₀) := by
    have hc : ContDiff ℝ 2 (fun w : ℂ => conj w) := Complex.conjCLE.contDiff
    unfold nf14
    fun_prop
  have hUF : ContDiff ℝ 2 (fun x => U (F x)) := by
    have h := (hR.of_le (by norm_num)).add (hnf.comp hU2)
    convert h using 1
    funext x; simp
  have hF0 : F 0 = 0 := by
    obtain ⟨K, hK⟩ := hFx.bound
    have h := hK.self_of_nhds
    simp only [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  obtain ⟨S, hS, hSo, hS0⟩ := mem_nhds_iff.1 hleft
  obtain ⟨T, hT, hTo, hT0⟩ := mem_nhds_iff.1 hgev
  have hO : F ⁻¹' S ∩ (fun x => U (F x)) ⁻¹' T ∈ 𝓝 (0 : ℝ²) := by
    refine (hSo.preimage hFc).inter (hTo.preimage hUF.continuous) |>.mem_nhds ?_
    exact ⟨by simpa [hF0] using hS0, by simpa [hF0, hU0] using hT0⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hO
  have hFa : ∀ x ∈ Metric.ball (0 : ℝ²) ρ, ContDiffAt ℝ 2 F x := by
    intro x hx
    have hxO := hball hx
    have hgx : ContDiffAt ℝ 2 g (U (F x)) := hT hxO.2
    have h1 : ContDiffAt ℝ 2 (fun x => g (U (F x))) x := hgx.comp x hUF.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with x' hx'
    exact (hS (hball hx').1).symm
  have hF1 : ContDiffOn ℝ 1 F (Metric.ball 0 ρ) := fun x hx =>
    ((hFa x hx).of_le (by norm_num)).contDiffWithinAt
  -- the main theorem
  obtain ⟨hDL, hUL⟩ := lipschitz_of_jet hU hUx hR hD
  obtain ⟨r₁, hr₁, hmain⟩ := resonance14_fast_curve_contDiff hμ h4 hUx hD hFx hl hdc hΛ hFc
    hU2.continuous hDL hUL ⟨ρ, hρ, hF1⟩ ⟨1, one_pos, (hU2.of_le (by norm_num)).contDiffOn⟩
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, h0, hchar, -, hB⟩ := hmain ζ hζ
  have hdE : Differentiable ℝ (fderiv ℝ E) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  obtain ⟨hlim, hC1⟩ := hB _ (hdE 0).hasFDerivAt
  exact ⟨φ, h0, hchar, hC1, hlim⟩

end Main

end powerlib.Map.StrongResonanceFastCurveSmooth
