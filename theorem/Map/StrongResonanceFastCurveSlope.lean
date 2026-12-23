import theorem.Map.StrongResonanceFastCurve
import Mathlib.Analysis.Calculus.LHopital

/-! # Strong resonance `1:4` on the band `|d| = |c₁|`: the slope of the fast curve at `0`

`theorem/Map/StrongResonanceFastCurve.lean` (`resonance14_fast_curve`) shows that near `0` the set
`𝓕` of starts with fast orbits meets each segment `r ζ (1 + iτ)`, `|τ| ≤ 1`, across a fast
half-ray `ℝ₊ ζ` (`η ζ⁴ = 1`, `η = μ² c̄₁/d`) exactly at `τ = φ r`, with `φ` Lipschitz on `(0, r₁)`
and `|φ r| ≤ C r`, and that `φ` need not be differentiable under its hypotheses
(`resonance14_fast_curve_not_differentiable`). This module decides the behaviour of `φ` at
`r = 0`:

* **The slope at `0` from a second-order expansion of `U`**
  (**`resonance14_fast_curve_slope`**): if `U x = cplx x + B(x, x) + o(‖x‖²)` for a continuous
  bilinear `B`, then `φ r / r → −Im(ζ̄ B(ζ, ζ))` as `r → 0⁺`; so `φ`, extended by `φ 0 = 0`, has
  this right derivative at `0`, and if `φ'` has a limit at `0⁺` it is this value
  (l'Hôpital, `HasDerivAt.lhopital_zero_right_on_Ioo`). Proof: on `𝓕`,
  `Im(ζ^{−2} (U y)²) = O(r⁴)` (`fast_tau_rate`), while on the segment
  `Im(ζ^{−2} (U y)²) = 2 r² τ + 2 r³ Im(ζ̄ B(ζ, ζ)) + o(r³)` (`im_sq_expansion`; `τ = O(r)`).
* **No slope with `U` only `C¹`** (**`resonance14_fast_curve_no_slope`**): for the shear
  `U = cplx + i g(Re cplx x)`, `g u = u² sin log |u|` (`C¹`, not twice differentiable at `0`),
  `F = U⁻¹ ∘ nf14 ∘ U` (`μ = 1`, `c₁ = d = c₂ = −1`, `e₁ = e₀ = 0`), `F` and `U` are `C¹`,
  `U ∘ F = nf14 ∘ U` exactly (the remainder is `0`, of every class), all hypotheses of
  `resonance14_fast_curve` hold, and `φ r = −r sin log r` near `0`: `φ` is smooth on `(0, ε)`
  but neither `φ r / r = −sin log r` nor `φ' = −(sin + cos)(log r)` has a limit at `0⁺`, and no
  bilinear `B` gives `U = cplx + B(x, x) + o(‖x‖²)`.

Scope.
* The setting of `resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`); the slope theorem
  needs the value hypotheses of `fast_tau_rate` and the second-order expansion of `U` at `0`
  only (no Lipschitz hypothesis); the expansion holds when `U − cplx` is twice differentiable
  at `0` (Peano remainder; not formalised here for maps on `ℝ²`).
* Decided: the right derivative of `φ` at `0` exists under the second-order expansion and can
  fail to exist with `U`, `F` of class `C¹` and remainder `0`. The `C¹` regularity is in
  `theorem/Map/StrongResonanceFastCurveSmooth.lean` (`resonance14_fast_curve_contDiff`): with
  `F`, `U` of class `C¹` near `0`, `φ` is `C¹` on `(0, r₁)` (the derivative cocycle along the
  fast orbits); if moreover `D(U − cplx)` is differentiable at `0` with derivative `B`, then
  `U = cplx + ½ B(x, x) + o(‖x‖²)`, `φ'` tends to the slope `−½ Im(ζ̄ B(ζ, ζ))` at `0⁺` and `φ` is
  `C¹` on `[0, r₁)`. The example `resonance14_fast_curve_no_slope` is `C¹` on `(0, ε)` without
  this limit: `C¹` of `F`, `U` alone does not give the extension.
* Generic; nothing here describes a physical system (foundation).

Source: wave-15 brief I2b, items 1 (the limit of `φ'` at `0⁺` under derivative control:
decided for the slope at `0`, `C¹` on `(0, r₁)` not proved) and 2 (`C¹` up to `r = 0` fails for
`C¹` `U`, the counterexample `u² sin log |u|`); the open item of
`theorem/Map/StrongResonanceFastCurve.lean` (Scope: "a `C¹` curve under derivative control of `U`
and `F` … is not proved"); Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5.4.

Results.
* `im_sq_expansion` — `Im(ξ u²)` for `u = r ζ (1 + iτ) + r² q + E`, `ξ ζ² = 1` (private).
* `ofCplx_segment` — the segment point as `r ζ + r τ (iζ)` in `ℝ²` (public, for
  `theorem/Map/StrongResonanceFastCurveSmooth.lean`).
* `no_limit_of_two_seq` — two sequences to `0⁺` with different constant values (private).
* `exp_seq_tendsto` — `e^{c − 2πk} → 0⁺` (private).
* **`resonance14_fast_curve_slope`** — `φ r / r → −Im(ζ̄ B(ζ, ζ))`, and the limit of `φ'` at
  `0⁺`, if any, is this value.
* **`resonance14_fast_curve_no_slope`** — the `C¹` counterexample: `φ r = −r sin log r`, no
  limit of `φ r / r` or of `φ'` at `0⁺`, no second-order expansion of `U`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurve.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map.StrongResonanceFastCurveSlope

open Filter Topology ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The expansion of `Im(ξ u²)` on a segment: if `ξ ζ² = 1`, `‖ξ‖ = ‖ζ‖ = 1`, `r ≥ 0`, `|τ| ≤ 1`
and `u = r ζ (1 + iτ) + r² q + E`, then
`|Im(ξ u²) − 2 r² τ − 2 r³ Im(ξ ζ q)| ≤ 2 r³ |τ| ‖q‖ + 4 r ‖E‖ + (r² ‖q‖ + ‖E‖)²`. -/
@[tmio T, powerlib_foundation] private theorem im_sq_expansion {ξ ζ q E u : ℂ} {r τ : ℝ}
    (hξζ : ξ * ζ ^ 2 = 1) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (hr : 0 ≤ r) (hτ : |τ| ≤ 1)
    (hu : u = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) + (r : ℂ) ^ 2 * q + E) :
    |(ξ * u ^ 2).im - 2 * r ^ 2 * τ - 2 * r ^ 3 * (ξ * ζ * q).im| ≤
      2 * r ^ 3 * |τ| * ‖q‖ + 4 * r * ‖E‖ + (r ^ 2 * ‖q‖ + ‖E‖) ^ 2 := by
  set X₁ := 2 * (r : ℂ) ^ 3 * (ξ * ζ * q) * ((τ : ℂ) * Complex.I) with hX₁
  set X₂ := 2 * (r : ℂ) * (ξ * ζ) * (1 + (τ : ℂ) * Complex.I) * E with hX₂
  set X₃ := ξ * ((r : ℂ) ^ 2 * q + E) ^ 2 with hX₃
  have e : ξ * u ^ 2 = ((r ^ 2 * (1 - τ ^ 2) : ℝ) : ℂ) + ((2 * r ^ 2 * τ : ℝ) : ℂ) * Complex.I +
      ((2 * r ^ 3 : ℝ) : ℂ) * (ξ * ζ * q) + X₁ + X₂ + X₃ := by
    rw [hu, hX₁, hX₂, hX₃]; push_cast
    linear_combination ((r : ℂ) ^ 2 * (1 + (τ : ℂ) * Complex.I) ^ 2) * hξζ +
      ((r : ℂ) ^ 2 * (τ : ℂ) ^ 2) * Complex.I_sq
  have him : (ξ * u ^ 2).im - 2 * r ^ 2 * τ - 2 * r ^ 3 * (ξ * ζ * q).im = (X₁ + X₂ + X₃).im := by
    rw [e]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hξζn : ‖ξ * ζ‖ = 1 := by rw [norm_mul, hξ, hζ, one_mul]
  have hc : ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) ((τ : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hr' : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have h1 : ‖X₁‖ = 2 * r ^ 3 * |τ| * ‖q‖ := by
    rw [hX₁]
    simp only [norm_mul, norm_pow, hr', Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hξ,
      hζ, Complex.norm_ofNat]
    ring
  have h2 : ‖X₂‖ ≤ 4 * r * ‖E‖ := by
    rw [hX₂, norm_mul, norm_mul, norm_mul, norm_mul, hr', hξζn]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * r * 1)
    nlinarith [norm_nonneg E]
  have h3 : ‖X₃‖ ≤ (r ^ 2 * ‖q‖ + ‖E‖) ^ 2 := by
    rw [hX₃, norm_mul, hξ, one_mul, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hr']
  rw [him]
  refine (Complex.abs_im_le_norm _).trans ?_
  calc ‖X₁ + X₂ + X₃‖ ≤ ‖X₁‖ + ‖X₂‖ + ‖X₃‖ := norm_add₃_le
    _ ≤ _ := by rw [h1]; linarith

/-- The segment point in `ℝ²`: `ofCplx (r ζ (1 + iτ)) = r • ofCplx ζ + (r τ) • ofCplx (ζ i)`. -/
@[tmio T, powerlib_foundation] theorem ofCplx_segment (r τ : ℝ) (ζ : ℂ) :
    Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) =
      r • Map.ofCplx ζ + (r * τ) • Map.ofCplx (ζ * Complex.I) := by
  have e : (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) = r • ζ + (r * τ) • (ζ * Complex.I) := by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  rw [e]
  unfold Map.ofCplx
  rw [map_add, map_smul, map_smul]

/-- Two sequences tending to `0⁺` along which `f` is eventually `a` and `b`, `a ≠ b`: `f` has
no limit at `0⁺`. -/
@[tmio T, powerlib_foundation] private theorem no_limit_of_two_seq {f : ℝ → ℝ} {u v : ℕ → ℝ}
    {a b : ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hfu : ∀ᶠ n in atTop, f (u n) = a) (hfv : ∀ᶠ n in atTop, f (v n) = b) (hab : a ≠ b) :
    ¬ ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : Tendsto (fun _ : ℕ => a) atTop (𝓝 L) :=
    (hL.comp hu).congr' (hfu.mono fun n h => h)
  have h2 : Tendsto (fun _ : ℕ => b) atTop (𝓝 L) :=
    (hL.comp hv).congr' (hfv.mono fun n h => h)
  exact hab ((tendsto_const_nhds_iff.1 h1).trans (tendsto_const_nhds_iff.1 h2).symm)

/-- **The slope of the fast curve at `0`.** In the setting of
`StrongResonanceFastCurve.resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`; only the
value hypotheses are used), let `U` have a second-order expansion at `0`,
`U x = cplx x + B(x, x) + o(‖x‖²)` with `B` continuous bilinear. Then for every fast half-ray
`ℝ₊ ζ` (`η ζ⁴ = 1`) and every `φ` that picks a point `r ζ (1 + i φ r)`, `|φ r| ≤ 1`, of `𝓕` on
each segment, `0 < r < r₁` (in particular the `φ` of `resonance14_fast_curve`),
`φ r / r → −Im(ζ̄ B(ζ, ζ))` as `r → 0⁺` (here `ζ` also stands for `ofCplx ζ ∈ ℝ²`); and if `φ` is
differentiable on `(0, r₁)` and `φ'` has a limit at `0⁺`, that limit is the same value. On `𝓕`
`Im(ζ^{−2} (U y)²) = O(r⁴)` and `τ = O(r)` (`fast_tau_rate`), while on the segment
`Im(ζ^{−2} (U y)²) = 2 r² τ + 2 r³ Im(ζ̄ B(ζ, ζ)) + o(r³)` (`im_sq_expansion`). Without the
second-order expansion the slope need not exist (`resonance14_fast_curve_no_slope`). -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_slope {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℂ)
    (hB : (fun x => U x - Map.cplx x - B x x) =o[𝓝 0] fun x => ‖x‖ ^ 2)
    {ζ : ℂ} (hζ : μ ^ 2 * conj c / d * ζ ^ 4 = 1) {φ : ℝ → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hφ : ∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I))))) ≤
        lam * quartic (-c / d)
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (φ r : ℂ) * Complex.I)))))) :
    Tendsto (fun r => φ r / r) (𝓝[>] 0)
      (𝓝 (-(conj ζ * B (Map.ofCplx ζ) (Map.ofCplx ζ)).im)) ∧
    (DifferentiableOn ℝ φ (Set.Ioo 0 r₁) → ∀ L : ℝ, Tendsto (deriv φ) (𝓝[>] 0) (𝓝 L) →
      L = -(conj ζ * B (Map.ofCplx ζ) (Map.ofCplx ζ)).im) := by
  obtain ⟨r₂, hr₂, C, hrate⟩ := fast_tau_rate hμ h4 hUx hD hFx hl hdc hΛ
  have hc0 : c ≠ 0 := fun h => by
    rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hηn : ‖μ ^ 2 * conj c / d‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
      div_self (norm_ne_zero_iff.2 hc0)]
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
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
  set z₁ := Map.ofCplx ζ with hz₁
  set z₂ := Map.ofCplx (ζ * Complex.I) with hz₂
  have hz₁n : ‖z₁‖ = 1 := by rw [hz₁, Map.norm_ofCplx, hζn]
  have hz₂n : ‖z₂‖ = 1 := by rw [hz₂, Map.norm_ofCplx, norm_mul, hζn, Complex.norm_I, one_mul]
  set q := B z₁ z₁ with hq
  set M := ‖B‖ with hM
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg B
  have hqM : ‖q‖ ≤ M := by
    have := B.le_opNorm₂ z₁ z₁
    rw [hz₁n, mul_one, mul_one] at this; exact this
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set a := -(conj ζ * q).im with ha
  have hpart1 : Tendsto (fun r => φ r / r) (𝓝[>] 0) (𝓝 a) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set ε' := min 1 (ε / 32) with hε'
    have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
    have hε'1 : ε' ≤ 1 := min_le_left _ _
    have hε'ε : ε' ≤ ε / 32 := min_le_right _ _
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hB.def hε'0)
    set N₀ := M + 3 * M * C' + 4 with hN₀
    have hN₀0 : 0 ≤ N₀ := by positivity
    set K := (C' + 14 * M * C' + N₀ ^ 2) / 2 with hK
    have hK0 : 0 ≤ K := by positivity
    refine ⟨min (min r₁ r₂) (min 1 (min (ρ / 2) (ε / (2 * K + 2)))),
      lt_min (lt_min hr₁ hr₂) (lt_min one_pos (lt_min (by positivity) (by positivity))),
      fun {r} hr hrd => ?_⟩
    rw [Set.mem_Ioi] at hr
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrd
    have hrr₁ : r < r₁ := hrd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hrr₂ : r < r₂ := hrd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hr1 : r ≤ 1 := hrd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrρ : r < ρ / 2 :=
      hrd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hrε : r < ε / (2 * K + 2) :=
      hrd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hφm, hF⟩ := hφ r ⟨hr, hrr₁⟩
    obtain ⟨him, hτC⟩ := hrate ζ hζ r hr hrr₂ (φ r) hφm hF
    rw [← hξdef] at him
    set τ := φ r with hτdef
    have hτ1 : |τ| ≤ 1 := abs_le.2 ⟨hφm.1, hφm.2⟩
    have hτC' : |τ| ≤ C' * r := hτC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
    have him' : |(ξ * U (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))) ^ 2).im| ≤
        C' * r ^ 4 := him.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    set y := Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) with hy
    -- the segment point
    set w := (r * τ) • z₂ with hw
    set a₁ := r • z₁ with ha₁
    have hya : y = a₁ + w := by rw [hy, ofCplx_segment]
    have ha₁n : ‖a₁‖ = r := by rw [ha₁, norm_smul, hz₁n, Real.norm_of_nonneg hr.le, mul_one]
    have hwn : ‖w‖ = r * |τ| := by
      rw [hw, norm_smul, hz₂n, Real.norm_eq_abs, abs_mul, abs_of_pos hr, mul_one]
    have hyn : ‖y‖ ≤ 2 * r := by
      rw [hya]
      have := norm_add_le a₁ w
      have : r * |τ| ≤ r := mul_le_of_le_one_right hr.le hτ1
      linarith
    -- `B y y = r² q + O(r² |τ|)`
    have haa : B a₁ a₁ = (r : ℂ) ^ 2 * q := by
      rw [ha₁, hq]
      simp [map_smul, Complex.real_smul]
      ring
    have hBy : ‖B y y - (r : ℂ) ^ 2 * q‖ ≤ 3 * M * r ^ 2 * |τ| := by
      have e : B y y - (r : ℂ) ^ 2 * q = B a₁ w + B w y := by
        rw [← haa, hya]; simp only [map_add, add_apply]; abel
      rw [e]
      have h1 := B.le_opNorm₂ a₁ w
      have h2 := B.le_opNorm₂ w y
      rw [ha₁n, hwn] at h1
      rw [hwn] at h2
      have h3 : M * (r * |τ|) * ‖y‖ ≤ M * (r * |τ|) * (2 * r) :=
        mul_le_mul_of_nonneg_left hyn (by positivity)
      calc ‖B a₁ w + B w y‖ ≤ ‖B a₁ w‖ + ‖B w y‖ := norm_add_le _ _
        _ ≤ M * r * (r * |τ|) + M * (r * |τ|) * (2 * r) := by linarith
        _ = 3 * M * r ^ 2 * |τ| := by ring
    -- the error `E` of the second-order expansion on the segment
    set E := U y - ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) - (r : ℂ) ^ 2 * q with hE
    have hyρ : dist y 0 < ρ := by rw [dist_zero_right]; linarith
    have he := hball hyρ
    rw [norm_pow, norm_norm] at he
    have hcy : Map.cplx y = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) := by
      rw [hy, Map.cplx_ofCplx]
    have hEn : ‖E‖ ≤ 4 * ε' * r ^ 2 + 3 * M * r ^ 2 * |τ| := by
      have e : E = (U y - Map.cplx y - B y y) + (B y y - (r : ℂ) ^ 2 * q) := by
        rw [hE, hcy]; ring
      have hy2 : ‖y‖ ^ 2 ≤ 4 * r ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg y) hyn 2
        linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
      have : ε' * ‖y‖ ^ 2 ≤ ε' * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hy2 hε'0.le
      rw [e]
      linarith [norm_add_le (U y - Map.cplx y - B y y) (B y y - (r : ℂ) ^ 2 * q)]
    have hu : U y = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) + (r : ℂ) ^ 2 * q + E := by
      rw [hE]; ring
    have hexp := im_sq_expansion hξζ hξ hζn hr.le hτ1 hu
    -- the bounds in powers of `r`
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have hT : r ^ 3 * |τ| ≤ C' * r ^ 4 := by
      calc r ^ 3 * |τ| ≤ r ^ 3 * (C' * r) := mul_le_mul_of_nonneg_left hτC' hr3
        _ = C' * r ^ 4 := by ring
    have hT1 : |τ| ≤ C' := hτC'.trans (mul_le_of_le_one_right hC'0 hr1)
    have b1 : 2 * r ^ 3 * |τ| * ‖q‖ ≤ 2 * M * C' * r ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hqM (by positivity : (0 : ℝ) ≤ 2 * r ^ 3 * |τ|)
      have h2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * M)
      calc 2 * r ^ 3 * |τ| * ‖q‖ ≤ 2 * r ^ 3 * |τ| * M := h1
        _ = 2 * M * (r ^ 3 * |τ|) := by ring
        _ ≤ 2 * M * (C' * r ^ 4) := h2
        _ = _ := by ring
    have b2 : 4 * r * ‖E‖ ≤ 16 * ε' * r ^ 3 + 12 * M * C' * r ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hEn (by positivity : (0 : ℝ) ≤ 4 * r)
      have h2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 12 * M)
      calc 4 * r * ‖E‖ ≤ 4 * r * (4 * ε' * r ^ 2 + 3 * M * r ^ 2 * |τ|) := h1
        _ = 16 * ε' * r ^ 3 + 12 * M * (r ^ 3 * |τ|) := by ring
        _ ≤ 16 * ε' * r ^ 3 + 12 * M * (C' * r ^ 4) := by linarith
        _ = _ := by ring
    have b3 : (r ^ 2 * ‖q‖ + ‖E‖) ^ 2 ≤ N₀ ^ 2 * r ^ 4 := by
      have h6 : r ^ 2 * ‖q‖ + ‖E‖ ≤ N₀ * r ^ 2 := by
        have h7 : r ^ 2 * ‖q‖ ≤ r ^ 2 * M := mul_le_mul_of_nonneg_left hqM (by positivity)
        have h8 : 4 * ε' * r ^ 2 ≤ 4 * r ^ 2 := by
          have := mul_le_mul_of_nonneg_right hε'1 (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)
          linarith
        have h9 : 3 * M * r ^ 2 * |τ| ≤ 3 * M * r ^ 2 * C' :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
        rw [hN₀]; linarith
      calc _ ≤ (N₀ * r ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
        _ = N₀ ^ 2 * r ^ 4 := by ring
    -- `|2 r² τ + 2 r³ b| ≤ 2 K r⁴ + 16 ε' r³`, `b = Im(ξ ζ q) = −a`
    have hb : (ξ * ζ * q).im = -a := by rw [ha, hξζc, neg_neg]
    have hmain : |2 * r ^ 3 * (τ / r - a)| ≤ 2 * K * r ^ 4 + 16 * ε' * r ^ 3 := by
      have e : 2 * r ^ 3 * (τ / r - a) = 2 * r ^ 2 * τ + 2 * r ^ 3 * (ξ * ζ * q).im := by
        rw [hb]; field_simp; ring
      rw [e]
      obtain ⟨h1a, h1b⟩ := abs_le.1 him'
      obtain ⟨h2a, h2b⟩ := abs_le.1 hexp
      have hK2 : 2 * K * r ^ 4 = (C' + 14 * M * C' + N₀ ^ 2) * r ^ 4 := by rw [hK]; ring
      rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq]
    have h2r : 0 < 2 * r ^ 3 := by positivity
    rw [abs_mul, abs_of_pos h2r] at hmain
    have hq1 : |τ / r - a| ≤ K * r + 8 * ε' := by
      have e : 2 * K * r ^ 4 + 16 * ε' * r ^ 3 = 2 * r ^ 3 * (K * r + 8 * ε') := by ring
      rw [e] at hmain
      exact le_of_mul_le_mul_left hmain h2r
    have hKr : K * r < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hrε
      linarith
    linarith
  refine ⟨hpart1, fun hdφ L hL => ?_⟩
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h := hpart1.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ (φ r) (ne_of_gt hr)
  have hlh := HasDerivAt.lhopital_zero_right_on_Ioo (f := φ) (g := id) (f' := deriv φ)
    (g' := fun _ => 1) hr₁
    (fun x hx => (hdφ.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt)
    (fun x _ => hasDerivAt_id x) (fun _ _ => one_ne_zero) hφ0
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (by simpa using hL)
  exact tendsto_nhds_unique (by simpa only [id] using hlh) hpart1

/-- The sequences `exp(c − 2πk)` tend to `0⁺`. -/
@[tmio T, powerlib_foundation] private theorem exp_seq_tendsto (c : ℝ) :
    Tendsto (fun k : ℕ => Real.exp (c - k * (2 * Real.pi))) atTop (𝓝[>] 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const Real.two_pi_pos
  have h2 : Tendsto (fun k : ℕ => c - k * (2 * Real.pi)) atTop atBot := by
    simp_rw [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp h)
  exact tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp h2,
    Eventually.of_forall fun k => Real.exp_pos _⟩

/-- **No slope at `0` with `U` only `C¹`** (counterexample to `C¹` up to `r = 0`). For `μ = 1`,
`c₁ = d = c₂ = −1`, `e₁ = e₀ = 0` (`Re(μ̄ c₁) = −1 < 0`, `|d| = |c₁|`, `Λ = 1 > 0`, fast
half-ray `ζ = 1`) take the shear `U x = cplx x + i g(u)`, `u = Re cplx x`, `g u = u² sin log |u|`,
and `F = U⁻¹ ∘ nf14 ∘ U`. Then `U` and `F` are `C¹` (`g' u = u (2 sin + cos)(log |u|)`,
`|g'(u)| ≤ 3|u|`), `U ∘ F = nf14 ∘ U` exactly (the remainder is `0`), `U − cplx = O(‖x‖²)` is
Lipschitz with constant `3 max(‖x‖, ‖x'‖)`, so all hypotheses of
`StrongResonanceFastCurve.resonance14_fast_curve` hold and its `C⁶` hypothesis on the remainder
in `lipschitz_of_jet` too; but `U − cplx` has no second-order expansion `B(x, x) + o(‖x‖²)` (by
`resonance14_fast_curve_slope`), and every `φ` describing `𝓕` across the half-ray is
`−r sin log r` near `0`: smooth on `(0, ε)` with `φ' = −(sin + cos)(log r)`, but neither
`φ r / r = −sin log r` nor `φ'` has a limit at `0⁺` (both oscillate along `r = e^{c − 2πk}`), so
`φ`, extended by `φ 0 = 0`, has no right derivative at `0` and is not `C¹` up to `r = 0`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_no_slope :
    ∃ (F : ℝ² → ℝ²) (U : ℝ² → ℂ), (conj (1 : ℂ) * -1).re < 0 ∧
      0 < r14BoundaryCoeff (-1) (-1) (-1) 0 0 ∧
      (fun x => U x - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) ∧
      (∀ x, U (F x) = nf14 1 (-1) (-1) (-1) 0 0 (U x)) ∧
      F =O[𝓝 0] (fun x => ‖x‖) ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 U ∧
      (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
        ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) ∧
      (¬ ∃ B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℂ,
        (fun x => U x - Map.cplx x - B x x) =o[𝓝 0] fun x => ‖x‖ ^ 2) ∧
      ∀ r₁ : ℝ, 0 < r₁ → ∀ φ : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic (-(-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r)) →
        ∃ ε > 0, (∀ r ∈ Set.Ioo 0 ε, φ r = -(r * Real.sin (Real.log r)) ∧
            HasDerivAt φ (-(Real.sin (Real.log r) + Real.cos (Real.log r))) r) ∧
          (¬ ∃ a, Tendsto (fun r => φ r / r) (𝓝[>] 0) (𝓝 a)) ∧
          ¬ ∃ L, Tendsto (deriv φ) (𝓝[>] 0) (𝓝 L) := by
  -- the profile `g u = u² sin log |u|`, of class `C¹` with `g' u = u (2 sin + cos)(log |u|)`
  set g : ℝ → ℝ := fun u => u ^ 2 * Real.sin (Real.log u) with hg
  set g' : ℝ → ℝ := fun u => u * (2 * Real.sin (Real.log u) + Real.cos (Real.log u)) with hg'
  have hgsq : ∀ u, |g u| ≤ u ^ 2 := fun u => by
    simp only [hg]
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    exact mul_le_of_le_one_right (sq_nonneg u) (Real.abs_sin_le_one _)
  have hg'b : ∀ u, |g' u| ≤ 3 * |u| := fun u => by
    simp only [hg']
    rw [abs_mul]
    have h1 := Real.abs_sin_le_one (Real.log u)
    have h2 := Real.abs_cos_le_one (Real.log u)
    have h3 : |2 * Real.sin (Real.log u) + Real.cos (Real.log u)| ≤ 3 := by
      have := abs_add_le (2 * Real.sin (Real.log u)) (Real.cos (Real.log u))
      rw [abs_mul, abs_two] at this; linarith
    nlinarith [abs_nonneg u]
  have hgd : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    rcases eq_or_ne u 0 with hu | hu
    · subst hu
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have e : (fun h => g (0 + h) - g 0 - h • g' 0) = g := by
        funext h; simp [hg, hg']
      rw [e]
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg h)]
      exact hgsq h
    · have h := (hasDerivAt_pow 2 u).mul ((Real.hasDerivAt_log hu).sin)
      refine h.congr_deriv ?_
      simp only [hg']
      field_simp
      ring
  have hg'c : Continuous g' := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases eq_or_ne u 0 with hu | hu
    · subst hu
      have h0 : g' 0 = 0 := by simp [hg']
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun v => 3 * ‖v‖) (fun v => ?_) ?_
      · rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hg'b v
      · simpa using (tendsto_norm_zero (E := ℝ)).const_mul 3
    · have hl := Real.continuousAt_log hu
      exact continuousAt_id.mul ((continuousAt_const.mul
        (Real.continuous_sin.continuousAt.comp hl)).add (Real.continuous_cos.continuousAt.comp hl))
  have hgC : ContDiff ℝ 1 g := by
    refine contDiff_one_iff_deriv.2 ⟨fun u => (hgd u).differentiableAt, ?_⟩
    have : deriv g = g' := funext fun u => (hgd u).deriv
    rw [this]; exact hg'c
  have hglip : ∀ u u', |g u' - g u| ≤ 3 * max |u| |u'| * |u' - u| := by
    intro u u'
    set m := max |u| |u'| with hm
    have hs : ∀ v ∈ Set.Icc (-m) m, ‖g' v‖ ≤ 3 * m := fun v hv => by
      rw [Real.norm_eq_abs]
      exact (hg'b v).trans (by have := abs_le.2 ⟨hv.1, hv.2⟩; linarith)
    have hu : u ∈ Set.Icc (-m) m := abs_le.1 (le_max_left _ _)
    have hu' : u' ∈ Set.Icc (-m) m := abs_le.1 (le_max_right _ _)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hgd v).hasDerivWithinAt) hs (convex_Icc _ _) hu hu'
    simpa [Real.norm_eq_abs] using this
  have hcplx : ∀ x : ℝ², Map.cplx x = Complex.orthonormalBasisOneI.repr.symm x := fun x => by
    unfold Map.cplx; simp
  have hcd : ContDiff ℝ 1 (fun x : ℝ² => Map.cplx x) := by
    rw [show (fun x : ℝ² => Map.cplx x) = fun x => Complex.orthonormalBasisOneI.repr.symm x from
      funext hcplx]
    exact Complex.orthonormalBasisOneI.repr.symm.contDiff
  -- the shear and the map
  set U : ℝ² → ℂ := fun x => Map.cplx x + (g (Map.cplx x).re : ℂ) * Complex.I with hU
  set V : ℂ → ℝ² := fun w => Map.ofCplx (w - (g w.re : ℂ) * Complex.I) with hV
  set N : ℂ → ℂ := fun w => nf14 1 (-1) (-1) (-1) 0 0 w with hN
  set F : ℝ² → ℝ² := fun x => V (N (U x)) with hF
  have hUV : ∀ w, U (V w) = w := fun w => by
    simp only [hU, hV, Map.cplx_ofCplx]
    have : (w - (g w.re : ℂ) * Complex.I).re = w.re := by simp
    rw [this]; ring
  have hUF : ∀ x, U (F x) = N (U x) := fun x => hUV _
  have hgre : ContDiff ℝ 1 (fun w : ℂ => ((g w.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hgC.comp Complex.reCLM.contDiff)
  have hU1 : ContDiff ℝ 1 U := hcd.add ((hgre.comp hcd).mul contDiff_const)
  have hV1 : ContDiff ℝ 1 V := by
    have : V = fun w => Complex.orthonormalBasisOneI.repr (w - (g w.re : ℂ) * Complex.I) := by
      funext w; rfl
    rw [this]
    exact Complex.orthonormalBasisOneI.repr.contDiff.comp
      (contDiff_id.sub (hgre.mul contDiff_const))
  have hNe : ∀ w : ℂ, N w = w - w ^ 2 * conj w - conj w ^ 3 - w ^ 3 * conj w ^ 2 := fun w => by
    simp only [hN, nf14]; ring
  have hN1 : ContDiff ℝ 1 N := by
    have hcj : ContDiff ℝ 1 (fun w : ℂ => conj w) := Complex.conjCLE.contDiff
    rw [show N = fun w => w - w ^ 2 * conj w - conj w ^ 3 - w ^ 3 * conj w ^ 2 from funext hNe]
    exact ((contDiff_id.sub ((contDiff_id.pow 2).mul hcj)).sub (hcj.pow 3)).sub
      ((contDiff_id.pow 3).mul (hcj.pow 2))
  have hF1 : ContDiff ℝ 1 F := hV1.comp (hN1.comp hU1)
  have hUcx : ∀ x, U x - Map.cplx x = (g (Map.cplx x).re : ℂ) * Complex.I := fun x => by
    simp only [hU]; ring
  have hre : ∀ x : ℝ², |(Map.cplx x).re| ≤ ‖x‖ := fun x =>
    (Complex.abs_re_le_norm _).trans_eq (Map.norm_cplx x)
  have hNr : ∀ t : ℝ, N t = ((t - 2 * t ^ 3 - t ^ 5 : ℝ) : ℂ) := fun t => by
    simp only [hN, nf14, Complex.conj_ofReal]; push_cast; ring
  have hiter : ∀ x : ℝ², ∀ t : ℝ, U x = t → ∀ j : ℕ, ∃ s : ℝ, U (F^[j] x) = s := by
    intro x t hx j
    induction j with
    | zero => exact ⟨t, by simpa using hx⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨s - 2 * s ^ 3 - s ^ 5, ?_⟩
      rw [Function.iterate_succ_apply', hUF, hs, hNr]
  have hrI : ∀ u : ℝ, ‖(u : ℂ) * Complex.I‖ = |u| := fun u => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∀ (u : ℝ) (a : ℝ), |u| ≤ a → u ^ 2 ≤ a ^ 2 := fun u a hua => by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hua 2
  have hUn : ∀ x : ℝ², ‖U x‖ ≤ ‖x‖ + ‖x‖ ^ 2 := fun x => by
    have h1 := norm_add_le (Map.cplx x) ((g (Map.cplx x).re : ℂ) * Complex.I)
    rw [Map.norm_cplx, hrI] at h1
    have h2 := (hgsq (Map.cplx x).re).trans (hsq _ _ (hre x))
    simp only [hU]; linarith
  have hVn : ∀ w : ℂ, ‖V w‖ ≤ ‖w‖ + ‖w‖ ^ 2 := fun w => by
    have h1 := norm_sub_le w ((g w.re : ℂ) * Complex.I)
    rw [hrI] at h1
    have h2 := (hgsq w.re).trans (hsq _ _ (Complex.abs_re_le_norm w))
    simp only [hV, Map.norm_ofCplx]; linarith
  have hNn : ∀ w : ℂ, ‖N w‖ ≤ ‖w‖ + 2 * ‖w‖ ^ 3 + ‖w‖ ^ 5 := fun w => by
    rw [hNe]
    have h1 := norm_sub_le (w - w ^ 2 * conj w - conj w ^ 3) (w ^ 3 * conj w ^ 2)
    have h2 := norm_sub_le (w - w ^ 2 * conj w) (conj w ^ 3)
    have h3 := norm_sub_le w (w ^ 2 * conj w)
    simp only [norm_mul, norm_pow, Complex.norm_conj] at h1 h2 h3
    have e3 : ‖w‖ ^ 2 * ‖w‖ = ‖w‖ ^ 3 := by ring
    have e5 : ‖w‖ ^ 3 * ‖w‖ ^ 2 = ‖w‖ ^ 5 := by ring
    linarith
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t + t ^ 2 ≤ 2 * t ∧ t + 2 * t ^ 3 + t ^ 5 ≤ 4 * t :=
    fun t h0 h1 => by
      have a2 := pow_le_of_le_one h0 h1 (two_ne_zero)
      have a3 := pow_le_of_le_one h0 h1 (by norm_num : (3 : ℕ) ≠ 0)
      have a5 := pow_le_of_le_one h0 h1 (by norm_num : (5 : ℕ) ≠ 0)
      constructor <;> linarith
  have hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [hUcx, hrI, one_mul, norm_pow, norm_norm]
    exact (hgsq _).trans (hsq _ _ (hre x))
  have hD : (fun x => U (F x) - nf14 1 (-1) (-1) (-1) 0 0 (U x)) =O[𝓝 0]
      (fun x => ‖x‖ ^ 6) := by
    have : (fun x => U (F x) - nf14 1 (-1) (-1) (-1) 0 0 (U x)) = fun _ => (0 : ℂ) :=
      funext fun x => by rw [hUF, sub_self]
    rw [this]; exact Asymptotics.isBigO_zero _ _
  have hFx : F =O[𝓝 0] (fun x => ‖x‖) := by
    refine Asymptotics.IsBigO.of_bound 16 (Metric.eventually_nhds_iff.2 ⟨1 / 8, by norm_num,
      fun x hx => ?_⟩)
    rw [dist_zero_right] at hx
    rw [Real.norm_eq_abs, abs_norm]
    have a0 := norm_nonneg x
    have hb := (hUn x).trans (hsmall _ a0 (by linarith)).1
    have hb1 : ‖U x‖ ≤ 1 := by linarith
    have hc := (hNn (U x)).trans (hsmall _ (norm_nonneg _) hb1).2
    have hc1 : ‖N (U x)‖ ≤ 1 := by linarith
    have hd := (hVn (N (U x))).trans (hsmall _ (norm_nonneg _) hc1).1
    show ‖V (N (U x))‖ ≤ 16 * ‖x‖
    linarith
  -- the points `r (1 − i r sin log r)` are in `𝓕`
  set φ₀ : ℝ → ℝ := fun r => -(r * Real.sin (Real.log r)) with hφ₀
  have hφ₀m : ∀ r ∈ Set.Ioo (0 : ℝ) 1, φ₀ r ∈ Set.Icc (-1 : ℝ) 1 := fun r hr => by
    have h := Real.abs_sin_le_one (Real.log r)
    have : |r * Real.sin (Real.log r)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr.1]; nlinarith [abs_nonneg (Real.sin (Real.log r)), hr.2]
    exact ⟨by simp only [hφ₀]; linarith [le_abs_self (r * Real.sin (Real.log r))],
      by simp only [hφ₀]; linarith [neg_abs_le (r * Real.sin (Real.log r))]⟩
  have hfast : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
      quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1))
        (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (φ₀ r : ℂ) * Complex.I))))) ≤
      lam * quartic (-(-1 : ℂ) / (-1))
        (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (φ₀ r : ℂ) * Complex.I))))) := by
    intro r hr lam hlam
    refine Eventually.of_forall fun j => ?_
    have hst : U (Map.ofCplx ((r : ℂ) * 1 * (1 + (φ₀ r : ℂ) * Complex.I))) = (r : ℂ) := by
      simp only [hU, Map.cplx_ofCplx]
      have : ((r : ℂ) * 1 * (1 + (φ₀ r : ℂ) * Complex.I)).re = r := by simp
      rw [this]; simp only [hg, hφ₀]; push_cast; ring
    obtain ⟨s, hs⟩ := hiter _ r hst j
    rw [hs]
    have e1 : ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1)) = 1 := by simp
    have e2 : (-(-1 : ℂ) / (-1)) = -1 := by norm_num
    rw [e1, e2]
    unfold quartic
    rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, one_mul,
      Complex.ofReal_re, neg_one_mul, Complex.neg_re, Complex.ofReal_re, pow_abs]
    have : 0 ≤ s ^ 4 := by positivity
    rw [abs_of_nonneg this]
    nlinarith
  -- `φ₀ r / r = −sin log r` and `φ₀' = −(sin + cos)(log r)` oscillate
  have hsin0 : ∀ k : ℕ, Real.sin (Real.log (Real.exp (0 - k * (2 * Real.pi)))) = 0 := fun k => by
    rw [Real.log_exp, Real.sin_sub_nat_mul_two_pi, Real.sin_zero]
  have hcos0 : ∀ k : ℕ, Real.cos (Real.log (Real.exp (0 - k * (2 * Real.pi)))) = 1 := fun k => by
    rw [Real.log_exp, Real.cos_sub_nat_mul_two_pi, Real.cos_zero]
  have hsin1 : ∀ k : ℕ,
      Real.sin (Real.log (Real.exp (-(Real.pi / 2) - k * (2 * Real.pi)))) = -1 := fun k => by
    rw [Real.log_exp, Real.sin_sub_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hsin2 : ∀ k : ℕ, Real.sin (Real.log (Real.exp (-Real.pi - k * (2 * Real.pi)))) = 0 :=
    fun k => by rw [Real.log_exp, Real.sin_sub_nat_mul_two_pi, Real.sin_neg, Real.sin_pi, neg_zero]
  have hcos2 : ∀ k : ℕ, Real.cos (Real.log (Real.exp (-Real.pi - k * (2 * Real.pi)))) = -1 :=
    fun k => by rw [Real.log_exp, Real.cos_sub_nat_mul_two_pi, Real.cos_neg, Real.cos_pi]
  have hev : ∀ (c ε : ℝ), 0 < ε →
      ∀ᶠ k : ℕ in atTop, Real.exp (c - k * (2 * Real.pi)) ∈ Set.Ioo 0 ε := fun c ε hε =>
    exp_seq_tendsto c (Ioo_mem_nhdsGT hε)
  have hratio : ∀ (f : ℝ → ℝ) (ε : ℝ), 0 < ε →
      (∀ r ∈ Set.Ioo 0 ε, f r = -Real.sin (Real.log r)) → ¬ ∃ a, Tendsto f (𝓝[>] 0) (𝓝 a) :=
    fun f ε hε hf => no_limit_of_two_seq (exp_seq_tendsto 0) (exp_seq_tendsto (-(Real.pi / 2)))
      ((hev 0 ε hε).mono fun k hk => by rw [hf _ hk, hsin0, neg_zero])
      ((hev _ ε hε).mono fun k hk => by rw [hf _ hk, hsin1, neg_neg]) (by norm_num)
  have hφ₀d : ∀ r, 0 < r →
      HasDerivAt φ₀ (-(Real.sin (Real.log r) + Real.cos (Real.log r))) r := fun r hr => by
    have h := ((hasDerivAt_id r).mul ((Real.hasDerivAt_log hr.ne').sin)).neg
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  refine ⟨F, U, by simp, by unfold r14BoundaryCoeff; norm_num, hUx, hUF, hFx, hF1, hU1,
    ⟨3, 1, one_pos, fun x x' _ _ => ?_⟩, ?_, ?_⟩
  · rw [hUcx, hUcx, ← sub_mul, ← Complex.ofReal_sub, hrI]
    refine (hglip _ _).trans ?_
    have hd : |(Map.cplx x').re - (Map.cplx x).re| ≤ ‖x' - x‖ := by
      rw [← Complex.sub_re, ← Map.cplx_sub]; exact hre _
    have hm : max |(Map.cplx x).re| |(Map.cplx x').re| ≤ max ‖x‖ ‖x'‖ :=
      max_le_max (hre x) (hre x')
    have := mul_le_mul hm hd (abs_nonneg _) (by positivity)
    nlinarith
  · -- no second-order expansion: it would give `φ₀ r / r = −sin log r` a limit
    rintro ⟨B, hB⟩
    have hζ : (1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1) * 1 ^ 4 = 1 := by simp
    obtain ⟨hlim, -⟩ := resonance14_fast_curve_slope (μ := 1) (c := -1) (d := -1) (c₂ := -1)
      (e₁ := 0) (e₀ := 0) (by simp) (by simp) hUx hD hFx (by simp) rfl
      (by unfold r14BoundaryCoeff; norm_num) B hB hζ one_pos
      fun r hr => ⟨hφ₀m r hr, hfast r hr⟩
    exact hratio (fun r => φ₀ r / r) 1 one_pos (fun r hr => by
      simp only [hφ₀]; field_simp [hr.1.ne']) ⟨_, hlim⟩
  -- every `φ` describing `𝓕` is `φ₀` near `0`
  intro r₁ hr₁ φ hφ
  set ε := min r₁ 1 with hε
  have hε0 : 0 < ε := lt_min hr₁ one_pos
  have hφeq : ∀ r ∈ Set.Ioo 0 ε, φ r = φ₀ r := fun r hr => by
    have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    exact ((hφ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ (φ₀ r) (hφ₀m r hr1)).1
      (hfast r hr1)).symm
  have hφd : ∀ r ∈ Set.Ioo 0 ε,
      HasDerivAt φ (-(Real.sin (Real.log r) + Real.cos (Real.log r))) r := fun r hr => by
    refine (hφ₀d r hr.1).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact hφeq s hs
  refine ⟨ε, hε0, fun r hr => ⟨hφeq r hr, hφd r hr⟩, ?_, ?_⟩
  · exact hratio (fun r => φ r / r) ε hε0 fun r hr => by
      simp only [hφeq r hr, hφ₀]; field_simp [hr.1.ne']
  · have hder : ∀ r ∈ Set.Ioo 0 ε,
        deriv φ r = -(Real.sin (Real.log r) + Real.cos (Real.log r)) :=
      fun r hr => (hφd r hr).deriv
    exact no_limit_of_two_seq (exp_seq_tendsto 0) (exp_seq_tendsto (-Real.pi))
      ((hev 0 ε hε0).mono fun k hk => by rw [hder _ hk, hsin0, hcos0])
      ((hev _ ε hε0).mono fun k hk => by rw [hder _ hk, hsin2, hcos2]) (by norm_num)

end powerlib.Map.StrongResonanceFastCurveSlope
