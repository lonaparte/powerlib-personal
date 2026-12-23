import theorem.Map.StrongResonanceBoundary
import theorem.Asymptotics.TaylorUniqueness
import Mathlib.Analysis.PSeries

/-! # Strong resonance `1:4` on the band `|d| = |c₁|`: the fast curve

`theorem/Map/StrongResonanceBoundary.lean` decides the band `ℓ₁ = Re(μ̄ c₁) < 0`, `|d| = |c₁|` for
`Λ > 0` (stable, with the rates `k^{−1/2} ≲ ‖Fᵏ y‖ ≲ k^{−1/4}`) and describes the set `𝓕` of
starts whose orbits are eventually in every closed sector around the fast ray `η = μ² c̄₁/d`: its
orbits decay like `k^{−1/2}`, near `0` it is cut out by one closed sector, and it meets every
segment `r ζ (1 + iτ)`, `|τ| ≤ 1`, across the four fast half-rays `ℝ₊ ζ` (`η ζ⁴ = 1`). This
module shows that, under a Lipschitz control of the remainders, it meets each such segment in
exactly one point, which depends continuously on `r`: near `0`, `𝓕` is a curve over each fast
half-ray.

* **The coordinate** `z = ξ w²` (`ξ² = η`, `|ξ| = 1`) in the rotating frame `w ↦ w + A w² w̄ −
  A κ̄ w̄³ + quint + R` (`A = μ̄ c₁`, `κ = −c₁/d`): the cubic step of `z` is real,
  `2 ξ w cub(w) = 4|w|² Re(A z)` (`step_z`), so `Im z` is a first integral of the cubic step and
  the fast sector is `|Im z| ≤ s |Re z|`, `Re z > 0`.
* **One step of two orbits** (`one_step`): if the remainders are `O(‖w‖⁶)` and Lipschitz with
  constant `O(‖w‖⁵)`, two nearby points of the sector whose difference `D = z' − z` lies in the
  cone `|Re D| ≤ M |Im D|` keep the cone, and `|Im D| / Re z` grows by the factor
  `1 + |Re A| Re z`; since `Re z ≍ ‖w‖²` and `∑ ‖wₙ‖² = ∞` (the lower rate `‖Fᵏ y‖² ≳ 1/k` of
  `resonance14_boundary_dichotomy`), the ratio would grow without bound, against the sector
  bound `|Im D| ≤ 4 s Re z`: two such orbits coincide (`pair_unique`).
* **Two orbits without the cone** (`pair_step`, `pair_lin`): for two nearby points of the sector
  with `|D| ≤ θ Re z`, one step contracts `Re D` by `1 − 7 |Re A| Re z` and moves `Im D` only by
  `O((Re z)² |D|)`; since `Re zₙ₊₁ ≤ Re zₙ − 2 |Re A| (Re zₙ)²` gives `∑ (Re zₙ)² ≤ Re z₀/(2|Re A|)`
  and `Im Dₙ → 0`, the transversal part of the separation of two such orbits is second order:
  `|Im D₀| ≤ C Re z₀ (|Re D₀| + |Im D₀|)`.
* **The transversal** (`transversal_geom`, `transversal_pair`, `transversal_unique`): two points
  of `𝓕` on one segment `r ζ (1 + iτ)` start in that cone (`|τ|, |τ'| ≤ s`, and
  `D ≈ 2 i r² (τ' − τ)`), so they coincide; two points `r ζ (1 + iτ)`, `r' ζ (1 + iτ')` of `𝓕` at
  nearby radii `r ≤ r' ≤ 9r/8` start in that cone unless `|r' τ' − r τ| ≤ 3 (r' − r)`
  (`D ≈ (r' − r)(r' + r) + 2 i r' (r' τ' − r τ)`), so that bound holds; with `pair_lin` and the
  rate `|τ| = O(r)` the bound sharpens to `|τ' − τ| ≤ L (r' − r)` for `r ≤ r' ≤ (1 + c₀) r`
  (`transversal_lin`, second part of `transversal_unique`:
  `Im D = 2 r' (r' τ' − r τ) + O(r² (r' − r))` is `O(r³ (r' − r))`). One rotating-frame setup
  in `transversal_unique` serves both two-radius bounds.
* **The curve** (**`resonance14_fast_curve`**): for every fast half-ray there is `φ`, continuous on
  `(0, r₁)`, with `r ζ (1 + iτ) ∈ 𝓕 ⟺ τ = φ r` for `|τ| ≤ 1`, `0 < r < r₁` (existence: the fourth
  part of `resonance14_boundary_dichotomy`; continuity: the graph is closed and `[−1, 1]` is
  compact), `r ↦ r φ r` is `3`-Lipschitz on `(0, r₁)` (the two-radius bound, chained over
  radii, `chain_ratio`), `φ` itself is Lipschitz on `(0, r₁)` with a uniform constant
  (`transversal_unique`, chained over radii; near `0` the constant is explicit,
  `11610 (20 S + 4 K + 2 (6 ‖c₁‖ + 5 S + K)²) / |Re(μ̄ c₁)| + 3 C₅ + 40 K₀ + 50 K₄`, in the
  constants `K₀, K₁, K₃, K₄` of the four bounds, `K = 64 K₁ + 32 K₃`,
  `S = ‖c₂‖ + ‖e₁‖ + ‖e₀‖`, and any rate constant `C₅` of `φ`), and `|φ r| ≤ C r`: the curve is
  tangent to the half-ray at rate `O(r)`
  (`fast_tau_rate`: along a fast orbit `Im zₙ` moves only by the fifth-order part of the step,
  `|Δ Im zₙ| ≲ ‖wₙ‖⁶`, the sector rate `‖Fⁿ y‖² ≲ ‖y‖²/(1 + n ‖y‖²)` makes the sum `O(r⁴)` and
  `Im zₙ → 0`, so `Im z₀ = 2 r² τ + O(r³)` is `O(r⁴)`).
* **Not differentiable in general** (`resonance14_fast_curve_not_differentiable`): for the shear
  `U = cplx + i u |u| |sin log |u||` (`u = Re cplx x`) and `F = U⁻¹ ∘ nf14 ∘ U` all hypotheses
  hold, `𝓕` is `U⁻¹` of the real axis, and `φ r = −r |sin log r|` near `0`, which has a corner
  at every `exp(−2πk)`: the Lipschitz bound is the best regularity these hypotheses give
  (with `F`, `U` of class `C¹` the curve is `C¹`:
  `theorem/Map/StrongResonanceFastCurveSmooth.lean`).

Scope.
* Planar maps `F : ℝ² → ℝ²` and coordinates `U = cplx + O(‖x‖²)` as in
  `theorem/Map/StrongResonanceBoundary.lean` (`F`, `U` continuous, `F = O(‖x‖)`,
  `U ∘ F − nf14 ∘ U = O(‖x‖⁶)`, `ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`), plus two Lipschitz hypotheses
  near `0`: `‖(U ∘ F − nf14 ∘ U)(x') − (U ∘ F − nf14 ∘ U)(x)‖ ≤ K max(‖x‖, ‖x'‖)⁵ ‖U x' − U x‖` and
  `‖(U − cplx)(x') − (U − cplx)(x)‖ ≤ K max(‖x‖, ‖x'‖) ‖x' − x‖`. Both hold when `F` and `U` are
  `C¹` with these remainders of order six and two at the level of the derivative (e.g. smooth `F`
  and the polynomial `U` of `theorem/Map/StrongResonanceNormalForm.lean`): `lipschitz_of_fderiv`
  derives both from `‖D(U ∘ F − nf14 ∘ U)(z)‖ ≤ K ‖z‖⁵` and `‖D(U − cplx)(z)‖ ≤ K ‖z‖` near `0`
  (mean value inequality), and `lipschitz_of_jet` derives these derivative bounds from
  smoothness alone: `U − cplx` of class `C²` and `U ∘ F − nf14 ∘ U` of class `C⁶`, with the value
  bounds `hUx`, `hD` of the theorem; their jets vanish (`iteratedFDeriv_eq_zero_of_isLittleO`:
  uniqueness of the Taylor polynomial) and `norm_fderiv_le_of_iteratedFDeriv_eq_zero` bounds the
  derivatives (both in `theorem/Asymptotics/TaylorUniqueness.lean`). The curve is continuous,
  `r ↦ r φ r` is `3`-Lipschitz, `φ` is Lipschitz on `(0, r₁)` (near `0` with an explicit
  constant in the constants of the four bounds and a rate constant of `φ`; the rate constant
  itself comes from `resonance14_boundary` and is not explicit), and the curve is tangent to the
  fast half-ray at rate `O(r)` (`|φ r| ≤ C r`). Under these hypotheses `φ` need not be
  differentiable on any `(0, r₂)` (`resonance14_fast_curve_not_differentiable`); with `F` and
  `U` of class `C¹` near `0` in addition, `φ` is `C¹` on `(0, r₁)`
  (`theorem/Map/StrongResonanceFastCurveSmooth.lean`, `resonance14_fast_curve_contDiff`: the
  derivative cocycle along the fast orbits has one cone direction). At `r = 0`:
  `theorem/Map/StrongResonanceFastCurveSlope.lean` gives the slope `φ r / r → −Im(ζ̄ B(ζ, ζ))`
  when `U = cplx + B(x, x) + o(‖x‖²)` (`resonance14_fast_curve_slope`) and a `C¹`
  counterexample without slope (`resonance14_fast_curve_no_slope`); when `D(U − cplx)` is
  differentiable at `0`, `φ'` has the limit `−½ Im(ζ̄ D²(U − cplx)(0)(ζ, ζ))` at `0⁺` and `φ` is
  `C¹` on `[0, r₁)` (`resonance14_fast_curve_contDiff`). No invariant circles.
* Generic; nothing here describes a physical system (foundation).

Source: the open item of `theorem/Map/StrongResonanceBoundary.lean` (Scope: "Not proved for
general `F`: that `𝓕` is a single curve … uniqueness needs … derivative (Lipschitz) control of
the remainder"); Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
§35; Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5.4; the closed graph
theorem `continuous_of_isClosed_graph`.

Results.
* `cub_lip`, `quint_lip`, `rest_lip`, `step_z`, `one_step`, `pair_unique` — two orbits in the
  sector (private); `pair_step`, `pair_lin` — one step of a pair and the second-order
  transversal separation (public: `theorem/Map/StrongResonanceFastCurveSmooth.lean` takes their
  limits along the derivative cocycle).
* `im_sq_le_of_quartic`, `nf14_frame`, `quartic_conj_pow` — the sector in `z = ξ w²`, the
  rotating frame, `quartic` in the frame (public, for the same module); `tau_small`,
  `cone_init`, `transversal_geom`, `transversal_pair`, `transversal_lin`, `transversal_unique`,
  `cube_tele`, `tau_le_of_im`, `chain_ratio` — the transversal (private).
* `fast_tau_rate` — the rate of tangency: on `𝓕`, `Im (ζ^{−2} (U y)²) = O(r⁴)` and `τ = O(r)`.
* **`resonance14_fast_curve`** — `𝓕` meets each segment across a fast half-ray in exactly one
  point `φ r`, `φ` continuous and Lipschitz (explicit constant near `0`), `r ↦ r φ r`
  `3`-Lipschitz, `|φ r| ≤ C r`, `φ r → 0` as `r → 0⁺`.
* `resonance14_fast_curve_not_differentiable` — under the same hypotheses `φ` need not be
  differentiable (`deriv_eq_zero_of_differentiableAt_abs`, `kink_lip`, `kink_lip_abs`, private).
* `lipschitz_of_fderiv` — its two Lipschitz hypotheses from derivative bounds of the remainders
  (`mvt_ball`, private).
* `lipschitz_of_jet` — the two Lipschitz hypotheses from `C²`/`C⁶` smoothness of `U − cplx` and of
  the remainder together with the value bounds `O(‖x‖²)`, `O(‖x‖⁶)`.
  The generic Taylor uniqueness it uses (`iteratedFDeriv_eq_zero_of_isLittleO`,
  `norm_fderiv_le_of_iteratedFDeriv_eq_zero`) is in `theorem/Asymptotics/TaylorUniqueness.lean`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceBoundary.lean` under extra hypotheses.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map.StrongResonanceFastCurve

open Filter Topology ComplexConjugate StrongResonanceBoundary
open powerlib.Asymptotics (norm_fderiv_le_of_iteratedFDeriv_eq_zero
  iteratedFDeriv_eq_zero_of_isLittleO)

/-! ## Lipschitz bounds of the normal form -/

section Lipschitz

variable {A κ p q s : ℂ}

/-- `‖aⁱ āʲ − bⁱ b̄ʲ‖ ≤ (i + j) ρ^{i+j−1} ‖a − b‖` on the closed ball of radius `ρ`. -/
@[tmio T, powerlib_foundation] private theorem norm_mono_sub_le {a b : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ)
    (hb : ‖b‖ ≤ ρ) (i j : ℕ) :
    ‖a ^ i * conj a ^ j - b ^ i * conj b ^ j‖ ≤ (i + j) * ρ ^ (i + j - 1) * ‖a - b‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg a).trans ha
  have e : a ^ i * conj a ^ j - b ^ i * conj b ^ j =
      (a ^ i - b ^ i) * conj a ^ j + b ^ i * (conj a ^ j - conj b ^ j) := by ring
  have hc : ‖conj a - conj b‖ = ‖a - b‖ := by rw [← map_sub, Complex.norm_conj]
  have h1 := NeimarkSackerHigher.norm_pow_sub_pow_le ha hb i
  have h2 := NeimarkSackerHigher.norm_pow_sub_pow_le (x := conj a) (y := conj b) (M := ρ)
    (by rw [Complex.norm_conj]; exact ha) (by rw [Complex.norm_conj]; exact hb) j
  rw [hc] at h2
  have k1 : ‖(a ^ i - b ^ i) * conj a ^ j‖ ≤ i * ρ ^ (i + j - 1) * ‖a - b‖ := by
    rw [norm_mul, norm_pow, Complex.norm_conj]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp
    · calc ‖a ^ i - b ^ i‖ * ‖a‖ ^ j ≤ (i * ρ ^ (i - 1) * ‖a - b‖) * ρ ^ j :=
            mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) ha j) (by positivity)
              (by positivity)
        _ = i * ρ ^ (i + j - 1) * ‖a - b‖ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
          rw [show 0 + k + 1 + j - 1 = k + j by omega, show 0 + k + 1 - 1 = k by omega]; ring
  have k2 : ‖b ^ i * (conj a ^ j - conj b ^ j)‖ ≤ j * ρ ^ (i + j - 1) * ‖a - b‖ := by
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · calc ‖b‖ ^ i * ‖conj a ^ j - conj b ^ j‖ ≤ ρ ^ i * (j * ρ ^ (j - 1) * ‖a - b‖) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb i) h2 (norm_nonneg _)
              (by positivity)
        _ = j * ρ ^ (i + j - 1) * ‖a - b‖ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
          rw [show i + (0 + k + 1) - 1 = i + k by omega, show 0 + k + 1 - 1 = k by omega]; ring
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ i * ρ ^ (i + j - 1) * ‖a - b‖ + j * ρ ^ (i + j - 1) * ‖a - b‖ := add_le_add k1 k2
    _ = _ := by ring

/-- The cubic part is `6 ‖A‖ ρ²`-Lipschitz on the ball of radius `ρ`. -/
@[tmio T, powerlib_foundation] private theorem cub_lip (hk : κ * conj κ = 1) {a b : ℂ} {ρ : ℝ}
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) : ‖cub A κ a - cub A κ b‖ ≤ 6 * ‖A‖ * ρ ^ 2 * ‖a - b‖ := by
  have hκn : ‖conj κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    rw [Complex.norm_conj]; nlinarith [norm_nonneg κ]
  have e : cub A κ a - cub A κ b = A * (a ^ 2 * conj a ^ 1 - b ^ 2 * conj b ^ 1) -
      A * conj κ * (a ^ 0 * conj a ^ 3 - b ^ 0 * conj b ^ 3) := by simp only [cub]; ring
  have h1 := norm_mono_sub_le ha hb 2 1
  have h2 := norm_mono_sub_le ha hb 0 3
  norm_num at h1 h2
  rw [e]
  calc _ ≤ ‖A * (a ^ 2 * conj a ^ 1 - b ^ 2 * conj b ^ 1)‖ +
        ‖A * conj κ * (a ^ 0 * conj a ^ 3 - b ^ 0 * conj b ^ 3)‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * (3 * ρ ^ 2 * ‖a - b‖) + ‖A‖ * 1 * (3 * ρ ^ 2 * ‖a - b‖) := by
      rw [norm_mul, norm_mul, norm_mul, hκn]
      simp only [pow_one, pow_zero, one_mul]
      gcongr
    _ = _ := by ring

/-- The quintic part is `5 (‖p‖ + ‖q‖ + ‖s‖) ρ⁴`-Lipschitz on the ball of radius `ρ`. -/
@[tmio T, powerlib_foundation] private theorem quint_lip {a b : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ)
    (hb : ‖b‖ ≤ ρ) :
    ‖quint p q s a - quint p q s b‖ ≤ 5 * (‖p‖ + ‖q‖ + ‖s‖) * ρ ^ 4 * ‖a - b‖ := by
  have e : quint p q s a - quint p q s b = p * (a ^ 3 * conj a ^ 2 - b ^ 3 * conj b ^ 2) +
      q * (a ^ 1 * conj a ^ 4 - b ^ 1 * conj b ^ 4) +
      s * (a ^ 5 * conj a ^ 0 - b ^ 5 * conj b ^ 0) := by simp only [quint]; ring
  have h1 := norm_mono_sub_le ha hb 3 2
  have h2 := norm_mono_sub_le ha hb 1 4
  have h3 := norm_mono_sub_le ha hb 5 0
  norm_num at h1 h2 h3
  rw [e]
  calc _ ≤ ‖p * (a ^ 3 * conj a ^ 2 - b ^ 3 * conj b ^ 2)‖ +
        ‖q * (a ^ 1 * conj a ^ 4 - b ^ 1 * conj b ^ 4)‖ +
        ‖s * (a ^ 5 * conj a ^ 0 - b ^ 5 * conj b ^ 0)‖ := norm_add₃_le
    _ ≤ ‖p‖ * (5 * ρ ^ 4 * ‖a - b‖) + ‖q‖ * (5 * ρ ^ 4 * ‖a - b‖) +
        ‖s‖ * (5 * ρ ^ 4 * ‖a - b‖) := by
      simp only [norm_mul, pow_one, pow_zero, mul_one]
      gcongr
    _ = _ := by ring

/-- **The fifth-order part of the step of `ξ w²` is Lipschitz of order `ρ⁵`.** For the step
`w ↦ w + cub A κ w + quint p q s w + R` (`‖R‖ ≤ K ρ⁶`, `R` `K ρ⁵`-Lipschitz along the pair),
`ξ (w + …)² = ξ w² + 2 ξ w cub A κ w + E` with
`E = ξ (2 w (quint p q s w + R) + (cub A κ w + quint p q s w + R)²)`, and `E` is
`C ρ⁵`-Lipschitz on the ball of radius `ρ ≤ 1`. -/
@[tmio T, powerlib_foundation] private theorem rest_lip (hk : κ * conj κ = 1) {K : ℝ}
    (hK : 0 ≤ K) {ξ a b Ra Rb : ℂ} {ρ : ℝ} (hξ : ‖ξ‖ = 1) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ)
    (hρ1 : ρ ≤ 1) (hRa : ‖Ra‖ ≤ K * ρ ^ 6) (hRb : ‖Rb‖ ≤ K * ρ ^ 6)
    (hRab : ‖Ra - Rb‖ ≤ K * ρ ^ 5 * ‖a - b‖) :
    ‖ξ * (2 * a * (quint p q s a + Ra) + (cub A κ a + quint p q s a + Ra) ^ 2) -
        ξ * (2 * b * (quint p q s b + Rb) + (cub A κ b + quint p q s b + Rb) ^ 2)‖ ≤
      (20 * (‖p‖ + ‖q‖ + ‖s‖) + 4 * K + 2 * (6 * ‖A‖ + 5 * (‖p‖ + ‖q‖ + ‖s‖) + K) ^ 2) *
        ρ ^ 5 * ‖a - b‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg a).trans ha
  set Sq := ‖p‖ + ‖q‖ + ‖s‖ with hSq
  set L₀ := 6 * ‖A‖ + 5 * Sq + K with hL₀
  have hSq0 : 0 ≤ Sq := by positivity
  have hL0 : 0 ≤ L₀ := by positivity
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by rw [norm_zero]; exact hρ
  have cub0 : cub A κ 0 = 0 := by simp [cub]
  have quint0 : quint p q s 0 = 0 := by simp [quint]
  have hcab := cub_lip (A := A) hk ha hb
  have hqab := quint_lip (p := p) (q := q) (s := s) ha hb
  have hca : ‖cub A κ a‖ ≤ 6 * ‖A‖ * ρ ^ 3 := by
    have := cub_lip (A := A) hk ha h0
    rw [cub0, sub_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ ≤ 6 * ‖A‖ * ρ ^ 2 * ρ := by gcongr
      _ = _ := by ring
  have hcb : ‖cub A κ b‖ ≤ 6 * ‖A‖ * ρ ^ 3 := by
    have := cub_lip (A := A) hk hb h0
    rw [cub0, sub_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ ≤ 6 * ‖A‖ * ρ ^ 2 * ρ := by gcongr
      _ = _ := by ring
  have hqa : ‖quint p q s a‖ ≤ 5 * Sq * ρ ^ 5 := by
    have := quint_lip (p := p) (q := q) (s := s) ha h0
    rw [quint0, sub_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ ≤ 5 * Sq * ρ ^ 4 * ρ := by gcongr
      _ = _ := by ring
  have hqb : ‖quint p q s b‖ ≤ 5 * Sq * ρ ^ 5 := by
    have := quint_lip (p := p) (q := q) (s := s) hb h0
    rw [quint0, sub_zero, sub_zero] at this
    calc _ ≤ _ := this
      _ ≤ 5 * Sq * ρ ^ 4 * ρ := by gcongr
      _ = _ := by ring
  have p53 : ρ ^ 5 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p63 : ρ ^ 6 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p65 : ρ ^ 6 ≤ ρ ^ 5 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p42 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  have p52 : ρ ^ 5 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
  set δ := ‖a - b‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  -- the pieces
  have hXa : ‖cub A κ a + quint p q s a + Ra‖ ≤ L₀ * ρ ^ 3 := by
    have := norm_add₃_le (a := cub A κ a) (b := quint p q s a) (c := Ra)
    have : 5 * Sq * ρ ^ 5 ≤ 5 * Sq * ρ ^ 3 := by gcongr
    have : K * ρ ^ 6 ≤ K * ρ ^ 3 := by gcongr
    have e1 : L₀ * ρ ^ 3 = 6 * ‖A‖ * ρ ^ 3 + 5 * Sq * ρ ^ 3 + K * ρ ^ 3 := by rw [hL₀]; ring
    linarith
  have hXb : ‖cub A κ b + quint p q s b + Rb‖ ≤ L₀ * ρ ^ 3 := by
    have := norm_add₃_le (a := cub A κ b) (b := quint p q s b) (c := Rb)
    have : 5 * Sq * ρ ^ 5 ≤ 5 * Sq * ρ ^ 3 := by gcongr
    have : K * ρ ^ 6 ≤ K * ρ ^ 3 := by gcongr
    have e1 : L₀ * ρ ^ 3 = 6 * ‖A‖ * ρ ^ 3 + 5 * Sq * ρ ^ 3 + K * ρ ^ 3 := by rw [hL₀]; ring
    linarith
  have hXab : ‖(cub A κ a + quint p q s a + Ra) - (cub A κ b + quint p q s b + Rb)‖ ≤
      L₀ * ρ ^ 2 * δ := by
    have e : (cub A κ a + quint p q s a + Ra) - (cub A κ b + quint p q s b + Rb) =
        (cub A κ a - cub A κ b) + (quint p q s a - quint p q s b) + (Ra - Rb) := by ring
    rw [e]
    have := norm_add₃_le (a := cub A κ a - cub A κ b) (b := quint p q s a - quint p q s b)
      (c := Ra - Rb)
    have : 5 * Sq * ρ ^ 4 * δ ≤ 5 * Sq * ρ ^ 2 * δ := by gcongr
    have : K * ρ ^ 5 * δ ≤ K * ρ ^ 2 * δ := by gcongr
    have e1 : L₀ * ρ ^ 2 * δ = 6 * ‖A‖ * ρ ^ 2 * δ + 5 * Sq * ρ ^ 2 * δ + K * ρ ^ 2 * δ := by
      rw [hL₀]; ring
    linarith
  have hsq : ‖(cub A κ a + quint p q s a + Ra) ^ 2 - (cub A κ b + quint p q s b + Rb) ^ 2‖ ≤
      2 * L₀ ^ 2 * ρ ^ 5 * δ := by
    have e : ∀ X Y : ℂ, X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) := fun X Y => by ring
    rw [e, norm_mul]
    have hs : ‖(cub A κ a + quint p q s a + Ra) + (cub A κ b + quint p q s b + Rb)‖ ≤
        2 * (L₀ * ρ ^ 3) := (norm_add_le _ _).trans (by linarith)
    calc _ ≤ (L₀ * ρ ^ 2 * δ) * (2 * (L₀ * ρ ^ 3)) :=
          mul_le_mul hXab hs (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hq2 : ‖2 * a * quint p q s a - 2 * b * quint p q s b‖ ≤ 20 * Sq * ρ ^ 5 * δ := by
    have e : 2 * a * quint p q s a - 2 * b * quint p q s b =
        2 * ((a - b) * quint p q s a + b * (quint p q s a - quint p q s b)) := by ring
    rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖(a - b) * quint p q s a‖ ≤ δ * (5 * Sq * ρ ^ 5) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hqa hδ0
    have h2 : ‖b * (quint p q s a - quint p q s b)‖ ≤ ρ * (5 * Sq * ρ ^ 4 * δ) := by
      rw [norm_mul]; exact mul_le_mul hb hqab (norm_nonneg _) hρ
    have := norm_add_le ((a - b) * quint p q s a) (b * (quint p q s a - quint p q s b))
    have e1 : δ * (5 * Sq * ρ ^ 5) = 5 * Sq * ρ ^ 5 * δ := by ring
    have e2 : ρ * (5 * Sq * ρ ^ 4 * δ) = 5 * Sq * ρ ^ 5 * δ := by ring
    linarith
  have hR2 : ‖2 * a * Ra - 2 * b * Rb‖ ≤ 4 * K * ρ ^ 5 * δ := by
    have e : 2 * a * Ra - 2 * b * Rb = 2 * ((a - b) * Ra + b * (Ra - Rb)) := by ring
    rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖(a - b) * Ra‖ ≤ δ * (K * ρ ^ 5) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hRa.trans (by gcongr)) hδ0
    have h2 : ‖b * (Ra - Rb)‖ ≤ ρ * (K * ρ ^ 5 * δ) := by
      rw [norm_mul]; exact mul_le_mul hb hRab (norm_nonneg _) hρ
    have := norm_add_le ((a - b) * Ra) (b * (Ra - Rb))
    have : ρ * (K * ρ ^ 5 * δ) ≤ 1 * (K * ρ ^ 5 * δ) :=
      mul_le_mul_of_nonneg_right hρ1 (by positivity)
    have e1 : δ * (K * ρ ^ 5) = K * ρ ^ 5 * δ := by ring
    linarith
  have e : ξ * (2 * a * (quint p q s a + Ra) + (cub A κ a + quint p q s a + Ra) ^ 2) -
      ξ * (2 * b * (quint p q s b + Rb) + (cub A κ b + quint p q s b + Rb) ^ 2) =
      ξ * ((2 * a * quint p q s a - 2 * b * quint p q s b) + (2 * a * Ra - 2 * b * Rb) +
        ((cub A κ a + quint p q s a + Ra) ^ 2 - (cub A κ b + quint p q s b + Rb) ^ 2)) := by
    ring
  rw [e, norm_mul, hξ, one_mul]
  refine (norm_add₃_le).trans ?_
  have e1 : (20 * Sq + 4 * K + 2 * L₀ ^ 2) * ρ ^ 5 * δ =
      20 * Sq * ρ ^ 5 * δ + 4 * K * ρ ^ 5 * δ + 2 * L₀ ^ 2 * ρ ^ 5 * δ := by ring
  linarith

/-- **The cubic step of `z = ξ w²` is real.** For `ξ² A = −Ā κ` (`|ξ| = 1`, `|κ| = 1`):
`ξ (w + cub A κ w + quint p q s w + R)² = ξ w² + 4 |w|² Re(A ξ w²) + E` with the fifth-order part
`E` of `rest_lip`; the cubic flow moves `z` along the real axis (`Im z` is its first integral). -/
@[tmio T, powerlib_foundation] private theorem step_z (hk : κ * conj κ = 1) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) (hAξ : A * ξ ^ 2 = -(conj A * κ)) (w R : ℂ) :
    ξ * (w + cub A κ w + quint p q s w + R) ^ 2 = ξ * w ^ 2 +
      ((4 * ‖w‖ ^ 2 * (A * (ξ * w ^ 2)).re : ℝ) : ℂ) +
      ξ * (2 * w * (quint p q s w + R) + (cub A κ w + quint p q s w + R) ^ 2) := by
  have hξc : ξ * conj ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; norm_num
  have key : conj A * conj ξ + A * conj κ * ξ = 0 := by
    linear_combination (conj κ * conj ξ) * hAξ - (A * ξ * conj κ) * hξc - (conj A * conj ξ) * hk
  have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (((A * (ξ * w ^ 2)).re : ℝ) : ℂ) = (A * (ξ * w ^ 2) + conj (A * (ξ * w ^ 2))) / 2 :=
    Complex.re_eq_add_conj _
  have e : ((4 * ‖w‖ ^ 2 * (A * (ξ * w ^ 2)).re : ℝ) : ℂ) =
      4 * ((‖w‖ ^ 2 : ℝ) : ℂ) * (((A * (ξ * w ^ 2)).re : ℝ) : ℂ) := by push_cast; ring
  rw [e, h1, h2]
  simp only [map_mul, map_pow, cub]
  linear_combination (-2 * w * conj w ^ 3) * key

/-- **The linearization of the real cubic flow `ż = 4 |z| Re(A z)` along a pair.** For two points
`z = x + i y`, `z' = x' + i y'` in the sector `|y| ≤ s₀ x` (`x, x' > 0`) at distance `≤ D ≤ θ x`
(`N = |z|`, `N' = |z'|`, `L = Re(A z) = a x − b y`): `4 (N' L' − N L) = 8 a x (x' − x) −
4 b x (y' − y)` up to `4 ‖A‖ (θ + 4 s₀) x D`. -/
@[tmio T, powerlib_foundation] private theorem lin_pair {x y x' y' N N' ar ai nA s₀ θ D : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ s₀ * x) (hy' : |y'| ≤ s₀ * x')
    (hN : N ^ 2 = x ^ 2 + y ^ 2) (hN' : N' ^ 2 = x' ^ 2 + y' ^ 2) (hN0 : 0 ≤ N) (hN0' : 0 ≤ N')
    (hdx : |x' - x| ≤ D) (hdy : |y' - y| ≤ D) (hND : |N' - N| ≤ D) (hDθ : D ≤ θ * x)
    (hLL : |ar * (x' - x) - ai * (y' - y)| ≤ nA * D) (har : |ar| ≤ nA) (hai : |ai| ≤ nA) :
    |4 * (N' * (ar * x' - ai * y') - N * (ar * x - ai * y)) - 8 * ar * x * (x' - x) +
      4 * ai * x * (y' - y)| ≤ 4 * nA * (θ + 4 * s₀) * x * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hdx
  have hnA : 0 ≤ nA := (abs_nonneg _).trans har
  have hs0 : 0 ≤ s₀ := by
    by_contra h; push Not at h
    have : s₀ * x < 0 := mul_neg_of_neg_of_pos h hx
    linarith [abs_nonneg y]
  -- `x ≤ N ≤ x + |y|`
  have hNx : x ≤ N := by
    have : x ^ 2 ≤ N ^ 2 := by rw [hN]; nlinarith [sq_nonneg y]
    exact (pow_le_pow_iff_left₀ hx.le hN0 two_ne_zero).1 this
  have hNy : N ≤ x + |y| := by
    have : N ^ 2 ≤ (x + |y|) ^ 2 := by rw [hN]; nlinarith [abs_nonneg y, sq_abs y]
    exact (pow_le_pow_iff_left₀ hN0 (by positivity) two_ne_zero).1 this
  have hNx' : x' ≤ N' := by
    have : x' ^ 2 ≤ N' ^ 2 := by rw [hN']; nlinarith [sq_nonneg y']
    exact (pow_le_pow_iff_left₀ hx'.le hN0' two_ne_zero).1 this
  have hNy' : N' ≤ x' + |y'| := by
    have : N' ^ 2 ≤ (x' + |y'|) ^ 2 := by rw [hN']; nlinarith [abs_nonneg y', sq_abs y']
    exact (pow_le_pow_iff_left₀ hN0' (by positivity) two_ne_zero).1 this
  -- `|N' − N − (x' − x)| ≤ 2 s₀ D`
  have hsum : 0 < N' + N := by linarith
  have hid : (N' - N - (x' - x)) * (N' + N) =
      (x' - x) * (x' + x - N' - N) + (y' - y) * (y' + y) := by
    have : (N' - N) * (N' + N) = (x' - x) * (x' + x) + (y' - y) * (y' + y) := by
      nlinarith [hN, hN']
    linarith [this]
  have hwid : |x' + x - N' - N| ≤ s₀ * (N' + N) := by
    rw [abs_le]; constructor <;> nlinarith [abs_nonneg y, abs_nonneg y']
  have hyy : |y' + y| ≤ s₀ * (N' + N) := by
    calc |y' + y| ≤ |y'| + |y| := abs_add_le _ _
      _ ≤ s₀ * x' + s₀ * x := add_le_add hy' hy
      _ ≤ s₀ * (N' + N) := by nlinarith
  have hrad : |N' - N - (x' - x)| ≤ 2 * s₀ * D := by
    have h1 : |(N' - N - (x' - x)) * (N' + N)| ≤ 2 * s₀ * D * (N' + N) := by
      rw [hid]
      calc _ ≤ |(x' - x) * (x' + x - N' - N)| + |(y' - y) * (y' + y)| := abs_add_le _ _
        _ = |x' - x| * |x' + x - N' - N| + |y' - y| * |y' + y| := by rw [abs_mul, abs_mul]
        _ ≤ D * (s₀ * (N' + N)) + D * (s₀ * (N' + N)) := by gcongr
        _ = _ := by ring
    rw [abs_mul, abs_of_pos hsum] at h1
    exact le_of_mul_le_mul_right h1 hsum
  -- the decomposition
  have hid2 : 4 * (N' * (ar * x' - ai * y') - N * (ar * x - ai * y)) - 8 * ar * x * (x' - x) +
      4 * ai * x * (y' - y) = 4 * ((N' - x) * (ar * (x' - x) - ai * (y' - y)) +
        ar * x * (N' - N - (x' - x)) - ai * y * (N' - N)) := by ring
  have hN'x : |N' - x| ≤ θ * x + s₀ * x := by
    have : |N - x| ≤ s₀ * x := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc |N' - x| = |(N' - N) + (N - x)| := by ring_nf
      _ ≤ |N' - N| + |N - x| := abs_add_le _ _
      _ ≤ _ := by linarith
  have t1 : |(N' - x) * (ar * (x' - x) - ai * (y' - y))| ≤ (θ * x + s₀ * x) * (nA * D) := by
    have hθ : 0 ≤ θ := by
      by_contra h; push Not at h
      have : θ * x < 0 := mul_neg_of_neg_of_pos h hx
      linarith
    rw [abs_mul]; exact mul_le_mul hN'x hLL (abs_nonneg _) (by positivity)
  have t2 : |ar * x * (N' - N - (x' - x))| ≤ nA * x * (2 * s₀ * D) := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_right har hx.le) hrad (abs_nonneg _) (by positivity)
  have t3 : |ai * y * (N' - N)| ≤ nA * (s₀ * x) * D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hai hy (abs_nonneg _) hnA) hND (abs_nonneg _) (by positivity)
  rw [hid2, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  have t4 := abs_add_le ((N' - x) * (ar * (x' - x) - ai * (y' - y)) +
    ar * x * (N' - N - (x' - x))) (-(ai * y * (N' - N)))
  have t5 := abs_add_le ((N' - x) * (ar * (x' - x) - ai * (y' - y)))
    (ar * x * (N' - N - (x' - x)))
  rw [abs_neg, ← sub_eq_add_neg] at t4
  have e : nA * (θ + 4 * s₀) * x * D = (θ * x + s₀ * x) * (nA * D) + nA * x * (2 * s₀ * D) +
      nA * (s₀ * x) * D := by ring
  linarith

/-- The cone inequality of `one_step`, in real numbers. -/
@[tmio T, powerlib_foundation] private theorem cone_real {dx dy err ER EI x a M C₂ ai : ℝ}
    (hx : 0 ≤ x) (hcone : |dx| ≤ M * |dy|) (hpos : 0 ≤ 1 - 8 * a * x)
    (herr : |err| ≤ 2 * (x * |dy|)) (hER : |ER| ≤ C₂ * x ^ 2 * |dy|)
    (hEI : |EI| ≤ C₂ * x ^ 2 * |dy|) (hc2 : (1 + M) * C₂ * x ≤ 6)
    (haM : a * M = |ai| + 1 + a) (hM : 1 ≤ M) (ha : 0 ≤ a) :
    |dx * (1 - 8 * a * x) - 4 * ai * x * dy + err + ER| ≤ M * |dy + EI| := by
  have hP0 : 0 ≤ x * |dy| := by positivity
  have t1 : |dx * (1 - 8 * a * x)| ≤ M * |dy| * (1 - 8 * a * x) := by
    rw [abs_mul, abs_of_nonneg hpos]; exact mul_le_mul_of_nonneg_right hcone hpos
  have t2 : |4 * ai * x * dy| = 4 * |ai| * (x * |dy|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx]; norm_num; ring
  have t4 := abs_add_le (dx * (1 - 8 * a * x) - 4 * ai * x * dy + err) ER
  have t5 := abs_add_le (dx * (1 - 8 * a * x) - 4 * ai * x * dy) err
  have t6 := abs_sub (dx * (1 - 8 * a * x)) (4 * ai * x * dy)
  have hIm : |dy| - C₂ * x ^ 2 * |dy| ≤ |dy + EI| := by
    have := abs_add_le (dy + EI) (-EI)
    rw [abs_neg, add_neg_cancel_right] at this
    linarith
  have k1 : (1 + M) * C₂ * x * (x * |dy|) ≤ 6 * (x * |dy|) := mul_le_mul_of_nonneg_right hc2 hP0
  have k2 : M * |dy| * (1 - 8 * a * x) = M * |dy| - 8 * (a * M) * (x * |dy|) := by ring
  have k3 : M * (|dy| - C₂ * x ^ 2 * |dy|) ≤ M * |dy + EI| :=
    mul_le_mul_of_nonneg_left hIm (by linarith)
  have k4 : (1 + M) * C₂ * x * (x * |dy|) = C₂ * x ^ 2 * |dy| + M * (C₂ * x ^ 2 * |dy|) := by
    ring
  have k5 : M * (|dy| - C₂ * x ^ 2 * |dy|) = M * |dy| - M * (C₂ * x ^ 2 * |dy|) := by ring
  have k6 : 0 ≤ |ai| * (x * |dy|) := by positivity
  have k7 : 0 ≤ a * (x * |dy|) := by positivity
  rw [haM] at k2
  linarith

/-- The growth inequality of `one_step`, in real numbers. -/
@[tmio T, powerlib_foundation] private theorem growth_real {dy EI x X a C₂ : ℝ} (hx : 0 < x)
    (ha : 0 < a) (hX : X ≤ x - 2 * a * x ^ 2) (hEI : |EI| ≤ C₂ * x ^ 2 * |dy|)
    (hc4 : C₂ * x ≤ a) : |dy| * X * (1 + a * x) ≤ |dy + EI| * x := by
  have hIm : |dy| - C₂ * x ^ 2 * |dy| ≤ |dy + EI| := by
    have := abs_add_le (dy + EI) (-EI)
    rw [abs_neg, add_neg_cancel_right] at this
    linarith
  have k1 : X * (1 + a * x) ≤ (x - 2 * a * x ^ 2) * (1 + a * x) :=
    mul_le_mul_of_nonneg_right hX (by positivity)
  have k2 : (x - 2 * a * x ^ 2) * (1 + a * x) ≤ x - C₂ * x ^ 3 := by
    have h1 : C₂ * x * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right hc4 (by positivity)
    have h2 : 0 ≤ a ^ 2 * x ^ 3 := by positivity
    have e : (x - 2 * a * x ^ 2) * (1 + a * x) = x - a * x ^ 2 - 2 * (a ^ 2 * x ^ 3) := by
      ring
    have e2 : C₂ * x * x ^ 2 = C₂ * x ^ 3 := by ring
    linarith
  have k3 : |dy| * (X * (1 + a * x)) ≤ |dy| * (x - C₂ * x ^ 3) :=
    mul_le_mul_of_nonneg_left (k1.trans k2) (abs_nonneg _)
  have k4 : (|dy| - C₂ * x ^ 2 * |dy|) * x ≤ |dy + EI| * x := mul_le_mul_of_nonneg_right hIm hx.le
  have e : |dy| * (x - C₂ * x ^ 3) = (|dy| - C₂ * x ^ 2 * |dy|) * x := by ring
  calc |dy| * X * (1 + a * x) = |dy| * (X * (1 + a * x)) := by ring
    _ ≤ _ := k3.trans (e ▸ k4)

set_option maxHeartbeats 4000000 in
/-- **One step of a pair of orbits in the sector around the fast ray.** In the rotating frame
`w ↦ w + cub A κ w + quint p q s w + R` (`Re A < 0`, `|κ| = 1`, `‖R‖ ≤ K ‖w‖⁶`, `R` Lipschitz
of order `‖w‖⁵` along the pair), with `z = ξ w²` (`|ξ| = 1`, `A ξ² = −Ā κ`, so the fast ray is
`z > 0`), there are `r₁, s₀ > 0`, `M ≥ 1` such that for `‖w‖ ≤ r₁`, `‖w' − w‖ ≤ ‖w‖/2`, both
points in the sector `|Im z| ≤ s₀ |Re z|` (`Re z > 0`) and `D = z' − z` in the cone
`|Re D| ≤ M |Im D|`: the next pair satisfies the same closeness and cone conditions, `Re z` stays
positive, and the angular separation relative to the radius grows,
`|Im D⁺| / Re z⁺ ≥ (1 + |Re A| Re z) |Im D| / Re z`, while `|Im D| ≤ 4 s₀ Re z`. -/
@[tmio T, powerlib_foundation] private theorem one_step (hA : A.re < 0) (hk : κ * conj κ = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₁ > 0, ∃ s₀ > 0, ∃ M ≥ (1 : ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → A * ξ ^ 2 = -(conj A * κ) →
      ∀ v v' R R' : ℂ, ‖v‖ ≤ r₁ → ‖v' - v‖ ≤ ‖v‖ / 2 → ‖R‖ ≤ K * ‖v‖ ^ 6 →
      ‖R'‖ ≤ K * ‖v'‖ ^ 6 → ‖R' - R‖ ≤ K * (2 * ‖v‖) ^ 5 * ‖v' - v‖ →
      0 < (ξ * v ^ 2).re → |(ξ * v ^ 2).im| ≤ s₀ * (ξ * v ^ 2).re →
      |(ξ * v' ^ 2).im| ≤ s₀ * |(ξ * v' ^ 2).re| →
      |(ξ * v' ^ 2 - ξ * v ^ 2).re| ≤ M * |(ξ * v' ^ 2 - ξ * v ^ 2).im| →
      ‖(v' + cub A κ v' + quint p q s v' + R') - (v + cub A κ v + quint p q s v + R)‖ ≤
          ‖v + cub A κ v + quint p q s v + R‖ / 2 ∧
        0 < (ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re ∧
        |(ξ * (v' + cub A κ v' + quint p q s v' + R') ^ 2 -
            ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re| ≤
          M * |(ξ * (v' + cub A κ v' + quint p q s v' + R') ^ 2 -
            ξ * (v + cub A κ v + quint p q s v + R) ^ 2).im| ∧
        |(ξ * v' ^ 2 - ξ * v ^ 2).im| * (ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re *
            (1 + -A.re * (ξ * v ^ 2).re) ≤
          |(ξ * (v' + cub A κ v' + quint p q s v' + R') ^ 2 -
            ξ * (v + cub A κ v + quint p q s v + R) ^ 2).im| * (ξ * v ^ 2).re ∧
        |(ξ * v' ^ 2 - ξ * v ^ 2).im| ≤ 4 * s₀ * (ξ * v ^ 2).re := by
  set a := -A.re with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set nA := ‖A‖ with hnA
  have hanA : a ≤ nA := by rw [ha, hnA]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hnA0 : 0 < nA := lt_of_lt_of_le ha0 hanA
  have himA : |A.im| ≤ nA := Complex.abs_im_le_norm _
  have hreA : |A.re| ≤ nA := Complex.abs_re_le_norm _
  set Sq := ‖p‖ + ‖q‖ + ‖s‖ with hSq
  have hSq0 : 0 ≤ Sq := by positivity
  set L₀ := 6 * nA + 5 * Sq + K with hL₀
  have hL00 : 0 ≤ L₀ := by positivity
  set CE := 20 * Sq + 4 * K + 2 * L₀ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := by positivity
  set M := (|A.im| + 1) / a + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (|A.im| + 1) / a := by positivity
    linarith
  have haM : a * M = |A.im| + 1 + a := by rw [hM]; field_simp
  set C₂ := 88 * CE * (1 + M) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set s₀ := min (1 / 3) (min (1 / (32 * (1 + M))) (min (1 / (8 * nA * (2 + M) * (1 + M)))
    (a / (8 * nA)))) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hs₁ : s₀ ≤ 1 / 3 := min_le_left _ _
  have hs₂ : s₀ ≤ 1 / (32 * (1 + M)) := (min_le_right _ _).trans (min_le_left _ _)
  have hs₃ : s₀ ≤ 1 / (8 * nA * (2 + M) * (1 + M)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₄ : s₀ ≤ a / (8 * nA) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set θ := 4 * (1 + M) * s₀ with hθ
  have hθ8 : θ ≤ 1 / 8 := by
    rw [hθ]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (1 + M))).1 hs₂
    linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hs3' : 4 * nA * (θ + 4 * s₀) * (1 + M) ≤ 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * nA * (2 + M) * (1 + M))).1 hs₃
    have e : 4 * nA * (θ + 4 * s₀) * (1 + M) = 2 * (s₀ * (8 * nA * (2 + M) * (1 + M))) := by
      rw [hθ]; ring
    rw [e]; linarith
  have hs4' : 8 * nA * s₀ ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * nA)).1 hs₄
    linarith
  set r₁ := min (1 / 2) (min (1 / (8 * a + 1)) (min (6 / ((1 + M) * C₂ + 1))
    (min (a / (16 * CE + 1)) (min (a / (C₂ + 1)) (min (1 / (16 * nA + 8 * CE + 1))
      (1 / (4 * L₀ + 1))))))) with hr₁
  have hr₁0 : 0 < r₁ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min
      (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hr₁h : r₁ ≤ 1 / 2 := min_le_left _ _
  have hr₁a : r₁ ≤ 1 / (8 * a + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁b : r₁ ≤ 6 / ((1 + M) * C₂ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁c : r₁ ≤ a / (16 * CE + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₁d : r₁ ≤ a / (C₂ + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hr₁e : r₁ ≤ 1 / (16 * nA + 8 * CE + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hr₁f : r₁ ≤ 1 / (4 * L₀ + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨r₁, hr₁0, s₀, hs₀0, M, hM1, fun ξ hξ hAξ v v' R R' hv hδ hR hR' hRR hx hy hy' hcone
    => ?_⟩
  -- basic sizes
  set nv := ‖v‖ with hnv
  have hnv0 : 0 ≤ nv := norm_nonneg _
  have hnv1 : nv ≤ 1 / 2 := hv.trans hr₁h
  have hr₁1 : r₁ ≤ 1 := hr₁h.trans (by norm_num)
  have hnv2 : nv ^ 2 ≤ r₁ := by
    have : nv ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hnv0 hv 2
    exact this.trans (pow_le_of_le_one hr₁0.le hr₁1 two_ne_zero)
  set z := ξ * v ^ 2 with hz
  set z' := ξ * v' ^ 2 with hz'
  set x := z.re with hxdef
  set y := z.im with hydef
  set x' := z'.re with hx'def
  set y' := z'.im with hy'def
  have hnz : ‖z‖ = nv ^ 2 := by rw [hz, norm_mul, hξ, one_mul, norm_pow]
  have hnz' : ‖z'‖ = ‖v'‖ ^ 2 := by rw [hz', norm_mul, hξ, one_mul, norm_pow]
  have hxN : x ≤ nv ^ 2 := hnz ▸ Complex.re_le_norm z
  have hNx : nv ^ 2 ≤ 2 * x := by
    have h1 : ‖z‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im z
    rw [hnz, abs_of_pos hx] at h1
    have : s₀ * x ≤ 1 * x := mul_le_mul_of_nonneg_right (hs₁.trans (by norm_num)) hx.le
    linarith
  have hxr : x ≤ r₁ := hxN.trans hnv2
  have hv'1 : ‖v'‖ ≤ 3 / 2 * nv := by
    have := norm_sub_norm_le v' v
    linarith
  have hvv : 3 / 2 * nv ≤ ‖v' + v‖ := by
    have h1 := norm_sub_norm_le (2 * v) (v - v')
    have e : 2 * v - (v - v') = v' + v := by ring
    rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_sub_rev] at h1
    linarith
  have hD : ‖z' - z‖ = ‖v' - v‖ * ‖v' + v‖ := by
    rw [hz, hz', show ξ * v' ^ 2 - ξ * v ^ 2 = ξ * ((v' - v) * (v' + v)) by ring, norm_mul,
      hξ, one_mul, norm_mul]
  have hdxD : |x' - x| ≤ ‖z' - z‖ := by
    rw [hxdef, hx'def, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hdyD : |y' - y| ≤ ‖z' - z‖ := by
    rw [hydef, hy'def, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hDxy : ‖z' - z‖ ≤ |x' - x| + |y' - y| := by
    have := Complex.norm_le_abs_re_add_abs_im (z' - z)
    rwa [Complex.sub_re, Complex.sub_im] at this
  have hcone' : |x' - x| ≤ M * |y' - y| := by
    have := hcone
    rwa [Complex.sub_re, Complex.sub_im] at this
  have hx'3 : |x'| ≤ 3 * x := by
    have h1 : |x'| ≤ ‖z'‖ := Complex.abs_re_le_norm _
    rw [hnz'] at h1
    have h2 : ‖v'‖ ^ 2 ≤ (3 / 2 * nv) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv'1 2
    have h3 : nv ^ 2 ≤ (1 + s₀) * x := by
      have h1 : ‖z‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im z
      rw [hnz, abs_of_pos hx] at h1
      linarith
    have : (1 + s₀) * x ≤ 4 / 3 * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    have e : (3 / 2 * nv) ^ 2 = 9 / 4 * nv ^ 2 := by ring
    linarith
  have hdy4 : |y' - y| ≤ 4 * s₀ * x := by
    calc |y' - y| ≤ |y'| + |y| := abs_sub _ _
      _ ≤ s₀ * |x'| + s₀ * x := add_le_add hy' hy
      _ ≤ s₀ * (3 * x) + s₀ * x := by gcongr
      _ = 4 * s₀ * x := by ring
  have hDθ : ‖z' - z‖ ≤ θ * x := by
    have : (1 + M) * |y' - y| ≤ (1 + M) * (4 * s₀ * x) := by gcongr
    have e : (1 + M) * (4 * s₀ * x) = θ * x := by rw [hθ]; ring
    linarith
  have hDM : ‖z' - z‖ ≤ (1 + M) * |y' - y| := by linarith
  have hx'0 : 0 < x' := by
    have h1 : x - x' ≤ |x' - x| := by rw [abs_sub_comm]; exact le_abs_self _
    have : θ * x ≤ 1 / 8 * x := mul_le_mul_of_nonneg_right hθ8 hx.le
    linarith
  have hy'' : |y'| ≤ s₀ * x' := by rwa [abs_of_pos hx'0] at hy'
  have hv0 : v ≠ 0 := by
    intro h0
    have : z = 0 := by rw [hz, h0]; ring
    rw [hxdef, this, Complex.zero_re] at hx
    exact lt_irrefl _ hx
  have hnvp : 0 < nv := norm_pos_iff.2 hv0
  have hδD : ‖v' - v‖ * (3 / 2 * nv) ≤ ‖z' - z‖ := by
    rw [hD]; exact mul_le_mul_of_nonneg_left hvv (norm_nonneg _)
  -- the fifth-order parts
  set E := ξ * (2 * v * (quint p q s v + R) + (cub A κ v + quint p q s v + R) ^ 2) with hE
  set E' := ξ * (2 * v' * (quint p q s v' + R') + (cub A κ v' + quint p q s v' + R') ^ 2)
    with hE'
  have hρ1 : 2 * nv ≤ 1 := by linarith
  have hEE : ‖E' - E‖ ≤ CE * (2 * nv) ^ 5 * ‖v' - v‖ := by
    have h6 : K * nv ^ 6 ≤ K * (2 * nv) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnv0 (by linarith) 6) hK
    have h6' : K * ‖v'‖ ^ 6 ≤ K * (2 * nv) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 6) hK
    exact rest_lip hk hK hξ (by linarith) (by linarith) hρ1 (hR'.trans h6') (hR.trans h6) hRR
  have hE0 : ‖E‖ ≤ CE * nv ^ 6 := by
    have h := rest_lip (A := A) (p := p) (q := q) (s := s) hk hK (a := v) (b := 0) (Ra := R)
      (Rb := 0) (ρ := nv) hξ le_rfl (by rw [norm_zero]; exact hnv0) (by linarith) hR
      (by rw [norm_zero]; positivity) (by
        rw [sub_zero, sub_zero]
        calc ‖R‖ ≤ K * nv ^ 6 := hR
          _ = K * nv ^ 5 * nv := by ring)
    have e0 : ξ * (2 * 0 * (quint p q s 0 + 0) + (cub A κ 0 + quint p q s 0 + 0) ^ 2) = 0 := by
      simp [cub, quint]
    rw [e0, sub_zero, sub_zero] at h
    calc ‖E‖ ≤ CE * nv ^ 5 * nv := h
      _ = CE * nv ^ 6 := by ring
  -- `|E' − E| ≤ C₂ x² |Im D|`
  have hEE' : ‖E' - E‖ ≤ C₂ * x ^ 2 * |y' - y| := by
    have h1 : ‖v' - v‖ ≤ ‖z' - z‖ / (3 / 2 * nv) := by
      rw [le_div_iff₀ (by positivity)]; exact hδD
    have h2 : CE * (2 * nv) ^ 5 * ‖v' - v‖ ≤ CE * (2 * nv) ^ 5 * (‖z' - z‖ / (3 / 2 * nv)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : CE * (2 * nv) ^ 5 * (‖z' - z‖ / (3 / 2 * nv)) =
        64 / 3 * CE * (nv ^ 2) ^ 2 * ‖z' - z‖ := by field_simp; ring
    have h3 : (nv ^ 2) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hNx 2
    have h4 : 64 / 3 * CE * (nv ^ 2) ^ 2 * ‖z' - z‖ ≤ 64 / 3 * CE * (2 * x) ^ 2 *
        ((1 + M) * |y' - y|) := by
      gcongr
    have e2 : 64 / 3 * CE * (2 * x) ^ 2 * ((1 + M) * |y' - y|) =
        256 / 3 * CE * (1 + M) * x ^ 2 * |y' - y| := by ring
    have h5 : 256 / 3 * CE * (1 + M) * x ^ 2 * |y' - y| ≤ C₂ * x ^ 2 * |y' - y| := by
      rw [hC₂]; gcongr; norm_num
    linarith
  -- the steps of `z` and `z'`
  have hzu := step_z (p := p) (q := q) (s := s) hk hξ hAξ v R
  have hzu' := step_z (p := p) (q := q) (s := s) hk hξ hAξ v' R'
  rw [← hE, ← hz, ← hnv] at hzu
  rw [← hE', ← hz'] at hzu'
  set u := v + cub A κ v + quint p q s v + R with hu
  set u' := v' + cub A κ v' + quint p q s v' + R' with hu'
  have hAz : (A * z).re = A.re * x - A.im * y := Complex.mul_re _ _
  have hAz' : (A * z').re = A.re * x' - A.im * y' := Complex.mul_re _ _
  have hxu : (ξ * u ^ 2).re = x + 4 * nv ^ 2 * (A.re * x - A.im * y) + E.re := by
    rw [hzu, Complex.add_re, Complex.add_re, Complex.ofReal_re, hAz]
  have hyu : (ξ * u ^ 2).im = y + E.im := by
    rw [hzu, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero]
  have hxu' : (ξ * u' ^ 2).re = x' + 4 * ‖v'‖ ^ 2 * (A.re * x' - A.im * y') + E'.re := by
    rw [hzu', Complex.add_re, Complex.add_re, Complex.ofReal_re, hAz']
  have hyu' : (ξ * u' ^ 2).im = y' + E'.im := by
    rw [hzu', Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero]
  have hRD : (ξ * u' ^ 2 - ξ * u ^ 2).re = (x' - x) + 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') -
      nv ^ 2 * (A.re * x - A.im * y)) + (E' - E).re := by
    rw [Complex.sub_re, hxu, hxu', Complex.sub_re]; ring
  have hID : (ξ * u' ^ 2 - ξ * u ^ 2).im = (y' - y) + (E' - E).im := by
    rw [Complex.sub_im, hyu, hyu', Complex.sub_im]; ring
  -- the linearization
  have hlin := lin_pair (ar := A.re) (ai := A.im) (nA := nA) (s₀ := s₀) (θ := θ)
    (D := ‖z' - z‖) hx hx'0 hy hy'' (N := nv ^ 2) (N' := ‖v'‖ ^ 2)
    (by rw [← hnz, Complex.sq_norm, Complex.normSq_apply]; ring)
    (by rw [← hnz', Complex.sq_norm, Complex.normSq_apply]; ring) (by positivity) (by positivity)
    hdxD hdyD (by rw [← hnz, ← hnz']; exact abs_norm_sub_norm_le z' z) hDθ
    (by
      have h1 : (A * (z' - z)).re = A.re * (x' - x) - A.im * (y' - y) := by
        rw [Complex.mul_re, Complex.sub_re, Complex.sub_im]
      rw [← h1]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul]))
    hreA himA
  have hx1 : x ≤ 1 := hxr.trans hr₁1
  have hEre : |E.re| ≤ 8 * CE * x ^ 3 := by
    have h1 : nv ^ 6 ≤ (2 * x) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hNx 3
      calc nv ^ 6 = (nv ^ 2) ^ 3 := by ring
        _ ≤ _ := this
    calc |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm _
      _ ≤ CE * nv ^ 6 := hE0
      _ ≤ CE * (2 * x) ^ 3 := by gcongr
      _ = 8 * CE * x ^ 3 := by ring
  have hEIm : |(E' - E).im| ≤ C₂ * x ^ 2 * |y' - y| := (Complex.abs_im_le_norm _).trans hEE'
  have hERe : |(E' - E).re| ≤ C₂ * x ^ 2 * |y' - y| := (Complex.abs_re_le_norm _).trans hEE'
  -- constraints on `x`
  have hc1 : 8 * a * x ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a + 1)).1 (hxr.trans hr₁a)
    have e : x * (8 * a + 1) = 8 * a * x + x := by ring
    linarith
  have hc2 : (1 + M) * C₂ * x ≤ 6 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + M) * C₂ + 1)).1 (hxr.trans hr₁b)
    have e : x * ((1 + M) * C₂ + 1) = (1 + M) * C₂ * x + x := by ring
    linarith
  have hc3 : 8 * CE * x ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * CE + 1)).1 (hxr.trans hr₁c)
    have e : x * (16 * CE + 1) = 2 * (8 * CE * x) + x := by ring
    have : 0 ≤ CE * x := by positivity
    linarith
  have hc4 : C₂ * x ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < C₂ + 1)).1 (hxr.trans hr₁d)
    have e : x * (C₂ + 1) = C₂ * x + x := by ring
    linarith
  have hc5 : (16 * nA + 8 * CE) * x < 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * nA + 8 * CE + 1)).1 (hxr.trans hr₁e)
    have e : x * (16 * nA + 8 * CE + 1) = (16 * nA + 8 * CE) * x + x := by ring
    linarith
  have hc6 : 4 * L₀ * nv ^ 2 ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₀ + 1)).1 (hnv2.trans hr₁f)
    have e : nv ^ 2 * (4 * L₀ + 1) = 4 * L₀ * nv ^ 2 + nv ^ 2 := by ring
    have : 0 ≤ nv ^ 2 := by positivity
    linarith
  -- the new radius `X⁺ = Re (ξ u²)`
  have hp1 : x * x ≤ nv ^ 2 * x := mul_le_mul_of_nonneg_right hxN hx.le
  have hp2 : |A.im * nv ^ 2 * y| ≤ nA * (2 * x) * (s₀ * x) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nv ^ 2)]
    exact mul_le_mul (mul_le_mul himA hNx (by positivity) hnA0.le) hy (abs_nonneg _)
      (by positivity)
  have hp3 : |nv ^ 2 * (A.re * x - A.im * y)| ≤ (2 * x) * (nA * (2 * x)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nv ^ 2)]
    refine mul_le_mul hNx ?_ (abs_nonneg _) (by positivity)
    rw [← hAz]
    calc |(A * z).re| ≤ ‖A * z‖ := Complex.abs_re_le_norm _
      _ = nA * nv ^ 2 := by rw [norm_mul, hnz]
      _ ≤ nA * (2 * x) := by gcongr
  have hXup : (ξ * u ^ 2).re ≤ x - 2 * a * x ^ 2 := by
    rw [hxu]
    have e : 4 * nv ^ 2 * (A.re * x - A.im * y) = -4 * a * (nv ^ 2 * x) -
        4 * (A.im * nv ^ 2 * y) := by rw [ha]; ring
    have h1 := neg_abs_le (A.im * nv ^ 2 * y)
    have h2 := (le_abs_self E.re).trans hEre
    have h3 : 8 * nA * s₀ * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right hs4' (by positivity)
    have h4 : 8 * CE * x * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right hc3 (by positivity)
    have h5 : a * (x * x) ≤ a * (nv ^ 2 * x) := mul_le_mul_of_nonneg_left hp1 ha0.le
    have e2 : nA * (2 * x) * (s₀ * x) = 2 * nA * s₀ * x ^ 2 := by ring
    have e3 : 8 * CE * x * x ^ 2 = 8 * CE * x ^ 3 := by ring
    have e4 : a * (x * x) = a * x ^ 2 := by ring
    rw [e]
    linarith
  have hXlow : 0 < (ξ * u ^ 2).re := by
    rw [hxu]
    have h1 := neg_abs_le (nv ^ 2 * (A.re * x - A.im * y))
    have h2 := (neg_le_neg hEre).trans (neg_abs_le E.re)
    have h3 : 8 * CE * x ^ 3 ≤ 8 * CE * x ^ 2 := by
      have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
      gcongr
    have h4 : (16 * nA + 8 * CE) * x * x < 1 * x := mul_lt_mul_of_pos_right hc5 hx
    have e : 4 * nv ^ 2 * (A.re * x - A.im * y) = 4 * (nv ^ 2 * (A.re * x - A.im * y)) := by
      ring
    have e2 : (2 * x) * (nA * (2 * x)) = 4 * nA * x ^ 2 := by ring
    have e3 : (16 * nA + 8 * CE) * x * x = 16 * nA * x ^ 2 + 8 * CE * x ^ 2 := by ring
    rw [e]
    linarith
  have hdy0 : 0 ≤ |y' - y| := abs_nonneg _
  have hP0 : 0 ≤ x * |y' - y| := by positivity
  refine ⟨?_, hXlow, ?_, ?_, hdy4⟩
  · -- closeness
    have hρ : ‖v'‖ ≤ 2 * nv := by linarith
    have hρv : nv ≤ 2 * nv := by linarith
    have hc := cub_lip (A := A) hk hρ hρv
    have hq := quint_lip (p := p) (q := q) (s := s) hρ hρv
    have p42 : (2 * nv) ^ 4 ≤ (2 * nv) ^ 2 := pow_le_pow_of_le_one (by positivity) hρ1
      (by norm_num)
    have p52 : (2 * nv) ^ 5 ≤ (2 * nv) ^ 2 := pow_le_pow_of_le_one (by positivity) hρ1
      (by norm_num)
    set δ := ‖v' - v‖ with hδdef
    have hd1 : ‖u' - u‖ ≤ 2 * δ := by
      have e : u' - u = (v' - v) + (cub A κ v' - cub A κ v) + (quint p q s v' - quint p q s v) +
          (R' - R) := by rw [hu, hu']; ring
      rw [e]
      have t1 := norm_add_le ((v' - v) + (cub A κ v' - cub A κ v) +
        (quint p q s v' - quint p q s v)) (R' - R)
      have t2 := norm_add₃_le (a := v' - v) (b := cub A κ v' - cub A κ v)
        (c := quint p q s v' - quint p q s v)
      have s1 : 5 * Sq * (2 * nv) ^ 4 * δ ≤ 5 * Sq * (2 * nv) ^ 2 * δ := by gcongr
      have s2 : K * (2 * nv) ^ 5 * δ ≤ K * (2 * nv) ^ 2 * δ := by gcongr
      have s3 : L₀ * (2 * nv) ^ 2 * δ ≤ 1 * δ := by
        have : L₀ * (2 * nv) ^ 2 = 4 * L₀ * nv ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hc6 (norm_nonneg _)
      have e2 : L₀ * (2 * nv) ^ 2 * δ = 6 * nA * (2 * nv) ^ 2 * δ + 5 * Sq * (2 * nv) ^ 2 * δ +
          K * (2 * nv) ^ 2 * δ := by rw [hL₀]; ring
      linarith
    have hd2 : δ ≤ nv / 12 := by
      have h1 : δ * (3 / 2 * nv) ≤ θ * x := hδD.trans hDθ
      have h2 : θ * x ≤ 1 / 8 * nv ^ 2 :=
        mul_le_mul hθ8 hxN hx.le (by norm_num)
      have h3 : δ * (3 / 2 * nv) ≤ (nv / 12) * (3 / 2 * nv) := by
        have : (nv / 12) * (3 / 2 * nv) = 1 / 8 * nv ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hu2 : nv / 2 ≤ ‖u‖ := by
      have hc0 := cub_lip (A := A) hk (a := v) (b := 0) (ρ := nv) le_rfl
        (by rw [norm_zero]; exact hnv0)
      have hq0 := quint_lip (p := p) (q := q) (s := s) (a := v) (b := 0) (ρ := nv) le_rfl
        (by rw [norm_zero]; exact hnv0)
      have cub0 : cub A κ 0 = 0 := by simp [cub]
      have quint0 : quint p q s 0 = 0 := by simp [quint]
      rw [cub0, sub_zero, sub_zero] at hc0
      rw [quint0, sub_zero, sub_zero] at hq0
      have hP : ‖cub A κ v + quint p q s v + R‖ ≤ L₀ * nv ^ 3 := by
        have t := norm_add₃_le (a := cub A κ v) (b := quint p q s v) (c := R)
        have q1 : 5 * Sq * nv ^ 4 * nv ≤ 5 * Sq * nv ^ 3 := by
          have : nv ^ 5 ≤ nv ^ 3 := pow_le_pow_of_le_one hnv0 (by linarith) (by norm_num)
          calc 5 * Sq * nv ^ 4 * nv = 5 * Sq * nv ^ 5 := by ring
            _ ≤ _ := by gcongr
        have q2 : K * nv ^ 6 ≤ K * nv ^ 3 := by
          have : nv ^ 6 ≤ nv ^ 3 := pow_le_pow_of_le_one hnv0 (by linarith) (by norm_num)
          gcongr
        have e : L₀ * nv ^ 3 = 6 * nA * nv ^ 2 * nv + 5 * Sq * nv ^ 3 + K * nv ^ 3 := by
          rw [hL₀]; ring
        linarith
      have e : u = v + (cub A κ v + quint p q s v + R) := by rw [hu]; ring
      have t := norm_sub_norm_le v (-(cub A κ v + quint p q s v + R))
      rw [sub_neg_eq_add, ← e, norm_neg] at t
      have : L₀ * nv ^ 3 ≤ nv / 2 := by
        have : L₀ * nv ^ 3 = (4 * L₀ * nv ^ 2) * (nv / 4) := by ring
        rw [this]
        have : (4 * L₀ * nv ^ 2) * (nv / 4) ≤ 1 * (nv / 4) :=
          mul_le_mul_of_nonneg_right hc6 (by positivity)
        linarith
      linarith
    linarith
  · -- the cone
    rw [hRD, hID]
    set err := 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') - nv ^ 2 * (A.re * x - A.im * y)) -
      8 * A.re * x * (x' - x) + 4 * A.im * x * (y' - y) with herr
    have e : (x' - x) + 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') -
        nv ^ 2 * (A.re * x - A.im * y)) + (E' - E).re =
        (x' - x) * (1 - 8 * a * x) - 4 * A.im * x * (y' - y) + err + (E' - E).re := by
      rw [herr, ha]; ring
    rw [e]
    have t3 : |err| ≤ 2 * (x * |y' - y|) := by
      have h1 : 4 * nA * (θ + 4 * s₀) * x * ‖z' - z‖ ≤
          4 * nA * (θ + 4 * s₀) * x * ((1 + M) * |y' - y|) := by gcongr
      have h2 : 4 * nA * (θ + 4 * s₀) * x * ((1 + M) * |y' - y|) =
          (4 * nA * (θ + 4 * s₀) * (1 + M)) * (x * |y' - y|) := by ring
      have h3 : (4 * nA * (θ + 4 * s₀) * (1 + M)) * (x * |y' - y|) ≤ 2 * (x * |y' - y|) :=
        mul_le_mul_of_nonneg_right hs3' hP0
      linarith
    exact cone_real hx.le hcone' (by linarith) t3 hERe hEIm hc2 haM hM1 ha0.le
  · -- the growth of the angular separation relative to the radius
    rw [hID]
    exact growth_real hx ha0 hXup hEIm hc4

/-- **Two orbits in the sector that start transversally close coincide.** In the setting of
`one_step`, two orbits `v, v'` of the rotating-frame step that stay in the ball `‖w‖ ≤ r₁` and
in the sector `|Im z| ≤ s₀ |Re z|` (`z = ξ w²`), with `‖v‖² ≳ 1/n` (the lower rate), whose
starts are close (`‖v'₀ − v₀‖ ≤ ‖v₀‖/2`, `Re z₀ > 0`) with `z'₀ − z₀` in the cone
`|Re D| ≤ M |Im D|`, have the same start: the separation `|Im D|/Re z` would grow like
`1 + |Re A| ∑ Re zₙ = ∞`, but the sector bounds it by `4 s₀`. -/
@[tmio T, powerlib_foundation] private theorem pair_unique (hA : A.re < 0) (hk : κ * conj κ = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₁ > 0, ∃ s₀ > 0, ∃ M ≥ (1 : ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → A * ξ ^ 2 = -(conj A * κ) →
      ∀ v v' R R' : ℕ → ℂ,
      (∀ n, v (n + 1) = v n + cub A κ (v n) + quint p q s (v n) + R n) →
      (∀ n, v' (n + 1) = v' n + cub A κ (v' n) + quint p q s (v' n) + R' n) →
      (∀ n, ‖v n‖ ≤ r₁) → (∀ n, ‖R n‖ ≤ K * ‖v n‖ ^ 6) → (∀ n, ‖R' n‖ ≤ K * ‖v' n‖ ^ 6) →
      (∀ n, ‖R' n - R n‖ ≤ K * max ‖v n‖ ‖v' n‖ ^ 5 * ‖v' n - v n‖) →
      (∀ n, |(ξ * v n ^ 2).im| ≤ s₀ * |(ξ * v n ^ 2).re|) →
      (∀ n, |(ξ * v' n ^ 2).im| ≤ s₀ * |(ξ * v' n ^ 2).re|) →
      (∃ b > 0, ∀ᶠ n : ℕ in atTop, b ≤ n * ‖v n‖ ^ 2) →
      ‖v' 0 - v 0‖ ≤ ‖v 0‖ / 2 → 0 < (ξ * v 0 ^ 2).re →
      |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).re| ≤ M * |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).im| →
      v' 0 = v 0 := by
  obtain ⟨r₁, hr₁, s₀, hs₀, M, hM, hstep⟩ := one_step (p := p) (q := q) (s := s) hA hk hK
  refine ⟨r₁, hr₁, min s₀ (1 / 3), lt_min hs₀ (by norm_num), M, hM, fun ξ hξ hAξ v v' R R' hv
    hv' hvr hR hR' hRR hsec hsec' hlow hδ0 hx0 hc0 => ?_⟩
  have hsec1 : ∀ n, |(ξ * v n ^ 2).im| ≤ s₀ * |(ξ * v n ^ 2).re| := fun n =>
    (hsec n).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  have hsec1' : ∀ n, |(ξ * v' n ^ 2).im| ≤ s₀ * |(ξ * v' n ^ 2).re| := fun n =>
    (hsec' n).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  set a := -A.re with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ n, X n = (ξ * v n ^ 2).re := ⟨_, fun n => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ n, Y n = |(ξ * v' n ^ 2 - ξ * v n ^ 2).im| :=
    ⟨_, fun n => rfl⟩
  have hmaxg : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 → max ‖v n‖ ‖v' n‖ ≤ 2 * ‖v n‖ := by
    intro n h1
    have h0 := norm_nonneg (v n)
    have := norm_sub_norm_le (v' n) (v n)
    exact max_le (by linarith) (by linarith)
  -- the step, read at `n`
  have hst : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 → 0 < X n →
      |(ξ * v' n ^ 2 - ξ * v n ^ 2).re| ≤ M * Y n →
      ‖v' (n + 1) - v (n + 1)‖ ≤ ‖v (n + 1)‖ / 2 ∧ 0 < X (n + 1) ∧
      |(ξ * v' (n + 1) ^ 2 - ξ * v (n + 1) ^ 2).re| ≤ M * Y (n + 1) ∧
      Y n * X (n + 1) * (1 + a * X n) ≤ Y (n + 1) * X n ∧ Y n ≤ 4 * s₀ * X n := by
    intro n h1 h2 h3
    rw [hX] at h2 ⊢
    rw [hY] at h3 ⊢
    rw [hX, hY]
    have hy : |(ξ * v n ^ 2).im| ≤ s₀ * (ξ * v n ^ 2).re := by
      have := hsec1 n; rwa [abs_of_pos h2] at this
    have := hstep ξ hξ hAξ (v n) (v' n) (R n) (R' n) (hvr n) h1 (hR n) (hR' n)
      ((hRR n).trans (by gcongr; exact hmaxg n h1)) h2 hy (hsec1' n) h3
    rw [hv n, hv' n]
    exact this
  -- the invariant
  have hinv : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 ∧ 0 < X n ∧
      |(ξ * v' n ^ 2 - ξ * v n ^ 2).re| ≤ M * Y n := by
    intro n
    induction n with
    | zero => exact ⟨hδ0, by rw [hX]; exact hx0, by rw [hY]; exact hc0⟩
    | succ n ih =>
      obtain ⟨k1, k2, k3, -, -⟩ := hst n ih.1 ih.2.1 ih.2.2
      exact ⟨k1, k2, k3⟩
  have hYX : ∀ n, Y n ≤ 4 * s₀ * X n := fun n =>
    (hst n (hinv n).1 (hinv n).2.1 (hinv n).2.2).2.2.2.2
  have hgrow : ∀ n, Y n * X (n + 1) * (1 + a * X n) ≤ Y (n + 1) * X n := fun n =>
    (hst n (hinv n).1 (hinv n).2.1 (hinv n).2.2).2.2.2.1
  -- the ratio `Y / X` grows like `1 + a ∑ X`
  have hsum : ∀ n, Y 0 * (1 + a * ∑ j ∈ Finset.range n, X j) * X n ≤ Y n * X 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hXn := (hinv n).2.1
      have hXn1 := (hinv (n + 1)).2.1
      have hX0 := (hinv 0).2.1
      have hY0 : 0 ≤ Y 0 := by rw [hY]; exact abs_nonneg _
      set S := ∑ j ∈ Finset.range n, X j with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => (hinv j).2.1.le
      rw [Finset.sum_range_succ, ← hS]
      have g := hgrow n
      have i1 : Y 0 * (1 + a * S) * X n * (X (n + 1) * (1 + a * X n)) ≤
          Y n * X 0 * (X (n + 1) * (1 + a * X n)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      have i2 : Y n * X (n + 1) * (1 + a * X n) * X 0 ≤ Y (n + 1) * X n * X 0 :=
        mul_le_mul_of_nonneg_right g hX0.le
      have i3 : Y 0 * (1 + a * (S + X n)) ≤ Y 0 * ((1 + a * S) * (1 + a * X n)) := by
        apply mul_le_mul_of_nonneg_left _ hY0
        have : 0 ≤ a * S * (a * X n) := by positivity
        have e : (1 + a * S) * (1 + a * X n) = 1 + a * (S + X n) + a * S * (a * X n) := by ring
        linarith
      have i4 := mul_le_mul_of_nonneg_right i3 (by positivity : 0 ≤ X (n + 1) * X n)
      have e1 : Y 0 * ((1 + a * S) * (1 + a * X n)) * (X (n + 1) * X n) =
          Y 0 * (1 + a * S) * X n * (X (n + 1) * (1 + a * X n)) := by ring
      have e2 : Y n * X 0 * (X (n + 1) * (1 + a * X n)) =
          Y n * X (n + 1) * (1 + a * X n) * X 0 := by ring
      have e3 : Y 0 * (1 + a * (S + X n)) * (X (n + 1) * X n) =
          Y 0 * (1 + a * (S + X n)) * X (n + 1) * X n := by ring
      have e4 : Y (n + 1) * X n * X 0 = Y (n + 1) * X 0 * X n := by ring
      have i5 : Y 0 * (1 + a * (S + X n)) * X (n + 1) * X n ≤ Y (n + 1) * X 0 * X n := by
        linarith
      exact le_of_mul_le_mul_right i5 hXn
  -- the sums of `X` diverge
  have hvX : ∀ n, ‖v n‖ ^ 2 ≤ 2 * X n := by
    intro n
    have h2 := (hinv n).2.1
    rw [hX] at h2 ⊢
    have h1 : ‖ξ * v n ^ 2‖ ≤ |(ξ * v n ^ 2).re| + |(ξ * v n ^ 2).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    rw [norm_mul, hξ, one_mul, norm_pow, abs_of_pos h2] at h1
    have h3 := hsec n
    rw [abs_of_pos h2] at h3
    have : min s₀ (1 / 3) * (ξ * v n ^ 2).re ≤ 1 / 3 * (ξ * v n ^ 2).re :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le
    linarith
  have hY0 : Y 0 = 0 := by
    by_contra hne
    have hY0p : 0 < Y 0 := lt_of_le_of_ne (by rw [hY]; exact abs_nonneg _) (Ne.symm hne)
    have hX0 := (hinv 0).2.1
    have hbd : ∀ n, ∑ j ∈ Finset.range n, X j ≤ 4 * s₀ * X 0 / (Y 0 * a) := by
      intro n
      have h1 := hsum n
      have h2 : Y n * X 0 ≤ 4 * s₀ * X n * X 0 := mul_le_mul_of_nonneg_right (hYX n) hX0.le
      have hXn := (hinv n).2.1
      have h3 : Y 0 * (1 + a * ∑ j ∈ Finset.range n, X j) ≤ 4 * s₀ * X 0 := by
        have : Y 0 * (1 + a * ∑ j ∈ Finset.range n, X j) * X n ≤ 4 * s₀ * X 0 * X n := by
          have e : 4 * s₀ * X n * X 0 = 4 * s₀ * X 0 * X n := by ring
          linarith
        exact le_of_mul_le_mul_right this hXn
      rw [le_div_iff₀ (by positivity)]
      have e : Y 0 * (1 + a * ∑ j ∈ Finset.range n, X j) =
          Y 0 + (∑ j ∈ Finset.range n, X j) * (Y 0 * a) := by ring
      linarith
    have hsumm : Summable X := summable_of_sum_range_le (fun n => (hinv n).2.1.le) hbd
    obtain ⟨b, hb, hev⟩ := hlow
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have h1 : Summable (fun n : ℕ => X (n + (N + 1))) := (summable_nat_add_iff (N + 1)).2 hsumm
    have h2 : Summable (fun n : ℕ => b / 2 * (1 / ((n + (N + 1) : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
      have hn := hN (n + (N + 1)) (by omega)
      have hpos : (0 : ℝ) < ((n + (N + 1) : ℕ) : ℝ) := by positivity
      have h3 := hvX (n + (N + 1))
      rw [mul_one_div, div_le_iff₀ hpos]
      nlinarith
    have h3 : Summable (fun n : ℕ => 1 / ((n + (N + 1) : ℕ) : ℝ)) := by
      have := h2.mul_left (2 / b)
      refine this.congr fun n => ?_
      field_simp
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).1 h3)
  -- so `D₀ = 0`
  have hD0 : ξ * v' 0 ^ 2 - ξ * v 0 ^ 2 = 0 := by
    have him : (ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).im = 0 := by
      rw [hY] at hY0; exact abs_eq_zero.1 hY0
    have hre : (ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).re = 0 := by
      have := hc0
      rw [him, abs_zero, mul_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    exact Complex.ext hre him
  have hv00 : v 0 ≠ 0 := by
    intro h0
    rw [h0] at hx0; simp at hx0
  have hsum0 : v' 0 + v 0 ≠ 0 := by
    intro h0
    have e : v' 0 - v 0 = -(2 * v 0) := by linear_combination h0
    rw [e, norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hδ0
    have := norm_pos_iff.2 hv00
    linarith
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have e : ξ * v' 0 ^ 2 - ξ * v 0 ^ 2 = ξ * (v' 0 + v 0) * (v' 0 - v 0) := by ring
  rw [e] at hD0
  have := (mul_eq_zero.1 hD0).resolve_left (mul_ne_zero hξ0 hsum0)
  exact sub_eq_zero.1 this

set_option maxHeartbeats 4000000 in
/-- **One step of two nearby orbits in the sector, linearized.** In the setting of `one_step`
(`z = ξ w²`, `Re A < 0`, remainders of order six, Lipschitz of order five), there are
`r₁, s₀, θ > 0` such that for `‖w‖ ≤ r₁`, `‖w' − w‖ ≤ ‖w‖/2`, both points in the
sector `|Im z| ≤ s₀ |Re z|` (`x = Re z > 0`) and `|Re D| + |Im D| ≤ θ x` (`D = z' − z`; no cone
condition): the next pair is close, `x − 5 |Re A| x² ≤ x⁺ ≤ x − 2 |Re A| x²`,
`|Im D⁺ − Im D| ≤ C₂ x² (|Re D| + |Im D|)` with the explicit constant
`C₂ = 86 (20 S + 4 K + 2 (6 ‖A‖ + 5 S + K)²)`, `S = ‖p‖ + ‖q‖ + ‖s‖`, and
`|Re D⁺| ≤ (1 − 7 |Re A| x) |Re D| + (4 ‖A‖ + |Re A|) x |Im D|`. -/
@[tmio T, powerlib_foundation] theorem pair_step (hA : A.re < 0) (hk : κ * conj κ = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₁ > 0, ∃ s₀ > 0, ∃ θ > 0, ∃ C₂ ≥ (0 : ℝ), C₂ = 86 * (20 * (‖p‖ + ‖q‖ + ‖s‖) + 4 * K +
          2 * (6 * ‖A‖ + 5 * (‖p‖ + ‖q‖ + ‖s‖) + K) ^ 2) ∧ ∀ ξ : ℂ,
      ‖ξ‖ = 1 → A * ξ ^ 2 = -(conj A * κ) →
      ∀ v v' R R' : ℂ, ‖v‖ ≤ r₁ → ‖v' - v‖ ≤ ‖v‖ / 2 → ‖R‖ ≤ K * ‖v‖ ^ 6 →
      ‖R'‖ ≤ K * ‖v'‖ ^ 6 → ‖R' - R‖ ≤ K * (2 * ‖v‖) ^ 5 * ‖v' - v‖ →
      0 < (ξ * v ^ 2).re → |(ξ * v ^ 2).im| ≤ s₀ * (ξ * v ^ 2).re →
      |(ξ * v' ^ 2).im| ≤ s₀ * |(ξ * v' ^ 2).re| →
      |(ξ * v' ^ 2 - ξ * v ^ 2).re| + |(ξ * v' ^ 2 - ξ * v ^ 2).im| ≤ θ * (ξ * v ^ 2).re →
      ‖(v' + cub A κ v' + quint p q s v' + R') - (v + cub A κ v + quint p q s v + R)‖ ≤
          ‖v + cub A κ v + quint p q s v + R‖ / 2 ∧
        0 < (ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re ∧
        (ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re ≤
          (ξ * v ^ 2).re - 2 * -A.re * (ξ * v ^ 2).re ^ 2 ∧
        (ξ * v ^ 2).re - 5 * -A.re * (ξ * v ^ 2).re ^ 2 ≤
          (ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re ∧
        |(ξ * (v' + cub A κ v' + quint p q s v' + R') ^ 2 -
            ξ * (v + cub A κ v + quint p q s v + R) ^ 2).im - (ξ * v' ^ 2 - ξ * v ^ 2).im| ≤
          C₂ * (ξ * v ^ 2).re ^ 2 *
            (|(ξ * v' ^ 2 - ξ * v ^ 2).re| + |(ξ * v' ^ 2 - ξ * v ^ 2).im|) ∧
        |(ξ * (v' + cub A κ v' + quint p q s v' + R') ^ 2 -
            ξ * (v + cub A κ v + quint p q s v + R) ^ 2).re| ≤
          (1 - 7 * -A.re * (ξ * v ^ 2).re) * |(ξ * v' ^ 2 - ξ * v ^ 2).re| +
            (4 * ‖A‖ + -A.re) * (ξ * v ^ 2).re * |(ξ * v' ^ 2 - ξ * v ^ 2).im| := by
  set a := -A.re with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set nA := ‖A‖ with hnA
  have hanA : a ≤ nA := by rw [ha, hnA]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hnA0 : 0 < nA := lt_of_lt_of_le ha0 hanA
  have himA : |A.im| ≤ nA := Complex.abs_im_le_norm _
  have hreA : |A.re| ≤ nA := Complex.abs_re_le_norm _
  set Sq := ‖p‖ + ‖q‖ + ‖s‖ with hSq
  have hSq0 : 0 ≤ Sq := by positivity
  set L₀ := 6 * nA + 5 * Sq + K with hL₀
  have hL00 : 0 ≤ L₀ := by positivity
  set CE := 20 * Sq + 4 * K + 2 * L₀ ^ 2 with hCE
  have hCE0 : 0 ≤ CE := by positivity
  set θ := min (1 / 8) (a / (16 * nA)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ8 : θ ≤ 1 / 8 := min_le_left _ _
  have hθa : 16 * nA * θ ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * nA)).1 (min_le_right _ _ : θ ≤ _)
    linarith
  set s₀ := min (1 / 16) (a / (64 * nA)) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by norm_num) (by positivity)
  have hs₁ : s₀ ≤ 1 / 16 := min_le_left _ _
  have hs4 : 64 * nA * s₀ ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * nA)).1 (min_le_right _ _ : s₀ ≤ _)
    linarith
  have hs4' : 8 * nA * s₀ ≤ a := by
    have : 0 ≤ nA * s₀ := by positivity
    linarith
  set C₂ := 86 * CE with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set r₁ := min (1 / 2) (min (1 / (8 * a + 1)) (min (a / (2 * C₂ + 1))
    (min (a / (32 * CE + 1)) (min (1 / (16 * nA + 8 * CE + 1)) (1 / (4 * L₀ + 1)))))) with hr₁
  have hr₁0 : 0 < r₁ := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min
      (by positivity) (lt_min (by positivity) (by positivity)))))
  have hr₁h : r₁ ≤ 1 / 2 := min_le_left _ _
  have hr₁a : r₁ ≤ 1 / (8 * a + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁b : r₁ ≤ a / (2 * C₂ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁c : r₁ ≤ a / (32 * CE + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₁e : r₁ ≤ 1 / (16 * nA + 8 * CE + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hr₁f : r₁ ≤ 1 / (4 * L₀ + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  refine ⟨r₁, hr₁0, s₀, hs₀0, θ, hθ0, C₂, hC₂0, rfl, fun ξ hξ hAξ v v' R R' hv hδ hR hR' hRR hx hy
    hy' hDθ0 => ?_⟩
  -- basic sizes
  set nv := ‖v‖ with hnv
  have hnv0 : 0 ≤ nv := norm_nonneg _
  have hnv1 : nv ≤ 1 / 2 := hv.trans hr₁h
  have hr₁1 : r₁ ≤ 1 := hr₁h.trans (by norm_num)
  have hnv2 : nv ^ 2 ≤ r₁ := by
    have : nv ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hnv0 hv 2
    exact this.trans (pow_le_of_le_one hr₁0.le hr₁1 two_ne_zero)
  set z := ξ * v ^ 2 with hz
  set z' := ξ * v' ^ 2 with hz'
  set x := z.re with hxdef
  set y := z.im with hydef
  set x' := z'.re with hx'def
  set y' := z'.im with hy'def
  have hnz : ‖z‖ = nv ^ 2 := by rw [hz, norm_mul, hξ, one_mul, norm_pow]
  have hnz' : ‖z'‖ = ‖v'‖ ^ 2 := by rw [hz', norm_mul, hξ, one_mul, norm_pow]
  have hxN : x ≤ nv ^ 2 := hnz ▸ Complex.re_le_norm z
  have hNx : nv ^ 2 ≤ 2 * x := by
    have h1 : ‖z‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im z
    rw [hnz, abs_of_pos hx] at h1
    have : s₀ * x ≤ 1 * x := mul_le_mul_of_nonneg_right (hs₁.trans (by norm_num)) hx.le
    linarith
  have hxr : x ≤ r₁ := hxN.trans hnv2
  have hv'1 : ‖v'‖ ≤ 3 / 2 * nv := by
    have := norm_sub_norm_le v' v
    linarith
  have hvv : 3 / 2 * nv ≤ ‖v' + v‖ := by
    have h1 := norm_sub_norm_le (2 * v) (v - v')
    have e : 2 * v - (v - v') = v' + v := by ring
    rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_sub_rev] at h1
    linarith
  have hD : ‖z' - z‖ = ‖v' - v‖ * ‖v' + v‖ := by
    rw [hz, hz', show ξ * v' ^ 2 - ξ * v ^ 2 = ξ * ((v' - v) * (v' + v)) by ring, norm_mul,
      hξ, one_mul, norm_mul]
  have hdxD : |x' - x| ≤ ‖z' - z‖ := by
    rw [hxdef, hx'def, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hdyD : |y' - y| ≤ ‖z' - z‖ := by
    rw [hydef, hy'def, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hDxy : ‖z' - z‖ ≤ |x' - x| + |y' - y| := by
    have := Complex.norm_le_abs_re_add_abs_im (z' - z)
    rwa [Complex.sub_re, Complex.sub_im] at this
  have hDθ : ‖z' - z‖ ≤ θ * x := hDxy.trans (by
    have := hDθ0; rwa [Complex.sub_re, Complex.sub_im] at this)
  have hDθ' : |x' - x| + |y' - y| ≤ θ * x := by
    have := hDθ0; rwa [Complex.sub_re, Complex.sub_im] at this
  have hx'3 : |x'| ≤ 3 * x := by
    have h1 : |x'| ≤ ‖z'‖ := Complex.abs_re_le_norm _
    rw [hnz'] at h1
    have h2 : ‖v'‖ ^ 2 ≤ (3 / 2 * nv) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv'1 2
    have h3 : nv ^ 2 ≤ (1 + s₀) * x := by
      have h1 : ‖z‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im z
      rw [hnz, abs_of_pos hx] at h1
      linarith
    have : (1 + s₀) * x ≤ 4 / 3 * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    have e : (3 / 2 * nv) ^ 2 = 9 / 4 * nv ^ 2 := by ring
    linarith
  have hx'0 : 0 < x' := by
    have h1 : x - x' ≤ |x' - x| := by rw [abs_sub_comm]; exact le_abs_self _
    have : θ * x ≤ 1 / 8 * x := mul_le_mul_of_nonneg_right hθ8 hx.le
    linarith
  have hy'' : |y'| ≤ s₀ * x' := by rwa [abs_of_pos hx'0] at hy'
  have hv0 : v ≠ 0 := by
    intro h0
    have : z = 0 := by rw [hz, h0]; ring
    rw [hxdef, this, Complex.zero_re] at hx
    exact lt_irrefl _ hx
  have hnvp : 0 < nv := norm_pos_iff.2 hv0
  have hδD : ‖v' - v‖ * (3 / 2 * nv) ≤ ‖z' - z‖ := by
    rw [hD]; exact mul_le_mul_of_nonneg_left hvv (norm_nonneg _)
  -- the fifth-order parts
  set E := ξ * (2 * v * (quint p q s v + R) + (cub A κ v + quint p q s v + R) ^ 2) with hE
  set E' := ξ * (2 * v' * (quint p q s v' + R') + (cub A κ v' + quint p q s v' + R') ^ 2)
    with hE'
  have hρ1 : 2 * nv ≤ 1 := by linarith
  have hEE : ‖E' - E‖ ≤ CE * (2 * nv) ^ 5 * ‖v' - v‖ := by
    have h6 : K * nv ^ 6 ≤ K * (2 * nv) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnv0 (by linarith) 6) hK
    have h6' : K * ‖v'‖ ^ 6 ≤ K * (2 * nv) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 6) hK
    exact rest_lip hk hK hξ (by linarith) (by linarith) hρ1 (hR'.trans h6') (hR.trans h6) hRR
  have hE0 : ‖E‖ ≤ CE * nv ^ 6 := by
    have h := rest_lip (A := A) (p := p) (q := q) (s := s) hk hK (a := v) (b := 0) (Ra := R)
      (Rb := 0) (ρ := nv) hξ le_rfl (by rw [norm_zero]; exact hnv0) (by linarith) hR
      (by rw [norm_zero]; positivity) (by
        rw [sub_zero, sub_zero]
        calc ‖R‖ ≤ K * nv ^ 6 := hR
          _ = K * nv ^ 5 * nv := by ring)
    have e0 : ξ * (2 * 0 * (quint p q s 0 + 0) + (cub A κ 0 + quint p q s 0 + 0) ^ 2) = 0 := by
      simp [cub, quint]
    rw [e0, sub_zero, sub_zero] at h
    calc ‖E‖ ≤ CE * nv ^ 5 * nv := h
      _ = CE * nv ^ 6 := by ring
  -- `|E' − E| ≤ C₂ x² |Im D|`
  have hEE' : ‖E' - E‖ ≤ C₂ * x ^ 2 * (|x' - x| + |y' - y|) := by
    have h1 : ‖v' - v‖ ≤ ‖z' - z‖ / (3 / 2 * nv) := by
      rw [le_div_iff₀ (by positivity)]; exact hδD
    have h2 : CE * (2 * nv) ^ 5 * ‖v' - v‖ ≤ CE * (2 * nv) ^ 5 * (‖z' - z‖ / (3 / 2 * nv)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : CE * (2 * nv) ^ 5 * (‖z' - z‖ / (3 / 2 * nv)) =
        64 / 3 * CE * (nv ^ 2) ^ 2 * ‖z' - z‖ := by field_simp; ring
    have h3 : (nv ^ 2) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hNx 2
    have h4 : 64 / 3 * CE * (nv ^ 2) ^ 2 * ‖z' - z‖ ≤ 64 / 3 * CE * (2 * x) ^ 2 *
        (|x' - x| + |y' - y|) := by
      gcongr
    have e2 : 64 / 3 * CE * (2 * x) ^ 2 * (|x' - x| + |y' - y|) =
        256 / 3 * CE * x ^ 2 * (|x' - x| + |y' - y|) := by ring
    have h5 : 256 / 3 * CE * x ^ 2 * (|x' - x| + |y' - y|) ≤
        C₂ * x ^ 2 * (|x' - x| + |y' - y|) := by
      rw [hC₂]; gcongr; norm_num
    linarith
  -- the steps of `z` and `z'`
  have hzu := step_z (p := p) (q := q) (s := s) hk hξ hAξ v R
  have hzu' := step_z (p := p) (q := q) (s := s) hk hξ hAξ v' R'
  rw [← hE, ← hz, ← hnv] at hzu
  rw [← hE', ← hz'] at hzu'
  set u := v + cub A κ v + quint p q s v + R with hu
  set u' := v' + cub A κ v' + quint p q s v' + R' with hu'
  have hAz : (A * z).re = A.re * x - A.im * y := Complex.mul_re _ _
  have hAz' : (A * z').re = A.re * x' - A.im * y' := Complex.mul_re _ _
  have hxu : (ξ * u ^ 2).re = x + 4 * nv ^ 2 * (A.re * x - A.im * y) + E.re := by
    rw [hzu, Complex.add_re, Complex.add_re, Complex.ofReal_re, hAz]
  have hyu : (ξ * u ^ 2).im = y + E.im := by
    rw [hzu, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero]
  have hxu' : (ξ * u' ^ 2).re = x' + 4 * ‖v'‖ ^ 2 * (A.re * x' - A.im * y') + E'.re := by
    rw [hzu', Complex.add_re, Complex.add_re, Complex.ofReal_re, hAz']
  have hyu' : (ξ * u' ^ 2).im = y' + E'.im := by
    rw [hzu', Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero]
  have hRD : (ξ * u' ^ 2 - ξ * u ^ 2).re = (x' - x) + 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') -
      nv ^ 2 * (A.re * x - A.im * y)) + (E' - E).re := by
    rw [Complex.sub_re, hxu, hxu', Complex.sub_re]; ring
  have hID : (ξ * u' ^ 2 - ξ * u ^ 2).im = (y' - y) + (E' - E).im := by
    rw [Complex.sub_im, hyu, hyu', Complex.sub_im]; ring
  -- the linearization
  have hlin := lin_pair (ar := A.re) (ai := A.im) (nA := nA) (s₀ := s₀) (θ := θ)
    (D := ‖z' - z‖) hx hx'0 hy hy'' (N := nv ^ 2) (N' := ‖v'‖ ^ 2)
    (by rw [← hnz, Complex.sq_norm, Complex.normSq_apply]; ring)
    (by rw [← hnz', Complex.sq_norm, Complex.normSq_apply]; ring) (by positivity) (by positivity)
    hdxD hdyD (by rw [← hnz, ← hnz']; exact abs_norm_sub_norm_le z' z) hDθ
    (by
      have h1 : (A * (z' - z)).re = A.re * (x' - x) - A.im * (y' - y) := by
        rw [Complex.mul_re, Complex.sub_re, Complex.sub_im]
      rw [← h1]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul]))
    hreA himA
  have hx1 : x ≤ 1 := hxr.trans hr₁1
  have hEre : |E.re| ≤ 8 * CE * x ^ 3 := by
    have h1 : nv ^ 6 ≤ (2 * x) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hNx 3
      calc nv ^ 6 = (nv ^ 2) ^ 3 := by ring
        _ ≤ _ := this
    calc |E.re| ≤ ‖E‖ := Complex.abs_re_le_norm _
      _ ≤ CE * nv ^ 6 := hE0
      _ ≤ CE * (2 * x) ^ 3 := by gcongr
      _ = 8 * CE * x ^ 3 := by ring
  have hEIm : |(E' - E).im| ≤ C₂ * x ^ 2 * (|x' - x| + |y' - y|) :=
    (Complex.abs_im_le_norm _).trans hEE'
  have hERe : |(E' - E).re| ≤ C₂ * x ^ 2 * (|x' - x| + |y' - y|) :=
    (Complex.abs_re_le_norm _).trans hEE'
  -- constraints on `x`
  have hc1 : 8 * a * x ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a + 1)).1 (hxr.trans hr₁a)
    have e : x * (8 * a + 1) = 8 * a * x + x := by ring
    linarith
  have hc3 : 32 * CE * x ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * CE + 1)).1 (hxr.trans hr₁c)
    have e : x * (32 * CE + 1) = 32 * CE * x + x := by ring
    linarith
  have hc4 : 2 * C₂ * x ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂ + 1)).1 (hxr.trans hr₁b)
    have e : x * (2 * C₂ + 1) = 2 * C₂ * x + x := by ring
    linarith
  have hc5 : (16 * nA + 8 * CE) * x < 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * nA + 8 * CE + 1)).1 (hxr.trans hr₁e)
    have e : x * (16 * nA + 8 * CE + 1) = (16 * nA + 8 * CE) * x + x := by ring
    linarith
  have hc6 : 4 * L₀ * nv ^ 2 ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₀ + 1)).1 (hnv2.trans hr₁f)
    have e : nv ^ 2 * (4 * L₀ + 1) = 4 * L₀ * nv ^ 2 + nv ^ 2 := by ring
    have : 0 ≤ nv ^ 2 := by positivity
    linarith
  -- the new radius `X⁺ = Re (ξ u²)`
  have hp1 : x * x ≤ nv ^ 2 * x := mul_le_mul_of_nonneg_right hxN hx.le
  have hp2 : |A.im * nv ^ 2 * y| ≤ nA * (2 * x) * (s₀ * x) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nv ^ 2)]
    exact mul_le_mul (mul_le_mul himA hNx (by positivity) hnA0.le) hy (abs_nonneg _)
      (by positivity)
  have hp3 : |nv ^ 2 * (A.re * x - A.im * y)| ≤ (2 * x) * (nA * (2 * x)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nv ^ 2)]
    refine mul_le_mul hNx ?_ (abs_nonneg _) (by positivity)
    rw [← hAz]
    calc |(A * z).re| ≤ ‖A * z‖ := Complex.abs_re_le_norm _
      _ = nA * nv ^ 2 := by rw [norm_mul, hnz]
      _ ≤ nA * (2 * x) := by gcongr
  have hXup : (ξ * u ^ 2).re ≤ x - 2 * a * x ^ 2 := by
    rw [hxu]
    have e : 4 * nv ^ 2 * (A.re * x - A.im * y) = -4 * a * (nv ^ 2 * x) -
        4 * (A.im * nv ^ 2 * y) := by rw [ha]; ring
    have h1 := neg_abs_le (A.im * nv ^ 2 * y)
    have h2 := (le_abs_self E.re).trans hEre
    have h3 : 8 * nA * s₀ * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right hs4' (by positivity)
    have h4 : 8 * CE * x * x ^ 2 ≤ a * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by have : 0 ≤ CE * x := by positivity
                                     linarith) (by positivity)
    have h5 : a * (x * x) ≤ a * (nv ^ 2 * x) := mul_le_mul_of_nonneg_left hp1 ha0.le
    have e2 : nA * (2 * x) * (s₀ * x) = 2 * nA * s₀ * x ^ 2 := by ring
    have e3 : 8 * CE * x * x ^ 2 = 8 * CE * x ^ 3 := by ring
    have e4 : a * (x * x) = a * x ^ 2 := by ring
    rw [e]
    linarith
  have hXlow : 0 < (ξ * u ^ 2).re := by
    rw [hxu]
    have h1 := neg_abs_le (nv ^ 2 * (A.re * x - A.im * y))
    have h2 := (neg_le_neg hEre).trans (neg_abs_le E.re)
    have h3 : 8 * CE * x ^ 3 ≤ 8 * CE * x ^ 2 := by
      have : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
      gcongr
    have h4 : (16 * nA + 8 * CE) * x * x < 1 * x := mul_lt_mul_of_pos_right hc5 hx
    have e : 4 * nv ^ 2 * (A.re * x - A.im * y) = 4 * (nv ^ 2 * (A.re * x - A.im * y)) := by
      ring
    have e2 : (2 * x) * (nA * (2 * x)) = 4 * nA * x ^ 2 := by ring
    have e3 : (16 * nA + 8 * CE) * x * x = 16 * nA * x ^ 2 + 8 * CE * x ^ 2 := by ring
    rw [e]
    linarith
  have hNs : nv ^ 2 ≤ (1 + s₀) * x := by
    have h1 : ‖z‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im z
    rw [hnz, abs_of_pos hx] at h1
    linarith
  have hXlow2 : x - 5 * a * x ^ 2 ≤ (ξ * u ^ 2).re := by
    rw [hxu]
    have e : 4 * nv ^ 2 * (A.re * x - A.im * y) = -4 * a * (nv ^ 2 * x) -
        4 * (A.im * nv ^ 2 * y) := by rw [ha]; ring
    have h1 := le_abs_self (A.im * nv ^ 2 * y)
    have h2 := (neg_le_neg hEre).trans (neg_abs_le E.re)
    have hp2' : |A.im * nv ^ 2 * y| ≤ nA * ((1 + s₀) * x) * (s₀ * x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nv ^ 2)]
      exact mul_le_mul (mul_le_mul himA hNs (by positivity) hnA0.le) hy (abs_nonneg _)
        (by positivity)
    have h3 : nA * ((1 + s₀) * x) * (s₀ * x) ≤ a / 32 * x ^ 2 := by
      have k1 : nA * s₀ ≤ a / 64 := by linarith
      have k2 : (1 + s₀) ≤ 2 := by linarith
      have e : nA * ((1 + s₀) * x) * (s₀ * x) = (nA * s₀) * (1 + s₀) * x ^ 2 := by ring
      rw [e]
      have : (nA * s₀) * (1 + s₀) ≤ a / 64 * 2 :=
        mul_le_mul k1 k2 (by positivity) (by positivity)
      have : (nA * s₀) * (1 + s₀) * x ^ 2 ≤ a / 64 * 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have h4 : a * (nv ^ 2 * x) ≤ a * ((1 + s₀) * x * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNs hx.le) ha0.le
    have h5 : a * ((1 + s₀) * x * x) ≤ a * (17 / 16 * x ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ ha0.le
      have : (1 + s₀) * x * x = (1 + s₀) * x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : 8 * CE * x ^ 3 ≤ a / 4 * x ^ 2 := by
      have e : 8 * CE * x ^ 3 = (32 * CE * x) / 4 * x ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [e]
    linarith
  have hXlow : 0 < (ξ * u ^ 2).re := by
    have : 5 * a * x ^ 2 < x := by
      have e : 5 * a * x ^ 2 = (5 * a * x) * x := by ring
      rw [e]
      have : 0 < a * x := mul_pos ha0 hx
      have : 5 * a * x < 1 := by linarith
      have := mul_lt_mul_of_pos_right this hx
      linarith
    linarith
  have hzre : (z' - z).re = x' - x := Complex.sub_re _ _
  have hzim : (z' - z).im = y' - y := Complex.sub_im _ _
  rw [hzre, hzim]
  set P := x' - x with hP
  set Q := y' - y with hQ
  have hPQ0 : 0 ≤ |P| + |Q| := by positivity
  refine ⟨?_, hXlow, hXup, hXlow2, ?_, ?_⟩
  · -- closeness
    have hρ : ‖v'‖ ≤ 2 * nv := by linarith
    have hρv : nv ≤ 2 * nv := by linarith
    have hc := cub_lip (A := A) hk hρ hρv
    have hq := quint_lip (p := p) (q := q) (s := s) hρ hρv
    have p42 : (2 * nv) ^ 4 ≤ (2 * nv) ^ 2 := pow_le_pow_of_le_one (by positivity) hρ1
      (by norm_num)
    have p52 : (2 * nv) ^ 5 ≤ (2 * nv) ^ 2 := pow_le_pow_of_le_one (by positivity) hρ1
      (by norm_num)
    set δ := ‖v' - v‖ with hδdef
    have hd1 : ‖u' - u‖ ≤ 2 * δ := by
      have e : u' - u = (v' - v) + (cub A κ v' - cub A κ v) + (quint p q s v' - quint p q s v) +
          (R' - R) := by rw [hu, hu']; ring
      rw [e]
      have t1 := norm_add_le ((v' - v) + (cub A κ v' - cub A κ v) +
        (quint p q s v' - quint p q s v)) (R' - R)
      have t2 := norm_add₃_le (a := v' - v) (b := cub A κ v' - cub A κ v)
        (c := quint p q s v' - quint p q s v)
      have s1 : 5 * Sq * (2 * nv) ^ 4 * δ ≤ 5 * Sq * (2 * nv) ^ 2 * δ := by gcongr
      have s2 : K * (2 * nv) ^ 5 * δ ≤ K * (2 * nv) ^ 2 * δ := by gcongr
      have s3 : L₀ * (2 * nv) ^ 2 * δ ≤ 1 * δ := by
        have : L₀ * (2 * nv) ^ 2 = 4 * L₀ * nv ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hc6 (norm_nonneg _)
      have e2 : L₀ * (2 * nv) ^ 2 * δ = 6 * nA * (2 * nv) ^ 2 * δ + 5 * Sq * (2 * nv) ^ 2 * δ +
          K * (2 * nv) ^ 2 * δ := by rw [hL₀]; ring
      linarith
    have hd2 : δ ≤ nv / 12 := by
      have h1 : δ * (3 / 2 * nv) ≤ θ * x := hδD.trans hDθ
      have h2 : θ * x ≤ 1 / 8 * nv ^ 2 :=
        mul_le_mul hθ8 hxN hx.le (by norm_num)
      have h3 : δ * (3 / 2 * nv) ≤ (nv / 12) * (3 / 2 * nv) := by
        have : (nv / 12) * (3 / 2 * nv) = 1 / 8 * nv ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hu2 : nv / 2 ≤ ‖u‖ := by
      have hc0 := cub_lip (A := A) hk (a := v) (b := 0) (ρ := nv) le_rfl
        (by rw [norm_zero]; exact hnv0)
      have hq0 := quint_lip (p := p) (q := q) (s := s) (a := v) (b := 0) (ρ := nv) le_rfl
        (by rw [norm_zero]; exact hnv0)
      have cub0 : cub A κ 0 = 0 := by simp [cub]
      have quint0 : quint p q s 0 = 0 := by simp [quint]
      rw [cub0, sub_zero, sub_zero] at hc0
      rw [quint0, sub_zero, sub_zero] at hq0
      have hP : ‖cub A κ v + quint p q s v + R‖ ≤ L₀ * nv ^ 3 := by
        have t := norm_add₃_le (a := cub A κ v) (b := quint p q s v) (c := R)
        have q1 : 5 * Sq * nv ^ 4 * nv ≤ 5 * Sq * nv ^ 3 := by
          have : nv ^ 5 ≤ nv ^ 3 := pow_le_pow_of_le_one hnv0 (by linarith) (by norm_num)
          calc 5 * Sq * nv ^ 4 * nv = 5 * Sq * nv ^ 5 := by ring
            _ ≤ _ := by gcongr
        have q2 : K * nv ^ 6 ≤ K * nv ^ 3 := by
          have : nv ^ 6 ≤ nv ^ 3 := pow_le_pow_of_le_one hnv0 (by linarith) (by norm_num)
          gcongr
        have e : L₀ * nv ^ 3 = 6 * nA * nv ^ 2 * nv + 5 * Sq * nv ^ 3 + K * nv ^ 3 := by
          rw [hL₀]; ring
        linarith
      have e : u = v + (cub A κ v + quint p q s v + R) := by rw [hu]; ring
      have t := norm_sub_norm_le v (-(cub A κ v + quint p q s v + R))
      rw [sub_neg_eq_add, ← e, norm_neg] at t
      have : L₀ * nv ^ 3 ≤ nv / 2 := by
        have : L₀ * nv ^ 3 = (4 * L₀ * nv ^ 2) * (nv / 4) := by ring
        rw [this]
        have : (4 * L₀ * nv ^ 2) * (nv / 4) ≤ 1 * (nv / 4) :=
          mul_le_mul_of_nonneg_right hc6 (by positivity)
        linarith
      linarith
    linarith
  · -- the imaginary part
    rw [hID, add_sub_cancel_left]
    exact hEIm
  · -- the real part
    rw [hRD]
    set err := 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') - nv ^ 2 * (A.re * x - A.im * y)) -
      8 * A.re * x * (x' - x) + 4 * A.im * x * (y' - y) with herr
    have e : (x' - x) + 4 * (‖v'‖ ^ 2 * (A.re * x' - A.im * y') -
        nv ^ 2 * (A.re * x - A.im * y)) + (E' - E).re =
        P * (1 - 8 * a * x) - 4 * A.im * x * Q + err + (E' - E).re := by
      rw [herr, ha, hP, hQ]; ring
    rw [e]
    have t3 : |err| ≤ a / 2 * x * (|P| + |Q|) := by
      have h1 : 4 * nA * (θ + 4 * s₀) * x * ‖z' - z‖ ≤
          4 * nA * (θ + 4 * s₀) * x * (|P| + |Q|) := by gcongr
      have h3 : 4 * nA * (θ + 4 * s₀) ≤ a / 2 := by
        have e : 4 * nA * (θ + 4 * s₀) = (16 * nA * θ) / 4 + (64 * nA * s₀) / 4 := by ring
        rw [e]; linarith
      have h4 : 4 * nA * (θ + 4 * s₀) * x * (|P| + |Q|) ≤ a / 2 * x * (|P| + |Q|) := by
        gcongr
      linarith
    have t4 : |(E' - E).re| ≤ a / 2 * x * (|P| + |Q|) := by
      refine hERe.trans ?_
      have : C₂ * x ^ 2 * (|P| + |Q|) = (C₂ * x) * x * (|P| + |Q|) := by ring
      rw [this]
      gcongr
      linarith
    have hpos : 0 ≤ 1 - 8 * a * x := by linarith
    have t1 : |P * (1 - 8 * a * x)| = |P| * (1 - 8 * a * x) := by
      rw [abs_mul, abs_of_nonneg hpos]
    have t2 : |4 * A.im * x * Q| ≤ 4 * nA * x * |Q| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.le]
      have : |(4 : ℝ)| = 4 := by norm_num
      rw [this]
      gcongr
    have t5 := abs_add_le (P * (1 - 8 * a * x) - 4 * A.im * x * Q + err) (E' - E).re
    have t6 := abs_add_le (P * (1 - 8 * a * x) - 4 * A.im * x * Q) err
    have t7 := abs_sub (P * (1 - 8 * a * x)) (4 * A.im * x * Q)
    have e2 : (1 - 7 * a * x) * |P| + (4 * nA + a) * x * |Q| =
        |P| * (1 - 8 * a * x) + 4 * nA * x * |Q| + a / 2 * x * (|P| + |Q|) +
          a / 2 * x * (|P| + |Q|) := by ring
    linarith

set_option maxHeartbeats 4000000 in
/-- **Two nearby orbits in the sector: the transversal part of the separation is second
order.** In the setting of `pair_unique`, two orbits `v, v'` in the ball `‖w‖ ≤ r₁` and in the
sector `|Im z| ≤ s₀ |Re z|` (`z = ξ w²`) whose starts are close (`‖v'₀ − v₀‖ ≤ ‖v₀‖/2`,
`x₀ = Re z₀ > 0`, `|Re D₀| + |Im D₀| ≤ β x₀`, `D = z' − z`) satisfy
`|Im D₀| ≤ C x₀ (|Re D₀| + |Im D₀|)` with `C = 3 C₂ / (2 |Re A|)` (`C₂` of `pair_step`): along
the pair, `Re D` contracts and `Im D` moves by
`O(xₙ² |D|)` with `∑ xₙ² ≤ x₀ / (2 |Re A|)`, while `Im Dₙ → 0` (both orbits tend to `0` in the
sector), so `|Im D₀| = O(x₀ |D|)`. No lower rate and no cone condition are needed. -/
@[tmio T, powerlib_foundation] theorem pair_lin (hA : A.re < 0) (hk : κ * conj κ = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r₁ > 0, ∃ s₀ > 0, ∃ β > 0, ∃ C ≥ (0 : ℝ),
      C = 3 * (86 * (20 * (‖p‖ + ‖q‖ + ‖s‖) + 4 * K +
          2 * (6 * ‖A‖ + 5 * (‖p‖ + ‖q‖ + ‖s‖) + K) ^ 2)) / (2 * -A.re) ∧ ∀ ξ : ℂ, ‖ξ‖ = 1 →
      A * ξ ^ 2 = -(conj A * κ) → ∀ v v' R R' : ℕ → ℂ,
      (∀ n, v (n + 1) = v n + cub A κ (v n) + quint p q s (v n) + R n) →
      (∀ n, v' (n + 1) = v' n + cub A κ (v' n) + quint p q s (v' n) + R' n) →
      (∀ n, ‖v n‖ ≤ r₁) → (∀ n, ‖R n‖ ≤ K * ‖v n‖ ^ 6) → (∀ n, ‖R' n‖ ≤ K * ‖v' n‖ ^ 6) →
      (∀ n, ‖R' n - R n‖ ≤ K * max ‖v n‖ ‖v' n‖ ^ 5 * ‖v' n - v n‖) →
      (∀ n, |(ξ * v n ^ 2).im| ≤ s₀ * |(ξ * v n ^ 2).re|) →
      (∀ n, |(ξ * v' n ^ 2).im| ≤ s₀ * |(ξ * v' n ^ 2).re|) →
      ‖v' 0 - v 0‖ ≤ ‖v 0‖ / 2 → 0 < (ξ * v 0 ^ 2).re →
      |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).re| + |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).im| ≤
        β * (ξ * v 0 ^ 2).re →
      |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).im| ≤ C * (ξ * v 0 ^ 2).re *
        (|(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).re| + |(ξ * v' 0 ^ 2 - ξ * v 0 ^ 2).im|) := by
  obtain ⟨r₀, hr₀, s₁, hs₁, θ, hθ, C₂, hC₂, hC₂e, hstep⟩ :=
    pair_step (p := p) (q := q) (s := s) hA hk hK
  set a := -A.re with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set c₁ := 4 * ‖A‖ + a with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set β := θ / 2 with hβ
  have hβ0 : 0 < β := by positivity
  set c := c₁ / (7 * a) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcc : c₁ = 7 * a * c := by rw [hc]; field_simp
  set s₀ := min s₁ (min (θ / 12) (min (a * β / (3 * c₁)) 1)) with hs₀
  have hs₀0 : 0 < s₀ := lt_min hs₁ (lt_min (by positivity) (lt_min (by positivity) one_pos))
  have hs₀1 : s₀ ≤ s₁ := min_le_left _ _
  have hs₀2 : 12 * s₀ ≤ θ := by
    have h : s₀ ≤ θ / 12 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hs₀3 : 3 * c₁ * s₀ ≤ a * β := by
    have h : s₀ ≤ a * β / (3 * c₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hs1 : s₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set r₁ := min (min r₀ 1) (min (1 / (8 * a + 1)) (a / (4 * C₂ * (1 + c) + 1))) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr₀ one_pos) (lt_min (by positivity) (by positivity))
  refine ⟨r₁, hr₁0, s₀, hs₀0, β, hβ0, 3 * C₂ / (2 * a), by positivity, by rw [hC₂e],
    fun ξ hξ hAξ v v' R R' hv hv' hvr hR hR' hRR hsec hsec' hδ0 hx0 hD0 => ?_⟩
  have hvr₀ : ∀ n, ‖v n‖ ≤ r₀ := fun n => (hvr n).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₁1 : r₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁a : r₁ ≤ 1 / (8 * a + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁b : r₁ ≤ a / (4 * C₂ * (1 + c) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ n, X n = (ξ * v n ^ 2).re := ⟨_, fun n => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ n, P n = (ξ * v' n ^ 2 - ξ * v n ^ 2).re := ⟨_, fun n => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, ∀ n, Q n = (ξ * v' n ^ 2 - ξ * v n ^ 2).im := ⟨_, fun n => rfl⟩
  -- sizes: `X n ≤ ‖v n‖² ≤ r₁`
  have hXle : ∀ n, X n ≤ r₁ := by
    intro n
    have h1 : X n ≤ ‖v n‖ ^ 2 := by
      rw [hX]
      have := Complex.re_le_norm (ξ * v n ^ 2)
      rwa [norm_mul, hξ, one_mul, norm_pow] at this
    have h2 : ‖v n‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hvr n) 2
    have h3 : r₁ ^ 2 ≤ r₁ := by nlinarith
    linarith
  have h8a : ∀ n, 8 * a * X n ≤ 1 := by
    intro n
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a + 1)).1 ((hXle n).trans hr₁a)
    by_cases h : 0 ≤ X n
    · have e : X n * (8 * a + 1) = 8 * a * X n + X n := by ring
      linarith
    · push Not at h
      have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 8 * a) h
      linarith
  -- `|Q n| ≤ 6 s₀ X n` from the sectors, given closeness
  have hQs : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 → 0 < X n → |Q n| ≤ 6 * s₀ * X n := by
    intro n h1 h2
    set z := ξ * v n ^ 2 with hz
    set z' := ξ * v' n ^ 2 with hz'
    have hnz : ‖z‖ = ‖v n‖ ^ 2 := by rw [hz, norm_mul, hξ, one_mul, norm_pow]
    have hnz' : ‖z'‖ = ‖v' n‖ ^ 2 := by rw [hz', norm_mul, hξ, one_mul, norm_pow]
    have hv'1 : ‖v' n‖ ≤ 3 / 2 * ‖v n‖ := by
      have := norm_sub_norm_le (v' n) (v n)
      linarith
    have hy : |z.im| ≤ s₀ * X n := by
      have := hsec n; rwa [← hz, ← hX n, abs_of_pos h2] at this
    have hN : ‖v n‖ ^ 2 ≤ 2 * X n := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [hnz, ← hX n, abs_of_pos h2] at h
      nlinarith
    have hx' : |z'.re| ≤ 9 / 2 * X n := by
      have h := Complex.abs_re_le_norm z'
      rw [hnz'] at h
      have : ‖v' n‖ ^ 2 ≤ (3 / 2 * ‖v n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv'1 2
      nlinarith
    have hy' : |z'.im| ≤ s₀ * (9 / 2 * X n) :=
      (hsec' n).trans (mul_le_mul_of_nonneg_left hx' hs₀0.le)
    rw [hQ, Complex.sub_im]
    have := abs_sub z'.im z.im
    nlinarith
  -- the nonlinear invariant: closeness, `X n > 0`, `|P n| ≤ β X n`
  have hmaxg : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 → max ‖v n‖ ‖v' n‖ ≤ 2 * ‖v n‖ := by
    intro n h1
    have h0 := norm_nonneg (v n)
    have := norm_sub_norm_le (v' n) (v n)
    exact max_le (by linarith) (by linarith)
  have hst : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 → 0 < X n → |P n| ≤ β * X n →
      ‖v' (n + 1) - v (n + 1)‖ ≤ ‖v (n + 1)‖ / 2 ∧ 0 < X (n + 1) ∧
      X (n + 1) ≤ X n - 2 * a * X n ^ 2 ∧ X n - 5 * a * X n ^ 2 ≤ X (n + 1) ∧
      |Q (n + 1) - Q n| ≤ C₂ * X n ^ 2 * (|P n| + |Q n|) ∧
      |P (n + 1)| ≤ (1 - 7 * a * X n) * |P n| + c₁ * X n * |Q n| := by
    intro n h1 h2 h3
    have hQn := hQs n h1 h2
    have hy : |(ξ * v n ^ 2).im| ≤ s₁ * (ξ * v n ^ 2).re := by
      have := hsec n
      rw [← hX n] at this ⊢
      rw [abs_of_pos h2] at this
      exact this.trans (mul_le_mul_of_nonneg_right hs₀1 h2.le)
    have hy' : |(ξ * v' n ^ 2).im| ≤ s₁ * |(ξ * v' n ^ 2).re| :=
      (hsec' n).trans (mul_le_mul_of_nonneg_right hs₀1 (abs_nonneg _))
    have hDθ : |(ξ * v' n ^ 2 - ξ * v n ^ 2).re| + |(ξ * v' n ^ 2 - ξ * v n ^ 2).im| ≤
        θ * (ξ * v n ^ 2).re := by
      rw [← hP n, ← hQ n, ← hX n]
      have : 6 * s₀ * X n ≤ θ / 2 * X n := mul_le_mul_of_nonneg_right (by linarith) h2.le
      have e : θ * X n = β * X n + θ / 2 * X n := by rw [hβ]; ring
      linarith
    have := hstep ξ hξ hAξ (v n) (v' n) (R n) (R' n) (hvr₀ n) h1 (hR n) (hR' n)
      ((hRR n).trans (by gcongr; exact hmaxg n h1)) (by rw [← hX n]; exact h2) hy hy' hDθ
    simp only [hX, hP, hQ]
    rw [hv n, hv' n]
    exact this
  have hinv : ∀ n, ‖v' n - v n‖ ≤ ‖v n‖ / 2 ∧ 0 < X n ∧ |P n| ≤ β * X n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hδ0, by rw [hX]; exact hx0, ?_⟩
      have := hD0; rw [← hP 0, ← hQ 0, ← hX 0] at this
      linarith [abs_nonneg (Q 0)]
    | succ n ih =>
      obtain ⟨k1, k2, -, k4, -, k6⟩ := hst n ih.1 ih.2.1 ih.2.2
      refine ⟨k1, k2, ?_⟩
      have hQn := hQs n ih.1 ih.2.1
      have hXn := ih.2.1
      have h7 : 0 ≤ 1 - 7 * a * X n := by linarith [h8a n]
      have t1 : (1 - 7 * a * X n) * |P n| ≤ (1 - 7 * a * X n) * (β * X n) :=
        mul_le_mul_of_nonneg_left ih.2.2 h7
      have t2 : c₁ * X n * |Q n| ≤ c₁ * X n * (6 * s₀ * X n) :=
        mul_le_mul_of_nonneg_left hQn (by positivity)
      have t3 : c₁ * X n * (6 * s₀ * X n) ≤ 2 * a * β * X n ^ 2 := by
        have e : c₁ * X n * (6 * s₀ * X n) = 2 * (3 * c₁ * s₀) * X n ^ 2 := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right hs₀3 (by positivity : (0 : ℝ) ≤ 2 * X n ^ 2)
        linarith
      have t4 : β * (X n - 5 * a * X n ^ 2) ≤ β * X (n + 1) :=
        mul_le_mul_of_nonneg_left k4 hβ0.le
      have e : (1 - 7 * a * X n) * (β * X n) + 2 * a * β * X n ^ 2 =
          β * (X n - 5 * a * X n ^ 2) := by ring
      linarith
  have hst' : ∀ n, X (n + 1) ≤ X n - 2 * a * X n ^ 2 ∧
      |Q (n + 1) - Q n| ≤ C₂ * X n ^ 2 * (|P n| + |Q n|) ∧
      |P (n + 1)| ≤ (1 - 7 * a * X n) * |P n| + c₁ * X n * |Q n| := fun n => by
    obtain ⟨-, -, k3, -, k5, k6⟩ := hst n (hinv n).1 (hinv n).2.1 (hinv n).2.2
    exact ⟨k3, k5, k6⟩
  -- `2 a ∑_{j<n} X j² ≤ X 0`
  have hsumX : ∀ n, 2 * a * ∑ j ∈ Finset.range n, X j ^ 2 ≤ X 0 - X n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [(hst' n).1]
  have hsumX' : ∀ n, ∑ j ∈ Finset.range n, X j ^ 2 ≤ X 0 / (2 * a) := by
    intro n
    rw [le_div_iff₀ (by positivity)]
    linarith [hsumX n, (hinv n).2.1]
  -- the linear bootstrap
  set N₀ := |P 0| + |Q 0| with hN₀
  set J := |Q 0| with hJ
  set G := C₂ * X 0 / (2 * a) with hG
  have hG0 : 0 ≤ G := by have := (hinv 0).2.1; positivity
  have hGc : G * (1 + c) ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C₂ * (1 + c) + 1)).1
      ((hXle 0).trans hr₁b)
    have hX0 := (hinv 0).2.1
    rw [hG, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC₂ (mul_nonneg hX0.le (by positivity : (0 : ℝ) ≤ 1 + c))]
  set T := 2 * (J + G * N₀) with hT
  have hT0 : 0 ≤ T := by positivity
  have hboot : ∀ n, |P n| ≤ N₀ + c * T ∧
      |Q n - Q 0| ≤ C₂ * (N₀ + (1 + c) * T) * ∑ j ∈ Finset.range n, X j ^ 2 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [hN₀]; linarith [abs_nonneg (Q 0), mul_nonneg hc0 hT0], by simp⟩
    | succ n ih =>
      have hXn := (hinv n).2.1
      have hQn : |Q n| ≤ T := by
        have h1 : C₂ * (N₀ + (1 + c) * T) * ∑ j ∈ Finset.range n, X j ^ 2 ≤
            C₂ * (N₀ + (1 + c) * T) * (X 0 / (2 * a)) :=
          mul_le_mul_of_nonneg_left (hsumX' n) (by positivity)
        have e : C₂ * (N₀ + (1 + c) * T) * (X 0 / (2 * a)) = G * N₀ + G * (1 + c) * T := by
          rw [hG]; ring
        have h2 : G * (1 + c) * T ≤ 1 / 4 * T := mul_le_mul_of_nonneg_right hGc hT0
        have h3 := abs_sub_abs_le_abs_sub (Q n) (Q 0)
        have h4 : 0 ≤ G * N₀ := by positivity
        linarith [ih.2]
      obtain ⟨-, k5, k6⟩ := hst' n
      constructor
      · have h7 : 0 ≤ 1 - 7 * a * X n := by linarith [h8a n]
        have t1 : (1 - 7 * a * X n) * |P n| ≤ (1 - 7 * a * X n) * (N₀ + c * T) :=
          mul_le_mul_of_nonneg_left ih.1 h7
        have t2 : c₁ * X n * |Q n| ≤ c₁ * X n * T :=
          mul_le_mul_of_nonneg_left hQn (by positivity)
        have e : (1 - 7 * a * X n) * (N₀ + c * T) + c₁ * X n * T =
            N₀ + c * T - 7 * a * X n * N₀ := by rw [hcc]; ring
        have t3 : 0 ≤ 7 * a * X n * N₀ := by positivity
        linarith
      · rw [Finset.sum_range_succ, mul_add]
        have h1 : |Q (n + 1) - Q 0| ≤ |Q (n + 1) - Q n| + |Q n - Q 0| := by
          have := abs_add_le (Q (n + 1) - Q n) (Q n - Q 0)
          rwa [sub_add_sub_cancel] at this
        have h2 : C₂ * X n ^ 2 * (|P n| + |Q n|) ≤ C₂ * (N₀ + (1 + c) * T) * X n ^ 2 := by
          have : |P n| + |Q n| ≤ N₀ + (1 + c) * T := by linarith [ih.1]
          calc C₂ * X n ^ 2 * (|P n| + |Q n|) ≤ C₂ * X n ^ 2 * (N₀ + (1 + c) * T) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
        linarith [ih.2]
  -- `Im Dₙ → 0`: `J ≤ G (N₀ + (1 + c) T)`
  set B := G * (N₀ + (1 + c) * T) with hB
  have hJn : ∀ n, J ≤ 6 * s₀ * X n + B := by
    intro n
    have h1 := hQs n (hinv n).1 (hinv n).2.1
    have h2 := (hboot n).2
    have h3 : C₂ * (N₀ + (1 + c) * T) * ∑ j ∈ Finset.range n, X j ^ 2 ≤ B := by
      calc _ ≤ C₂ * (N₀ + (1 + c) * T) * (X 0 / (2 * a)) :=
            mul_le_mul_of_nonneg_left (hsumX' n) (by positivity)
        _ = B := by rw [hB, hG]; ring
    have h4 := abs_sub_abs_le_abs_sub (Q 0) (Q n)
    rw [abs_sub_comm] at h4
    linarith
  have hJB : J ≤ B := by
    by_contra hlt
    push Not at hlt
    set m := (J - B) / (6 * s₀) with hm
    have hm0 : 0 < m := div_pos (by linarith) (by positivity)
    have hXm : ∀ n, m ≤ X n := by
      intro n
      rw [hm, div_le_iff₀ (by positivity)]
      linarith [hJn n]
    obtain ⟨n, hn⟩ := exists_nat_gt (X 0 / (2 * a) / m ^ 2)
    have h1 : (n : ℝ) * m ^ 2 ≤ ∑ j ∈ Finset.range n, X j ^ 2 := by
      have : ∑ j ∈ Finset.range n, m ^ 2 ≤ ∑ j ∈ Finset.range n, X j ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hm0.le (hXm j) 2
      simpa using this
    have h2 := hsumX' n
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  -- conclusion: `J ≤ 3 G N₀`
  have hfin : J ≤ 3 * G * N₀ := by
    have h1 : B = G * N₀ + G * (1 + c) * T := by rw [hB]; ring
    have h2 : G * (1 + c) * T ≤ 1 / 4 * T := mul_le_mul_of_nonneg_right hGc hT0
    rw [hT] at h2
    nlinarith
  rw [← hP 0, ← hQ 0, ← hX 0]
  calc J ≤ 3 * G * N₀ := hfin
    _ = 3 * C₂ / (2 * a) * X 0 * (|P 0| + |Q 0|) := by rw [hG, hN₀]; ring

end Lipschitz

/-! ## The fast curve -/

section Curve

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- In the sector `quartic η ≤ λ · quartic κ` (`λ ≤ 1/2`, `ξ² = η`, `|ξ| = |κ| = 1`) the
coordinate `z = ξ w²` satisfies `(Im z)² ≤ 2 λ (Re z)²` (`quartic η w = 2 (Im z)²`). -/
@[tmio T, powerlib_foundation] theorem im_sq_le_of_quartic {ξ η κ w : ℂ} {lam : ℝ}
    (hξ : ‖ξ‖ = 1) (hξη : ξ ^ 2 = η) (hκ : ‖κ‖ = 1) (hlam : lam ≤ 1 / 2) (hlam0 : 0 ≤ lam)
    (h : quartic η w ≤ lam * quartic κ w) : (ξ * w ^ 2).im ^ 2 ≤ 2 * lam * (ξ * w ^ 2).re ^ 2 := by
  set z := ξ * w ^ 2 with hz
  have hzn : ‖w‖ ^ 4 = z.re ^ 2 + z.im ^ 2 := by
    have : ‖z‖ ^ 2 = ‖w‖ ^ 4 := by rw [hz, norm_mul, norm_pow, hξ]; ring
    rw [← this, Complex.sq_norm, Complex.normSq_apply]; ring
  have hq : quartic η w = 2 * z.im ^ 2 := by
    have e : η * w ^ 4 = z ^ 2 := by rw [hz, mul_pow, hξη]; ring
    have e2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    simp only [quartic]; rw [e, e2, hzn]; ring
  have hk : quartic κ w ≤ 2 * (z.re ^ 2 + z.im ^ 2) := by
    have h1 : -(κ * w ^ 4).re ≤ ‖κ * w ^ 4‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_mul, hκ, one_mul, norm_pow] at h1
    simp only [quartic]; rw [← hzn]; linarith
  rw [hq] at h
  have : lam * quartic κ w ≤ lam * (2 * (z.re ^ 2 + z.im ^ 2)) :=
    mul_le_mul_of_nonneg_left hk hlam0
  have : lam * z.im ^ 2 ≤ 1 / 2 * z.im ^ 2 := mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
  nlinarith

/-- The rotating frame of the `1:4` normal form: `μ̄ⁿ⁺¹ nf14(μⁿ v) = v + cub A κ v + quint p q s v`
(`|μ| = 1`, `μ⁴ = 1`, `μ̄ nf14 w − w = cub A κ w + quint p q s w`). -/
@[tmio T, powerlib_foundation] theorem nf14_frame {μ c d c₂ e₁ e₀ A κ p q s : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hnf : ∀ w : ℂ, conj μ * nf14 μ c d c₂ e₁ e₀ w - w = cub A κ w + quint p q s w)
    (n : ℕ) (v : ℂ) :
    conj μ ^ (n + 1) * nf14 μ c d c₂ e₁ e₀ (μ ^ n * v) = v + cub A κ v + quint p q s v := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  set m := μ ^ n with hm
  have hmc : m * conj m = 1 := by rw [hm, map_pow, ← mul_pow, hμc, one_pow]
  have hm4 : m ^ 4 = 1 := by rw [hm, ← pow_mul, mul_comm, pow_mul, h4, one_pow]
  have hcm : conj μ ^ n = conj m := by rw [hm, map_pow]
  have hc3 : conj m = m ^ 3 := by linear_combination (-conj m) * hm4 + m ^ 3 * hmc
  have hcub : cub A κ (m * v) = m * cub A κ v := by
    simp only [cub, map_mul, hc3]
    linear_combination (A * v ^ 2 * conj v * m - A * conj κ * conj v ^ 3 * m * (m ^ 4 + 1)) * hm4
  have hquint : quint p q s (m * v) = m * quint p q s v := by
    simp only [quint, map_mul, hc3]
    linear_combination (p * v ^ 3 * conj v ^ 2 * m * (m ^ 4 + 1) +
      q * v * conj v ^ 4 * m * (m ^ 8 + m ^ 4 + 1) + s * v ^ 5 * m) * hm4
  have e := hnf (m * v)
  rw [pow_succ, hcm, mul_assoc, show conj μ * nf14 μ c d c₂ e₁ e₀ (m * v) =
    m * v + cub A κ (m * v) + quint p q s (m * v) by linear_combination e, hcub, hquint]
  linear_combination (v + cub A κ v + quint p q s v) * hmc

/-- `quartic` is invariant under `w ↦ μ̄ⁿ w` (`|μ| = 1`, `μ⁴ = 1`). -/
@[tmio T, powerlib_foundation] theorem quartic_conj_pow {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) (n : ℕ) (g w : ℂ) : quartic g (conj μ ^ n * w) = quartic g w := by
  have h1 : ‖conj μ ^ n‖ = 1 := by rw [norm_pow, Complex.norm_conj, hμ, one_pow]
  have h2 : (conj μ ^ n) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, h4, map_one, one_pow]
  simp only [quartic, norm_mul, h1, one_mul, mul_pow, h2]

/-- On the segment `r ζ (1 + i τ)` the sector `|Im z| ≤ s |Re z|` (`z = r² (1 + i τ)² + O(r³)`)
forces `|τ| ≤ s` and `Re z > 0`. -/
@[tmio T, powerlib_foundation] private theorem tau_small {r τ sg C er ei : ℝ} (hr : 0 < r)
    (hτ : |τ| ≤ 1) (hsg0 : 0 < sg) (hsg : sg ≤ 1 / 16) (hC : 0 ≤ C) (hCr : 2 * C * r ≤ sg)
    (her : |er| ≤ C * r ^ 3) (hei : |ei| ≤ C * r ^ 3)
    (hsec : |2 * r ^ 2 * τ + ei| ≤ sg * |r ^ 2 * (1 - τ ^ 2) + er|) :
    |τ| ≤ sg ∧ 0 < r ^ 2 * (1 - τ ^ 2) + er := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hτ2 : τ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
  have hC3 : C * r ^ 3 ≤ sg / 2 * r ^ 2 := by
    have : C * r ^ 3 = (2 * C * r) / 2 * r ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hr2.le
  have h1 : |r ^ 2 * (1 - τ ^ 2) + er| ≤ r ^ 2 + C * r ^ 3 := by
    have := abs_add_le (r ^ 2 * (1 - τ ^ 2)) er
    have h2 : |r ^ 2 * (1 - τ ^ 2)| ≤ r ^ 2 := by
      rw [abs_mul, abs_of_pos hr2, abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg τ]
    linarith
  have h2 : 2 * r ^ 2 * |τ| ≤ sg * (r ^ 2 + C * r ^ 3) + C * r ^ 3 := by
    have h3 := abs_add_le (2 * r ^ 2 * τ + ei) (-ei)
    rw [abs_neg, add_neg_cancel_right, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r ^ 2)]
      at h3
    have h4 := mul_le_mul_of_nonneg_left h1 hsg0.le
    linarith
  have h5 : sg * (C * r ^ 3) ≤ C * r ^ 3 := by
    have := mul_le_mul_of_nonneg_right (hsg.trans (by norm_num : (1 / 16 : ℝ) ≤ 1))
      (by positivity : 0 ≤ C * r ^ 3)
    linarith
  have hτs : |τ| ≤ sg := by
    have : 2 * r ^ 2 * |τ| ≤ 2 * r ^ 2 * sg := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨hτs, ?_⟩
  have hτ2' : τ ^ 2 ≤ 1 / 256 := by
    have : |τ| ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hτs.trans hsg) 2
    rw [sq_abs] at this; linarith
  have := neg_abs_le er
  have h6 : r ^ 2 * (1 / 256) ≥ r ^ 2 * τ ^ 2 := mul_le_mul_of_nonneg_left hτ2' hr2.le
  have h7 : sg / 2 * r ^ 2 ≤ 1 / 32 * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hr2.le
  nlinarith

/-- Two points `r ζ (1 + i τ)`, `r ζ (1 + i τ')` with `|τ|, |τ'| ≤ 1/16` have
`D = z' − z = r² ((1 + i τ')² − (1 + i τ)²) + O(r³ |τ' − τ|)` in the cone `|Re D| ≤ |Im D|`. -/
@[tmio T, powerlib_foundation] private theorem cone_init {r τ τ' Cc er ei M : ℝ} (hr : 0 < r)
    (hτ : |τ| ≤ 1 / 16) (hτ' : |τ'| ≤ 1 / 16) (hCr : Cc * r ≤ 1 / 2) (hM : 1 ≤ M)
    (her : |er| ≤ Cc * r ^ 3 * |τ' - τ|) (hei : |ei| ≤ Cc * r ^ 3 * |τ' - τ|) :
    |-(r ^ 2 * (τ' - τ) * (τ' + τ)) + er| ≤ M * |2 * r ^ 2 * (τ' - τ) + ei| := by
  have hr2 : 0 < r ^ 2 := by positivity
  set Δ := |τ' - τ| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hC3 : Cc * r ^ 3 * Δ ≤ 1 / 2 * (r ^ 2 * Δ) := by
    have : Cc * r ^ 3 * Δ = (Cc * r) * (r ^ 2 * Δ) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hCr (by positivity)
  have h1 : |-(r ^ 2 * (τ' - τ) * (τ' + τ)) + er| ≤ r ^ 2 * Δ * (1 / 8) + Cc * r ^ 3 * Δ := by
    have := abs_add_le (-(r ^ 2 * (τ' - τ) * (τ' + τ))) er
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hr2] at this
    have h2 : |τ' + τ| ≤ 1 / 8 := (abs_add_le _ _).trans (by linarith)
    have h3 : r ^ 2 * Δ * |τ' + τ| ≤ r ^ 2 * Δ * (1 / 8) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have h2 : 2 * (r ^ 2 * Δ) - Cc * r ^ 3 * Δ ≤ |2 * r ^ 2 * (τ' - τ) + ei| := by
    have := abs_add_le (2 * r ^ 2 * (τ' - τ) + ei) (-ei)
    rw [abs_neg, add_neg_cancel_right, abs_mul, abs_of_pos (by positivity :
      (0 : ℝ) < 2 * r ^ 2)] at this
    have e : 2 * r ^ 2 * Δ = 2 * (r ^ 2 * Δ) := by ring
    linarith
  have h3 : |2 * r ^ 2 * (τ' - τ) + ei| ≤ M * |2 * r ^ 2 * (τ' - τ) + ei| :=
    le_mul_of_one_le_left (abs_nonneg _) hM
  have : 0 ≤ r ^ 2 * Δ := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The transversal at small radius.** Two points `w, w'` within `4 C₀ r²` of
`r ζ (1 + i τ)`, `r ζ (1 + i τ')` (`ξ ζ² = 1`), with errors `2 C₄ r`-Lipschitz along the
transversal, both in the sector `|Im ξw²| ≤ sg |Re ξw²|`: then `w'` is close to `w`,
`Re ξw² > 0`, `ξw'² − ξw²` is in the cone `|Re| ≤ M |Im|`, `w' = w` forces `τ = τ'`, and
`|τ| ≤ sg` (`tau_small`). -/
@[tmio T, powerlib_foundation] private theorem transversal_geom {r τ τ' C₀ C₄ sg M : ℝ}
    {ζ ξ w w' : ℂ} (hr : 0 < r) (hτ : |τ| ≤ 1) (hτ' : |τ'| ≤ 1) (hC₀ : 0 ≤ C₀) (hC₄ : 0 ≤ C₄)
    (hsg0 : 0 < sg) (hsg : sg ≤ 1 / 16) (hM : 1 ≤ M) (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1)
    (hξζ : ξ * ζ ^ 2 = 1) (hr5 : 2 * r ≤ sg / (48 * C₀ + 1))
    (hr6 : 2 * r ≤ 1 / (2 * (16 * C₄ + 8 * C₀) + 1)) (hr7 : 2 * r ≤ 1 / (4 * C₄ + 1))
    (he : ‖w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r ^ 2)
    (he' : ‖w' - (r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r ^ 2)
    (hde : ‖(w' - (r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)) -
        (w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))‖ ≤
      2 * C₄ * r * ‖(r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) -
        (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖)
    (hs : |(ξ * w ^ 2).im| ≤ sg * |(ξ * w ^ 2).re|)
    (hs' : |(ξ * w' ^ 2).im| ≤ sg * |(ξ * w' ^ 2).re|) :
    ‖w' - w‖ ≤ ‖w‖ / 2 ∧ 0 < (ξ * w ^ 2).re ∧
      |(ξ * w' ^ 2 - ξ * w ^ 2).re| ≤ M * |(ξ * w' ^ 2 - ξ * w ^ 2).im| ∧
      (w' = w → τ = τ') ∧ |τ| ≤ sg := by
  -- smallness
  have hC0r : 96 * C₀ * r ≤ sg := by
    rw [le_div_iff₀ (by positivity)] at hr5
    have : 2 * r * (48 * C₀ + 1) = 96 * C₀ * r + 2 * r := by ring
    linarith
  have hCcr : (16 * C₄ + 8 * C₀) * r ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hr6
    have : 2 * r * (2 * (16 * C₄ + 8 * C₀) + 1) = 4 * ((16 * C₄ + 8 * C₀) * r) + 2 * r := by
      ring
    linarith
  have hC4r : C₄ * r ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hr7
    have : 2 * r * (4 * C₄ + 1) = 8 * (C₄ * r) + 2 * r := by ring
    linarith
  have hC0r' : 16 * C₀ * r ≤ 1 := by linarith
  -- the transversal points
  have hnt : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖1 + (t : ℂ) * Complex.I‖ ∧ ‖1 + (t : ℂ) * Complex.I‖ ≤ 2 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have := Complex.abs_re_le_norm (1 + (t : ℂ) * Complex.I)
      simpa using this
    · have := norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
      rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        at this
      linarith
  have hncc : ∀ t : ℝ, ‖(r : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)‖ =
      r * ‖1 + (t : ℂ) * Complex.I‖ := fun t => by
    rw [norm_mul, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hsq : ∀ t : ℝ, ξ * ((r : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)) ^ 2 =
      ((r ^ 2 * (1 - t ^ 2) : ℝ) : ℂ) + ((2 * r ^ 2 * t : ℝ) : ℂ) * Complex.I := fun t => by
    push_cast
    linear_combination ((r : ℂ) ^ 2 * (1 + (t : ℂ) * Complex.I) ^ 2) * hξζ +
      ((r : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq
  have hdcc : (r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)
      = (r : ℂ) * ζ * (((τ' - τ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hndc : ‖(r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖
      = r * |τ' - τ| := by
    rw [hdcc, norm_mul, norm_mul, norm_mul, hζ, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, Real.norm_of_nonneg hr.le, Real.norm_eq_abs]
    ring
  obtain ⟨n1, n2⟩ := hnt τ hτ
  obtain ⟨n1', n2'⟩ := hnt τ' hτ'
  have hcn := hncc τ
  have hcn' := hncc τ'
  have hq := hsq τ
  have hq' := hsq τ'
  generalize (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) = cc at he hde hcn hq hndc
  generalize (r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) = cc' at he' hde hcn' hq' hndc
  obtain ⟨e, rfl⟩ : ∃ e, w = cc + e := ⟨w - cc, by ring⟩
  obtain ⟨e', rfl⟩ : ∃ e', w' = cc' + e' := ⟨w' - cc', by ring⟩
  rw [add_sub_cancel_left] at he
  rw [add_sub_cancel_left] at he'
  rw [add_sub_cancel_left, add_sub_cancel_left, hndc] at hde
  have hcc2 : ‖cc‖ ≤ 2 * r := by
    rw [hcn]; have := mul_le_mul_of_nonneg_left n2 hr.le; linarith
  have hcc1 : r ≤ ‖cc‖ := by
    rw [hcn]; have := mul_le_mul_of_nonneg_left n1 hr.le; linarith
  have hcc2' : ‖cc'‖ ≤ 2 * r := by
    rw [hcn']; have := mul_le_mul_of_nonneg_left n2' hr.le; linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  -- the error of `ξ w²`
  have hEb : ∀ c₁ e₁ : ℂ, ‖c₁‖ ≤ 2 * r → ‖e₁‖ ≤ 4 * C₀ * r ^ 2 →
      ‖ξ * (c₁ + e₁) ^ 2 - ξ * c₁ ^ 2‖ ≤ 24 * C₀ * r ^ 3 := by
    intro c₁ e₁ hc he₁
    have e : ξ * (c₁ + e₁) ^ 2 - ξ * c₁ ^ 2 = ξ * e₁ * (2 * c₁ + e₁) := by ring
    rw [e, norm_mul, norm_mul, hξ, one_mul]
    have h1 : ‖2 * c₁ + e₁‖ ≤ 4 * r + 4 * C₀ * r ^ 2 := by
      have := norm_add_le (2 * c₁) e₁
      rw [norm_mul, Complex.norm_two] at this
      linarith
    have h2 : ‖e₁‖ * ‖2 * c₁ + e₁‖ ≤ 4 * C₀ * r ^ 2 * (4 * r + 4 * C₀ * r ^ 2) :=
      mul_le_mul he₁ h1 (norm_nonneg _) (by positivity)
    have h3 : 4 * C₀ * r ^ 2 * (4 * C₀ * r ^ 2) ≤ 4 * C₀ * r ^ 2 * (r / 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 4 * C₀ * r ^ 2 = (16 * C₀ * r) * (r / 4) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) hC0r'
    nlinarith
  have hE := hEb cc e hcc2 he
  have hE' := hEb cc' e' hcc2' he'
  have hre : ∀ (c₁ e₁ : ℂ) (a b : ℝ), ξ * c₁ ^ 2 = (a : ℂ) + (b : ℂ) * Complex.I →
      (ξ * (c₁ + e₁) ^ 2).re = a + (ξ * (c₁ + e₁) ^ 2 - ξ * c₁ ^ 2).re ∧
      (ξ * (c₁ + e₁) ^ 2).im = b + (ξ * (c₁ + e₁) ^ 2 - ξ * c₁ ^ 2).im := by
    intro c₁ e₁ a b h
    have e : ξ * (c₁ + e₁) ^ 2 = ξ * c₁ ^ 2 + (ξ * (c₁ + e₁) ^ 2 - ξ * c₁ ^ 2) := by ring
    constructor
    · conv_lhs => rw [e]
      rw [Complex.add_re, h]; simp
    · conv_lhs => rw [e]
      rw [Complex.add_im, h]; simp
  obtain ⟨hr1, hi1⟩ := hre cc e _ _ hq
  obtain ⟨hr1', hi1'⟩ := hre cc' e' _ _ hq'
  have hab : ∀ z : ℂ, ‖z‖ ≤ 24 * C₀ * r ^ 3 → |z.re| ≤ 24 * C₀ * r ^ 3 ∧
      |z.im| ≤ 24 * C₀ * r ^ 3 := fun z hz =>
    ⟨(Complex.abs_re_le_norm z).trans hz, (Complex.abs_im_le_norm z).trans hz⟩
  have h48 : 2 * (24 * C₀) * r ≤ sg := by linarith
  obtain ⟨hτs, hx0⟩ := tau_small hr hτ hsg0 hsg (by positivity) h48 (hab _ hE).1 (hab _ hE).2
    (by rw [hr1, hi1] at hs; exact hs)
  obtain ⟨hτs', -⟩ := tau_small hr hτ' hsg0 hsg (by positivity) h48 (hab _ hE').1 (hab _ hE').2
    (by rw [hr1', hi1'] at hs'; exact hs')
  have hΔ : |τ' - τ| ≤ 1 / 8 := by
    have := abs_sub τ' τ; linarith
  have hΔ0 : 0 ≤ |τ' - τ| := abs_nonneg _
  have hde' : ‖e' - e‖ ≤ 2 * C₄ * r * (r * |τ' - τ|) := hde
  have hdc : ‖cc' - cc‖ = r * |τ' - τ| := hndc
  refine ⟨?_, by rw [hr1]; exact hx0, ?_, ?_, hτs⟩
  · -- closeness
    have e1 : cc' + e' - (cc + e) = (cc' - cc) + (e' - e) := by ring
    rw [e1]
    have h1 := norm_add_le (cc' - cc) (e' - e)
    have h2 : r - 4 * C₀ * r ^ 2 ≤ ‖cc + e‖ := by
      have := norm_sub_norm_le cc (-e)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    have h3 : 4 * C₀ * r ^ 2 ≤ r / 4 := by
      have : 4 * C₀ * r ^ 2 = (16 * C₀ * r) * (r / 4) := by ring
      rw [this]; exact mul_le_of_le_one_left (by positivity) hC0r'
    have h4 : 2 * C₄ * r * (r * |τ' - τ|) ≤ r * |τ' - τ| / 4 := by
      have : 2 * C₄ * r * (r * |τ' - τ|) = (2 * (C₄ * r)) * (r * |τ' - τ|) := by ring
      rw [this]
      have : 2 * (C₄ * r) ≤ 1 / 4 := by linarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hr.le hΔ0)
      linarith
    have h5 : r * |τ' - τ| ≤ r / 8 := by
      have := mul_le_mul_of_nonneg_left hΔ hr.le; linarith
    linarith
  · -- the cone
    set G := (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2) - (ξ * cc' ^ 2 - ξ * cc ^ 2) with hG
    have hGe : G = ξ * ((cc' - cc) * (e' + e) + (e' - e) * (cc' + cc + e' + e)) := by
      rw [hG]; ring
    have hGb : ‖G‖ ≤ (16 * C₄ + 8 * C₀) * r ^ 3 * |τ' - τ| := by
      rw [hGe, norm_mul, hξ, one_mul]
      have h1 := norm_add_le ((cc' - cc) * (e' + e)) ((e' - e) * (cc' + cc + e' + e))
      rw [norm_mul, norm_mul] at h1
      have h2 : ‖e' + e‖ ≤ 8 * C₀ * r ^ 2 := (norm_add_le _ _).trans (by linarith)
      have h3 : ‖cc' + cc + e' + e‖ ≤ 4 * r + 8 * C₀ * r ^ 2 := by
        have := norm_add_le (cc' + cc + e') e
        have := norm_add_le (cc' + cc) e'
        have := norm_add_le cc' cc
        linarith
      have h4 : ‖cc' - cc‖ * ‖e' + e‖ ≤ r * |τ' - τ| * (8 * C₀ * r ^ 2) := by
        rw [hdc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : ‖e' - e‖ * ‖cc' + cc + e' + e‖ ≤
          2 * C₄ * r * (r * |τ' - τ|) * (4 * r + 8 * C₀ * r ^ 2) :=
        mul_le_mul hde' h3 (norm_nonneg _) (by positivity)
      have h6 : 2 * C₄ * r * (r * |τ' - τ|) * (8 * C₀ * r ^ 2) ≤
          2 * C₄ * r * (r * |τ' - τ|) * r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 8 * C₀ * r ^ 2 = (8 * C₀ * r) * r := by ring
        rw [this]; exact mul_le_of_le_one_left hr.le (by linarith)
      have e7 : r * |τ' - τ| * (8 * C₀ * r ^ 2) +
          2 * C₄ * r * (r * |τ' - τ|) * (4 * r + 8 * C₀ * r ^ 2) =
          (8 * C₀ + 8 * C₄) * r ^ 3 * |τ' - τ| +
            2 * C₄ * r * (r * |τ' - τ|) * (8 * C₀ * r ^ 2) := by ring
      have e8 : 2 * C₄ * r * (r * |τ' - τ|) * r = 2 * C₄ * r ^ 3 * |τ' - τ| := by ring
      have : 0 ≤ C₄ * r ^ 3 * |τ' - τ| := by positivity
      nlinarith
    have hD : ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2 =
        ((-(r ^ 2 * (τ' - τ) * (τ' + τ)) : ℝ) : ℂ) + ((2 * r ^ 2 * (τ' - τ) : ℝ) : ℂ) *
          Complex.I + G := by
      rw [hG, hq, hq']; push_cast; ring
    have hDre : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).re = -(r ^ 2 * (τ' - τ) * (τ' + τ)) +
        G.re := by
      rw [hD]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    have hDim : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im = 2 * r ^ 2 * (τ' - τ) + G.im := by
      rw [hD]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [hDre, hDim]
    exact cone_init hr (hτs.trans hsg) (hτs'.trans hsg) hCcr hM
      ((Complex.abs_re_le_norm G).trans hGb) ((Complex.abs_im_le_norm G).trans hGb)
  · -- injectivity
    intro hw
    have h1 : cc' - cc = -(e' - e) := by linear_combination hw
    have h2 : r * |τ' - τ| ≤ 2 * C₄ * r * (r * |τ' - τ|) := by
      calc r * |τ' - τ| = ‖e' - e‖ := by rw [← hdc, h1, norm_neg]
        _ ≤ _ := hde'
    have h3 : r * |τ' - τ| ≤ 0 := by
      have : 2 * C₄ * r * (r * |τ' - τ|) ≤ 1 / 4 * (r * |τ' - τ|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h4 : |τ' - τ| = 0 := le_antisymm
      (le_of_mul_le_mul_left (by linarith : r * |τ' - τ| ≤ r * 0) hr) hΔ0
    have := abs_eq_zero.1 h4
    linarith

set_option maxHeartbeats 4000000 in
/-- **Two radii on one transversal.** Points `w, w'` within `4 C₀ r'²` of `r ζ (1 + i τ)` and
`r' ζ (1 + i τ')` (`r ≤ r' ≤ 9r/8`, `|τ|, |τ'| ≤ sg ≤ 1/16`, `ξ ζ² = 1`), with errors
`2 C₄ r'`-Lipschitz along the transversal: then `w'` is close to `w`; if
`|r' τ' − r τ| > 3 (r' − r)`, the difference `ξw'² − ξw²` is in the cone `|Re| ≤ M |Im|` (its
leading part is `(r' − r)(r' + r) + O(sg r' |a|) + i 2 r' a`, `a = r' τ' − r τ`); and `w' = w`
forces `|r' τ' − r τ| ≤ 3 (r' − r)`. -/
@[tmio T, powerlib_foundation] private theorem transversal_pair {r r' τ τ' C₀ C₄ sg M : ℝ}
    {ζ ξ w w' : ℂ}
    (hr : 0 < r) (hrr : r ≤ r') (hr9 : 8 * r' ≤ 9 * r) (hτ : |τ| ≤ sg) (hτ' : |τ'| ≤ sg)
    (hC₀ : 0 ≤ C₀) (hC₄ : 0 ≤ C₄) (hsg : sg ≤ 1 / 16) (hM : 1 ≤ M) (hζ : ‖ζ‖ = 1)
    (hξ : ‖ξ‖ = 1) (hξζ : ξ * ζ ^ 2 = 1) (hsm : (128 * C₀ + 128 * C₄) * r' ≤ 1)
    (he : ‖w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r' ^ 2)
    (he' : ‖w' - (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r' ^ 2)
    (hde : ‖(w' - (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)) -
        (w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))‖ ≤
      2 * C₄ * r' * ‖(r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) -
        (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖) :
    ‖w' - w‖ ≤ ‖w‖ / 2 ∧
      (3 * (r' - r) < |r' * τ' - r * τ| →
        |(ξ * w' ^ 2 - ξ * w ^ 2).re| ≤ M * |(ξ * w' ^ 2 - ξ * w ^ 2).im|) ∧
      (w' = w → |r' * τ' - r * τ| ≤ 3 * (r' - r)) := by
  have hr' : 0 < r' := hr.trans_le hrr
  have hsg0 : 0 ≤ sg := (abs_nonneg τ).trans hτ
  set a := r' * τ' - r * τ with ha
  set b := r' - r with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hb9 : 9 * b ≤ r' := by rw [hb]; linarith
  have haτ : |a| ≤ 2 * sg * r' := by
    have h1 : |a| ≤ |r' * τ'| + |r * τ| := by rw [ha]; exact abs_sub _ _
    rw [abs_mul, abs_mul, abs_of_pos hr', abs_of_pos hr] at h1
    have h2 : r' * |τ'| ≤ r' * sg := mul_le_mul_of_nonneg_left hτ' hr'.le
    have h3 : r * |τ| ≤ r' * sg :=
      (mul_le_mul_of_nonneg_left hτ hr.le).trans (mul_le_mul_of_nonneg_right hrr hsg0)
    linarith
  -- the transversal points
  set cc := (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) with hcc
  set cc' := (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) with hcc'
  have hΔ : cc' - cc = ζ * ((b : ℂ) + (a : ℂ) * Complex.I) := by
    rw [hcc, hcc', ha, hb]; push_cast; ring
  have hΔn : ‖cc' - cc‖ = ‖(b : ℂ) + (a : ℂ) * Complex.I‖ := by
    rw [hΔ, norm_mul, hζ, one_mul]
  have hΔa : |a| ≤ ‖cc' - cc‖ := by
    rw [hΔn]
    have := Complex.abs_im_le_norm ((b : ℂ) + (a : ℂ) * Complex.I)
    simpa using this
  have hΔab : ‖cc' - cc‖ ≤ |a| + b := by
    rw [hΔn]
    have := norm_add_le (b : ℂ) ((a : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0] at this
    linarith
  have hnt : ∀ t : ℝ, |t| ≤ sg → 1 ≤ ‖1 + (t : ℂ) * Complex.I‖ ∧
      ‖1 + (t : ℂ) * Complex.I‖ ≤ 2 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have := Complex.abs_re_le_norm (1 + (t : ℂ) * Complex.I)
      simpa using this
    · have := norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
      rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        at this
      linarith
  have hncc : ∀ (ρ t : ℝ), 0 < ρ → ‖(ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)‖ =
      ρ * ‖1 + (t : ℂ) * Complex.I‖ := fun ρ t hρ => by
    rw [norm_mul, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one]
  obtain ⟨n1, n2⟩ := hnt τ hτ
  obtain ⟨n1', n2'⟩ := hnt τ' hτ'
  have hcc1 : r ≤ ‖cc‖ := by
    rw [hcc, hncc r τ hr]; have := mul_le_mul_of_nonneg_left n1 hr.le; linarith
  have hcc2 : ‖cc‖ ≤ 2 * r' := by
    rw [hcc, hncc r τ hr]; have := mul_le_mul_of_nonneg_left n2 hr.le; nlinarith
  have hcc2' : ‖cc'‖ ≤ 2 * r' := by
    rw [hcc', hncc r' τ' hr']; have := mul_le_mul_of_nonneg_left n2' hr'.le; linarith
  have hsq : ∀ (ρ t : ℝ), ξ * ((ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)) ^ 2 =
      ((ρ ^ 2 * (1 - t ^ 2) : ℝ) : ℂ) + ((2 * ρ ^ 2 * t : ℝ) : ℂ) * Complex.I := fun ρ t => by
    push_cast
    linear_combination ((ρ : ℂ) ^ 2 * (1 + (t : ℂ) * Complex.I) ^ 2) * hξζ +
      ((ρ : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq
  -- the errors
  obtain ⟨e, rfl⟩ : ∃ e, w = cc + e := ⟨w - cc, by ring⟩
  obtain ⟨e', rfl⟩ : ∃ e', w' = cc' + e' := ⟨w' - cc', by ring⟩
  rw [add_sub_cancel_left] at he he'
  rw [add_sub_cancel_left, add_sub_cancel_left] at hde
  have hsmall0 : 4 * C₀ * r' ^ 2 ≤ r' / 32 := by
    have : 4 * C₀ * r' ^ 2 = (128 * C₀ * r') * (r' / 32) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  have hC4r : 2 * C₄ * r' ≤ 1 / 64 := by nlinarith
  have hde' : ‖e' - e‖ ≤ 1 / 64 * ‖cc' - cc‖ :=
    hde.trans (mul_le_mul_of_nonneg_right hC4r (norm_nonneg _))
  refine ⟨?_, fun hab => ?_, fun hw => ?_⟩
  · -- closeness
    have e1 : cc' + e' - (cc + e) = (cc' - cc) + (e' - e) := by ring
    rw [e1]
    have h1 := norm_add_le (cc' - cc) (e' - e)
    have h2 : r - 4 * C₀ * r' ^ 2 ≤ ‖cc + e‖ := by
      have := norm_sub_norm_le cc (-e)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    have h3 : |a| + b ≤ r' / 8 + r' / 9 := by
      have : 2 * sg * r' ≤ r' / 8 := by nlinarith
      linarith
    have h4 : ‖cc' - cc‖ ≤ r' / 8 + r' / 9 := hΔab.trans h3
    have h5 : 8 * r' ≤ 9 * r := hr9
    have : 0 ≤ ‖cc' - cc‖ := norm_nonneg _
    nlinarith
  · -- the cone
    have hb3 : 3 * b < |a| := hab
    have hra : 0 ≤ r' * |a| := mul_nonneg hr'.le (abs_nonneg a)
    set G := (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2) - (ξ * cc' ^ 2 - ξ * cc ^ 2) with hG
    have hGe : G = ξ * ((cc' - cc) * (e' + e) + (e' - e) * (cc' + cc + e' + e)) := by
      rw [hG]; ring
    have hGb : ‖G‖ ≤ (8 * C₀ + 10 * C₄) * r' ^ 2 * ‖cc' - cc‖ := by
      rw [hGe, norm_mul, hξ, one_mul]
      have h1 := norm_add_le ((cc' - cc) * (e' + e)) ((e' - e) * (cc' + cc + e' + e))
      rw [norm_mul, norm_mul] at h1
      have h2 : ‖e' + e‖ ≤ 8 * C₀ * r' ^ 2 := (norm_add_le _ _).trans (by linarith)
      have h3 : ‖cc' + cc + e' + e‖ ≤ 5 * r' := by
        have := norm_add_le (cc' + cc + e') e
        have := norm_add_le (cc' + cc) e'
        have := norm_add_le cc' cc
        linarith
      have h4 : ‖cc' - cc‖ * ‖e' + e‖ ≤ ‖cc' - cc‖ * (8 * C₀ * r' ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      have h5 : ‖e' - e‖ * ‖cc' + cc + e' + e‖ ≤ 2 * C₄ * r' * ‖cc' - cc‖ * (5 * r') :=
        mul_le_mul hde h3 (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg (cc' - cc)]
    have hD : ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2 =
        ((r' ^ 2 * (1 - τ' ^ 2) - r ^ 2 * (1 - τ ^ 2) : ℝ) : ℂ) +
          ((2 * r' ^ 2 * τ' - 2 * r ^ 2 * τ : ℝ) : ℂ) * Complex.I + G := by
      rw [hG, hcc, hcc', hsq, hsq]; push_cast; ring
    have hDre : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).re =
        (r' ^ 2 * (1 - τ' ^ 2) - r ^ 2 * (1 - τ ^ 2)) + G.re := by
      rw [hD]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    have hDim : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im =
        (2 * r' ^ 2 * τ' - 2 * r ^ 2 * τ) + G.im := by
      rw [hD]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [hDre, hDim]
    -- real estimates
    have hre0 : r' ^ 2 * (1 - τ' ^ 2) - r ^ 2 * (1 - τ ^ 2) =
        b * (r' + r) - a * (r' * τ' + r * τ) := by
      rw [ha, hb]; ring
    have him0 : 2 * r' ^ 2 * τ' - 2 * r ^ 2 * τ = 2 * (r' * a + b * (r * τ)) := by
      rw [ha, hb]; ring
    have hGa : ‖G‖ ≤ 1 / 8 * r' * |a| := by
      have h1 : ‖cc' - cc‖ ≤ 4 / 3 * |a| := by linarith
      have h2 : (8 * C₀ + 10 * C₄) * r' ≤ 3 / 32 := by nlinarith
      calc ‖G‖ ≤ (8 * C₀ + 10 * C₄) * r' ^ 2 * ‖cc' - cc‖ := hGb
        _ ≤ (8 * C₀ + 10 * C₄) * r' ^ 2 * (4 / 3 * |a|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((8 * C₀ + 10 * C₄) * r') * (4 / 3 * r' * |a|) := by ring
        _ ≤ 3 / 32 * (4 / 3 * r' * |a|) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 1 / 8 * r' * |a| := by ring
    have hGre := (Complex.abs_re_le_norm G).trans hGa
    have hGim := (Complex.abs_im_le_norm G).trans hGa
    have hsum : |r' * τ' + r * τ| ≤ 2 * sg * r' := by
      have h1 := abs_add_le (r' * τ') (r * τ)
      rw [abs_mul, abs_mul, abs_of_pos hr', abs_of_pos hr] at h1
      have h2 : r' * |τ'| ≤ r' * sg := mul_le_mul_of_nonneg_left hτ' hr'.le
      have h3 : r * |τ| ≤ r' * sg :=
        (mul_le_mul_of_nonneg_left hτ hr.le).trans (mul_le_mul_of_nonneg_right hrr hsg0)
      linarith
    have hrτ : |r * τ| ≤ sg * r' := by
      rw [abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg τ]
    have hRe : |b * (r' + r) - a * (r' * τ' + r * τ) + G.re| ≤ 11 / 12 * r' * |a| := by
      have h1 := abs_add_le (b * (r' + r) - a * (r' * τ' + r * τ)) G.re
      have h2 := abs_sub (b * (r' + r)) (a * (r' * τ' + r * τ))
      rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos (by linarith : 0 < r' + r)] at h2
      have h3 : b * (r' + r) ≤ 2 / 3 * r' * |a| := by
        have h6 : b * (r' + r) ≤ b * (2 * r') := mul_le_mul_of_nonneg_left (by linarith) hb0
        have h7 : b * (2 * r') ≤ (|a| / 3) * (2 * r') :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h4 : |a| * |r' * τ' + r * τ| ≤ |a| * (2 * sg * r') :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg a)
      have h5 : |a| * (2 * sg * r') ≤ 1 / 8 * r' * |a| := by nlinarith [abs_nonneg a]
      linarith
    have hIm : 7 / 4 * r' * |a| ≤ |2 * (r' * a + b * (r * τ)) + G.im| := by
      have h1 := abs_add_le (2 * (r' * a + b * (r * τ)) + G.im) (-G.im)
      rw [abs_neg, add_neg_cancel_right] at h1
      have h2 := abs_add_le (2 * (r' * a)) (-(2 * (b * (r * τ))))
      rw [abs_neg, show 2 * (r' * a) + -(2 * (b * (r * τ))) = 2 * (r' * a) - 2 * (b * (r * τ))
        by ring] at h2
      have h3 : |2 * (r' * a + b * (r * τ))| ≥ 2 * (r' * |a|) - 2 * (b * |r * τ|) := by
        have := abs_sub_abs_le_abs_sub (2 * (r' * a)) (-(2 * (b * (r * τ))))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_two,
          abs_of_pos hr', abs_of_nonneg hb0] at this
        rw [show 2 * (r' * a + b * (r * τ)) = 2 * (r' * a) + 2 * (b * (r * τ)) by ring]
        linarith
      have h4 : b * |r * τ| ≤ 1 / 32 * r' * |a| := by
        have : b * |r * τ| ≤ b * (sg * r') := mul_le_mul_of_nonneg_left hrτ hb0
        have : b * (sg * r') ≤ (|a| / 3) * (r' / 16) := by
          apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
        linarith
      linarith
    rw [hre0, him0]
    calc _ ≤ 11 / 12 * r' * |a| := hRe
      _ ≤ 7 / 4 * r' * |a| := by linarith
      _ ≤ _ := hIm
      _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) hM
  · -- injectivity
    have h1 : cc' - cc = -(e' - e) := by linear_combination hw
    have h2 : ‖cc' - cc‖ ≤ 1 / 64 * ‖cc' - cc‖ := by
      calc ‖cc' - cc‖ = ‖e' - e‖ := by rw [h1, norm_neg]
        _ ≤ _ := hde'
    have h3 : ‖cc' - cc‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (cc' - cc)])
      (norm_nonneg _)
    have : |a| ≤ 0 := hΔa.trans h3.le
    linarith

set_option maxHeartbeats 4000000 in
/-- **Two radii on one transversal, to second order.** In the setting of `transversal_pair`
(`r ≤ r' ≤ 9r/8`, errors `4 C₀ r'²`, `2 C₄ r'`-Lipschitz), with `|r' τ' − r τ| ≤ 3 (r' − r)`
and the rate `|τ| ≤ C₅ r`: `Re ξw² ≥ r²/2`, `|Re D| + |Im D| ≤ 18 r' (r' − r)`
(`D = ξw'² − ξw²`), and if the transversal part of `D` is second order,
`|Im D| ≤ C Re ξw² (|Re D| + |Im D|)`, then `|τ' − τ| ≤ L (r' − r)` with
`L = 90 C + 3 C₅ + 40 C₀ + 50 C₄` (`Im D = 2 r' a + 2 b r τ + O(r'² b)`, `a = r' τ' − r τ`,
`b = r' − r`, so `|a| = O(r b)` and `r' (τ' − τ) = a − b τ`). -/
@[tmio T, powerlib_foundation] private theorem transversal_lin {r r' τ τ' C₀ C₄ C₅ C : ℝ}
    {ζ ξ w w' : ℂ}
    (hr : 0 < r) (hrr : r ≤ r') (hr9 : 8 * r' ≤ 9 * r) (hr1 : r' ≤ 1) (hτ : |τ| ≤ 1 / 16)
    (hτ' : |τ'| ≤ 1 / 16) (hτ5 : |τ| ≤ C₅ * r)
    (hC₀ : 0 ≤ C₀) (hC₄ : 0 ≤ C₄) (hC : 0 ≤ C) (hζ : ‖ζ‖ = 1)
    (hξ : ‖ξ‖ = 1) (hξζ : ξ * ζ ^ 2 = 1) (hsm : (128 * C₀ + 128 * C₄) * r' ≤ 1)
    (he : ‖w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r' ^ 2)
    (he' : ‖w' - (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)‖ ≤ 4 * C₀ * r' ^ 2)
    (hde : ‖(w' - (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)) -
        (w - (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))‖ ≤
      2 * C₄ * r' * ‖(r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) -
        (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)‖)
    (hab : |r' * τ' - r * τ| ≤ 3 * (r' - r)) :
    r ^ 2 / 2 ≤ (ξ * w ^ 2).re ∧
      |(ξ * w' ^ 2 - ξ * w ^ 2).re| + |(ξ * w' ^ 2 - ξ * w ^ 2).im| ≤ 18 * r' * (r' - r) ∧
      (|(ξ * w' ^ 2 - ξ * w ^ 2).im| ≤ C * (ξ * w ^ 2).re *
          (|(ξ * w' ^ 2 - ξ * w ^ 2).re| + |(ξ * w' ^ 2 - ξ * w ^ 2).im|) →
        |τ' - τ| ≤ (90 * C + 3 * C₅ + 40 * C₀ + 50 * C₄) * (r' - r)) := by
  have hr' : 0 < r' := hr.trans_le hrr
  set a := r' * τ' - r * τ with ha
  set b := r' - r with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  -- the transversal points
  set cc := (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) with hcc
  set cc' := (r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I) with hcc'
  have hΔ : cc' - cc = ζ * ((b : ℂ) + (a : ℂ) * Complex.I) := by
    rw [hcc, hcc', ha, hb]; push_cast; ring
  have hΔn : ‖cc' - cc‖ = ‖(b : ℂ) + (a : ℂ) * Complex.I‖ := by
    rw [hΔ, norm_mul, hζ, one_mul]
  have hΔab : ‖cc' - cc‖ ≤ |a| + b := by
    rw [hΔn]
    have := norm_add_le (b : ℂ) ((a : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0] at this
    linarith
  have hΔ4 : ‖cc' - cc‖ ≤ 4 * b := by linarith
  have hnt : ∀ t : ℝ, |t| ≤ 1 / 16 → ‖1 + (t : ℂ) * Complex.I‖ ≤ 2 := by
    intro t ht
    have := norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at this
    linarith
  have hncc : ∀ (ρ t : ℝ), 0 < ρ → ‖(ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)‖ =
      ρ * ‖1 + (t : ℂ) * Complex.I‖ := fun ρ t hρ => by
    rw [norm_mul, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one]
  have hcc2 : ‖cc‖ ≤ 2 * r' := by
    rw [hcc, hncc r τ hr]
    have := mul_le_mul_of_nonneg_left (hnt τ hτ) hr.le
    linarith
  have hcc2' : ‖cc'‖ ≤ 2 * r' := by
    rw [hcc', hncc r' τ' hr']
    have := mul_le_mul_of_nonneg_left (hnt τ' hτ') hr'.le
    linarith
  have hsq : ∀ (ρ t : ℝ), ξ * ((ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)) ^ 2 =
      ((ρ ^ 2 * (1 - t ^ 2) : ℝ) : ℂ) + ((2 * ρ ^ 2 * t : ℝ) : ℂ) * Complex.I := fun ρ t => by
    push_cast
    linear_combination ((ρ : ℂ) ^ 2 * (1 + (t : ℂ) * Complex.I) ^ 2) * hξζ +
      ((ρ : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq
  -- the errors
  obtain ⟨e, rfl⟩ : ∃ e, w = cc + e := ⟨w - cc, by ring⟩
  obtain ⟨e', rfl⟩ : ∃ e', w' = cc' + e' := ⟨w' - cc', by ring⟩
  rw [add_sub_cancel_left] at he he'
  rw [add_sub_cancel_left, add_sub_cancel_left] at hde
  have hC0r : 128 * C₀ * r' ≤ 1 := by
    have : 0 ≤ 128 * C₄ * r' := by positivity
    have e : (128 * C₀ + 128 * C₄) * r' = 128 * C₀ * r' + 128 * C₄ * r' := by ring
    linarith
  have hC4r : 128 * C₄ * r' ≤ 1 := by
    have : 0 ≤ 128 * C₀ * r' := by positivity
    have e : (128 * C₀ + 128 * C₄) * r' = 128 * C₀ * r' + 128 * C₄ * r' := by ring
    linarith
  have hsmall0 : 4 * C₀ * r' ^ 2 ≤ r' / 32 := by
    have e : 4 * C₀ * r' ^ 2 = (128 * C₀ * r') * (r' / 32) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) hC0r
  -- `G = D − ξ (cc'² − cc²)`
  set G := (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2) - (ξ * cc' ^ 2 - ξ * cc ^ 2) with hG
  have hGe : G = ξ * ((cc' - cc) * (e' + e) + (e' - e) * (cc' + cc + e' + e)) := by
    rw [hG]; ring
  have hGb : ‖G‖ ≤ (8 * C₀ + 10 * C₄) * r' ^ 2 * ‖cc' - cc‖ := by
    rw [hGe, norm_mul, hξ, one_mul]
    have h1 := norm_add_le ((cc' - cc) * (e' + e)) ((e' - e) * (cc' + cc + e' + e))
    rw [norm_mul, norm_mul] at h1
    have h2 : ‖e' + e‖ ≤ 8 * C₀ * r' ^ 2 := (norm_add_le _ _).trans (by linarith)
    have h3 : ‖cc' + cc + e' + e‖ ≤ 5 * r' := by
      have := norm_add_le (cc' + cc + e') e
      have := norm_add_le (cc' + cc) e'
      have := norm_add_le cc' cc
      linarith
    have h4 : ‖cc' - cc‖ * ‖e' + e‖ ≤ ‖cc' - cc‖ * (8 * C₀ * r' ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h5 : ‖e' - e‖ * ‖cc' + cc + e' + e‖ ≤ 2 * C₄ * r' * ‖cc' - cc‖ * (5 * r') :=
      mul_le_mul hde h3 (norm_nonneg _) (by positivity)
    have e6 : (8 * C₀ + 10 * C₄) * r' ^ 2 * ‖cc' - cc‖ =
        ‖cc' - cc‖ * (8 * C₀ * r' ^ 2) + 2 * C₄ * r' * ‖cc' - cc‖ * (5 * r') := by ring
    linarith
  have hG4 : ‖G‖ ≤ (32 * C₀ + 40 * C₄) * r' ^ 2 * b := by
    have := mul_le_mul_of_nonneg_left hΔ4 (by positivity : (0 : ℝ) ≤ (8 * C₀ + 10 * C₄) * r' ^ 2)
    have e : (8 * C₀ + 10 * C₄) * r' ^ 2 * (4 * b) = (32 * C₀ + 40 * C₄) * r' ^ 2 * b := by ring
    linarith
  have hD : ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2 =
      ((r' ^ 2 * (1 - τ' ^ 2) - r ^ 2 * (1 - τ ^ 2) : ℝ) : ℂ) +
        ((2 * r' ^ 2 * τ' - 2 * r ^ 2 * τ : ℝ) : ℂ) * Complex.I + G := by
    rw [hG, hcc, hcc', hsq, hsq]; push_cast; ring
  have hDre : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).re =
      (b * (r' + r) - a * (r' * τ' + r * τ)) + G.re := by
    rw [hD]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    rw [ha, hb]; ring
  have hDim : (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im =
      2 * (r' * a + b * (r * τ)) + G.im := by
    rw [hD]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    rw [ha, hb]; ring
  have hGre := Complex.abs_re_le_norm G
  have hGim := Complex.abs_im_le_norm G
  have hab' : |a| ≤ 3 * b := hab
  -- `Re ξ w² ≥ r²/2`
  have hx : r ^ 2 / 2 ≤ (ξ * (cc + e) ^ 2).re := by
    have e1 : ξ * (cc + e) ^ 2 = ξ * cc ^ 2 + ξ * (2 * cc * e + e ^ 2) := by ring
    have hre : (ξ * cc ^ 2).re = r ^ 2 * (1 - τ ^ 2) := by
      rw [hcc, hsq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, mul_one, add_zero]
    rw [e1, Complex.add_re, hre]
    have h1 := Complex.abs_re_le_norm (ξ * (2 * cc * e + e ^ 2))
    have h2 : ‖ξ * (2 * cc * e + e ^ 2)‖ ≤ 2 * (2 * r') * (r' / 32) + (r' / 32) ^ 2 := by
      rw [norm_mul, hξ, one_mul]
      have := norm_add_le (2 * cc * e) (e ^ 2)
      rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
      have k1 : ‖e‖ ≤ r' / 32 := he.trans hsmall0
      have k2 : 2 * ‖cc‖ * ‖e‖ ≤ 2 * (2 * r') * (r' / 32) :=
        mul_le_mul (by linarith) k1 (norm_nonneg _) (by positivity)
      have k3 : ‖e‖ ^ 2 ≤ (r' / 32) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k1 2
      linarith
    have h3 : τ ^ 2 ≤ 1 / 256 := by
      have := pow_le_pow_left₀ (abs_nonneg τ) hτ 2
      rw [sq_abs] at this; linarith
    have h4 : r ^ 2 * τ ^ 2 ≤ r ^ 2 * (1 / 256) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : r' ^ 2 ≤ 81 / 64 * r ^ 2 := by
      have k1 : 8 * r' ≤ 9 * r := hr9
      have k2 : (8 * r') ^ 2 ≤ (9 * r) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      have eq1 : (8 * r') ^ 2 = 64 * r' ^ 2 := by ring
      have eq2 : (9 * r) ^ 2 = 81 * r ^ 2 := by ring
      linarith
    have h6 := neg_abs_le (ξ * (2 * cc * e + e ^ 2)).re
    have eq3 : 2 * (2 * r') * (r' / 32) + (r' / 32) ^ 2 = 129 / 1024 * r' ^ 2 := by ring
    have eq4 : r ^ 2 * (1 - τ ^ 2) = r ^ 2 - r ^ 2 * τ ^ 2 := by ring
    have h7 : 0 ≤ r ^ 2 := by positivity
    linarith
  -- `x ≤ 5 r'²`
  have hxu : (ξ * (cc + e) ^ 2).re ≤ 5 * r' ^ 2 := by
    have h1 := Complex.re_le_norm (ξ * (cc + e) ^ 2)
    rw [norm_mul, hξ, one_mul, norm_pow] at h1
    have h2 : ‖cc + e‖ ≤ 2 * r' + r' / 32 := (norm_add_le _ _).trans (by linarith)
    have h3 : ‖cc + e‖ ^ 2 ≤ (2 * r' + r' / 32) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  -- `|Re D| + |Im D| ≤ 18 r' b`
  have hG9 : ‖G‖ ≤ r' * b := by
    have h1 : (32 * C₀ + 40 * C₄) * r' ≤ 1 := by nlinarith
    have h2 : (32 * C₀ + 40 * C₄) * r' ^ 2 * b = ((32 * C₀ + 40 * C₄) * r') * (r' * b) := by
      ring
    have h3 : ((32 * C₀ + 40 * C₄) * r') * (r' * b) ≤ 1 * (r' * b) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hT : |r' * τ' + r * τ| ≤ r' / 8 := by
    have := abs_add_le (r' * τ') (r * τ)
    rw [abs_mul, abs_mul, abs_of_pos hr', abs_of_pos hr] at this
    have k1 : r' * |τ'| ≤ r' * (1 / 16) := mul_le_mul_of_nonneg_left hτ' hr'.le
    have k2 : r * |τ| ≤ r' * (1 / 16) :=
      (mul_le_mul_of_nonneg_left hτ hr.le).trans (mul_le_mul_of_nonneg_right hrr (by norm_num))
    linarith
  have hsum : |(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).re| +
      |(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im| ≤ 18 * r' * b := by
    rw [hDre, hDim]
    have hrb : 0 ≤ r' * b := by positivity
    have k1 := abs_add_le (b * (r' + r) - a * (r' * τ' + r * τ)) G.re
    have k2 := abs_sub (b * (r' + r)) (a * (r' * τ' + r * τ))
    have k3 := abs_add_le (2 * (r' * a + b * (r * τ))) G.im
    have k4 := abs_add_le (r' * a) (b * (r * τ))
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos (by linarith : (0 : ℝ) < r' + r)] at k2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at k3
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr', abs_of_nonneg hb0, abs_of_pos hr] at k4
    have m1 : b * (r' + r) ≤ b * (2 * r') := mul_le_mul_of_nonneg_left (by linarith) hb0
    have m2 : |a| * |r' * τ' + r * τ| ≤ (3 * b) * (r' / 8) :=
      mul_le_mul hab' hT (abs_nonneg _) (by positivity)
    have m3 : r' * |a| ≤ r' * (3 * b) := mul_le_mul_of_nonneg_left hab' hr'.le
    have m4 : b * (r * |τ|) ≤ b * (r' * (1 / 16)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hτ hr.le).trans
        (mul_le_mul_of_nonneg_right hrr (by norm_num))) hb0
    linarith
  refine ⟨hx, (hsum.trans_eq (by rw [hb])), fun hlin => ?_⟩
  -- the second-order bound
  set x := (ξ * (cc + e) ^ 2).re with hxdef
  have hIm : |(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im| ≤ 90 * C * r' ^ 2 * b := by
    refine hlin.trans ?_
    have k1 : C * x * (|(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).re| +
        |(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im|) ≤ C * (5 * r' ^ 2) * (18 * r' * b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hxu hC) hsum (by positivity) (by positivity)
    have k2 : C * (5 * r' ^ 2) * (18 * r' * b) ≤ C * (5 * r' ^ 2) * (18 * 1 * b) := by gcongr
    linarith
  have hC₅ : 0 ≤ C₅ := by
    by_contra hc; push Not at hc
    have : C₅ * r < 0 := mul_neg_of_neg_of_pos hc hr
    linarith [abs_nonneg τ]
  have hkey : 2 * r' * |a| ≤ (90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' ^ 2 * b := by
    have k1 := hDim
    have k2 : |2 * (r' * a)| ≤ |(ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im| +
        |2 * (b * (r * τ))| + |G.im| := by
      have eq1 : 2 * (r' * a) = (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im -
          2 * (b * (r * τ)) - G.im := by rw [k1]; ring
      rw [eq1]
      have := abs_sub ((ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im - 2 * (b * (r * τ))) G.im
      have := abs_sub (ξ * (cc' + e') ^ 2 - ξ * (cc + e) ^ 2).im (2 * (b * (r * τ)))
      linarith
    have q1 : |2 * (r' * a)| = 2 * r' * |a| := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hr']; ring
    have q2 : |2 * (b * (r * τ))| = 2 * b * (r * |τ|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hb0, abs_of_pos hr]; ring
    rw [q1, q2] at k2
    have k3 : b * (r * |τ|) ≤ C₅ * r' ^ 2 * b := by
      have : r * |τ| ≤ r' * (C₅ * r') :=
        mul_le_mul hrr (hτ5.trans (mul_le_mul_of_nonneg_left hrr hC₅)) (abs_nonneg _) hr'.le
      have eq2 : C₅ * r' ^ 2 * b = b * (r' * (C₅ * r')) := by ring
      rw [eq2]; exact mul_le_mul_of_nonneg_left this hb0
    linarith
  -- `r' |τ' − τ| = |a − b τ|`
  have hdiff : r' * |τ' - τ| ≤ |a| + b * |τ| := by
    have e : r' * (τ' - τ) = a - b * τ := by rw [ha, hb]; ring
    have := abs_sub a (b * τ)
    rw [← e, abs_mul, abs_of_pos hr', abs_mul, abs_of_nonneg hb0] at this
    exact this
  have ha2 : |a| ≤ (90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' * b / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : (90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' ^ 2 * b =
        r' * ((90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' * b) := by ring
    rw [e] at hkey
    have := le_of_mul_le_mul_left (by linarith : r' * (2 * |a|) ≤
      r' * ((90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' * b)) hr'
    linarith
  have hbτ : b * |τ| ≤ C₅ * r' * b := by
    have := mul_le_mul_of_nonneg_left (hτ5.trans (mul_le_mul_of_nonneg_left hrr hC₅)) hb0
    linarith
  have hfin : r' * |τ' - τ| ≤ r' * ((90 * C + 3 * C₅ + 40 * C₀ + 50 * C₄) * b) := by
    have h1 : (90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' * b / 2 + C₅ * r' * b ≤
        r' * ((90 * C + 3 * C₅ + 40 * C₀ + 50 * C₄) * b) := by
      have : 0 ≤ r' * b := by positivity
      have e1 : (90 * C + 2 * C₅ + 32 * C₀ + 40 * C₄) * r' * b / 2 + C₅ * r' * b =
          (45 * C + 2 * C₅ + 16 * C₀ + 20 * C₄) * (r' * b) := by ring
      have e2 : r' * ((90 * C + 3 * C₅ + 40 * C₀ + 50 * C₄) * b) =
          (90 * C + 3 * C₅ + 40 * C₀ + 50 * C₄) * (r' * b) := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right _ this
      linarith
    linarith
  exact le_of_mul_le_mul_left hfin hr'

set_option maxHeartbeats 4000000 in
/-- **`𝓕` across nearby radii of a fast half-ray: the two-radius bounds.** Under the hypotheses
of `StrongResonanceBoundary.resonance14_boundary_dichotomy` with `Λ > 0`, and with constants on a
ball `‖x‖ < ρ` for the value bounds (`‖U x − cplx x‖ ≤ K₀ ‖x‖²`, `‖R x‖ ≤ K₁ ‖x‖⁶`,
`R = U ∘ F − nf14 ∘ U`) and two Lipschitz bounds of order one beyond them
(`‖R x' − R x‖ ≤ K₃ max(‖x‖, ‖x'‖)⁵ ‖U x' − U x‖`,
`‖(U − cplx) x' − (U − cplx) x‖ ≤ K₄ max(‖x‖, ‖x'‖) ‖x' − x‖`), there are `r₁, c₀ > 0` such
that for every fast half-ray `ℝ₊ ζ` (`η ζ⁴ = 1`), all radii `0 < r ≤ r' ≤ 9r/8`,
`r' < r₁`, and `τ, τ' ∈ [−1, 1]` with `ofCplx (r ζ (1 + i τ))` and `ofCplx (r' ζ (1 + i τ'))`
in `𝓕`:
* `|r' τ' − r τ| ≤ 3 (r' − r)` (otherwise the two starts are in the cone of `pair_unique`,
  `transversal_pair`, so they coincide, which forces the bound); for `r = r'`: at most one `τ`
  per segment;
* if moreover `r' ≤ (1 + c₀) r` and `|τ| ≤ C₅ r`, then
  `|τ' − τ| ≤ (90 C + 3 C₅ + 40 |K₀| + 50 |K₄|) (r' − r)` with the explicit
  `90 C = 11610 (20 S + 4 K + 2 (6 ‖c‖ + 5 S + K)²) / |Re(μ̄ c)|`, `S = ‖c₂‖ + ‖e₁‖ + ‖e₀‖`,
  `K = 64 |K₁| + 32 |K₃|`: the two starts are close with `|Re D| + |Im D| ≤ β Re z`
  (`transversal_pair`, `transversal_lin`), so `|Im D| ≤ C Re z |D|` (`pair_lin`, with the
  remainder constant `K` of the rotating frame), and this bounds
  `r' (τ' − τ) = (r' τ' − r τ) − (r' − r) τ` by
  `O(r (r' − r))` (`transversal_lin`).
One rotating-frame setup serves both bounds. -/
@[tmio T, powerlib_foundation] private theorem transversal_unique {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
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
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K₄ * max ‖x‖ ‖x'‖ * ‖x' - x‖) :
    ∃ r₁ > 0, ∃ c₀ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 →
      ∀ r r' : ℝ, 0 < r → r ≤ r' → 8 * r' ≤ 9 * r → r' < r₁ →
      ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ' ∈ Set.Icc (-1 : ℝ) 1,
      (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
        lam * quartic (-c / d) (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) →
      (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
          (U (F^[j] (Map.ofCplx ((r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I))))) ≤
        lam * quartic (-c / d)
          (U (F^[j] (Map.ofCplx ((r' : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)))))) →
      |r' * τ' - r * τ| ≤ 3 * (r' - r) ∧ (r' ≤ (1 + c₀) * r → ∀ C₅ : ℝ, |τ| ≤ C₅ * r →
        |τ' - τ| ≤ (11610 * (20 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + 4 * (64 * |K₁| + 32 * |K₃|) +
          2 * (6 * ‖c‖ + 5 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + (64 * |K₁| + 32 * |K₃|)) ^ 2) /
            -(conj μ * c).re +
          3 * C₅ + 40 * |K₀| + 50 * |K₄|) * (r' - r)) := by
  -- the rotating frame (as in `resonance14_boundary`)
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
  set r₀ := min (ρ / 2) (1 / (2 * C₀ + 2)) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  set K := 64 * |K₁| with hK
  have hloc : ∀ x : ℝ², ‖x‖ < r₀ → (‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖) ∧
      ‖U x - Map.cplx x‖ ≤ C₀ * ‖x‖ ^ 2 ∧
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
    refine ⟨hcomp, h1', ?_⟩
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
  obtain ⟨r₁, hr₁, s₀, hs₀, M, hM, huniq⟩ :=
    pair_unique (A := A) (κ := κ) (p := p) (q := q) (s := s) hl hk hKK0
  obtain ⟨r₁l, hr₁l, s₀l, hs₀l, β, hβ, Cl, hCl, hCle, hlin⟩ :=
    pair_lin (A := A) (κ := κ) (p := p) (q := q) (s := s) hl hk hKK0
  have hnμ : ∀ w : ℂ, ‖conj μ * w‖ = ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_conj, hμ, one_mul]
  have hpn : ‖p‖ = ‖c₂‖ := hnμ c₂
  have hqn : ‖q‖ = ‖e₁‖ := hnμ e₁
  have hsn : ‖s‖ = ‖e₀‖ := hnμ e₀
  have hAn : ‖A‖ = ‖c‖ := hnμ c
  rw [hpn, hqn, hsn, hAn] at hCle
  set CE := 20 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + 4 * KK +
    2 * (6 * ‖c‖ + 5 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + KK) ^ 2 with hCE
  have h90 : 11610 * CE / -A.re = 90 * Cl := by rw [hCle]; ring
  set sg := min (min s₀ s₀l) (1 / 16) with hsg
  have hsg0 : 0 < sg := lt_min (lt_min hs₀ hs₀l) (by norm_num)
  have hsg1 : sg ≤ 1 / 16 := min_le_right _ _
  set lam := sg ^ 2 / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 2 := by
    have : sg ^ 2 ≤ 1 := by nlinarith
    rw [hlam]; linarith
  obtain ⟨-, ⟨δ₂, hδ₂, a₂, ha₂, _b₂, hpart2⟩, hpart3, -⟩ :=
    resonance14_boundary_dichotomy hμ h4 hUx hD hFx hl hdc hΛ
  obtain ⟨δ₃, hδ₃, hfast⟩ := hpart3 lam hlam0
  have hLAS := ((resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ).1
  set εb := min (min r₀ ρ) (min ρ (min r₁ r₁l / 2)) with hεb
  have hεb0 : 0 < εb := lt_min (lt_min hr₀0 hρ) (lt_min hρ (by positivity))
  obtain ⟨δL, hδL, hstay⟩ := hLAS.1 εb hεb0
  set Cc := 16 * C₄ + 8 * C₀ with hCc
  set ru := min (min (min δL δ₂) (min δ₃ r₀)) (min (min ρ (sg / (48 * C₀ + 1)))
    (min (1 / (2 * Cc + 1)) (1 / (4 * C₄ + 1)))) / 2 with hru
  have hru0 : 0 < ru := by
    refine div_pos (lt_min (lt_min (lt_min hδL hδ₂) (lt_min hδ₃ hr₀0)) (lt_min (lt_min hρ
      (by positivity)) (lt_min (by positivity) (by positivity)))) (by norm_num)
  set ru' := min ru (min (1 / (128 * C₀ + 128 * C₄ + 1)) 1) with hru'
  set c₀ := min (1 / 8) (β / 41) with hc₀
  refine ⟨ru', lt_min hru0 (lt_min (by positivity) one_pos), c₀,
    lt_min (by norm_num) (by positivity),
    fun ζ hζ rs r hrs hsr h98 hru'r τ hτ τ' hτ' hFτ hFτ' => ?_⟩
  have hr : 0 < r := hrs.trans_le hsr
  have hrr : r < ru := hru'r.trans_le (min_le_left _ _)
  have hr1 : r ≤ 1 := hru'r.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm : (128 * C₀ + 128 * C₄) * r ≤ 1 := by
    have h := hru'r.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    have e : r * (128 * C₀ + 128 * C₄ + 1) = (128 * C₀ + 128 * C₄) * r + r := by ring
    linarith
  have hm2 : 0 < min (min (min δL δ₂) (min δ₃ r₀)) (min (min ρ (sg / (48 * C₀ + 1)))
      (min (1 / (2 * Cc + 1)) (1 / (4 * C₄ + 1)))) := by
    have := hru0; rw [hru] at this; linarith
  have h2r : 2 * r < min (min (min δL δ₂) (min δ₃ r₀)) (min (min ρ (sg / (48 * C₀ + 1)))
      (min (1 / (2 * Cc + 1)) (1 / (4 * C₄ + 1)))) := by
    have := hrr; rw [hru] at this; linarith
  have hrL : 2 * r < δL := h2r.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hr2 : 2 * r < δ₂ := h2r.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hr3 : 2 * r < δ₃ := h2r.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hr4 : 2 * r < ρ := h2r.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hr5 : 2 * r ≤ sg / (48 * C₀ + 1) := h2r.le.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hr6 : 2 * r ≤ 1 / (2 * Cc + 1) := h2r.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr7 : 2 * r ≤ 1 / (4 * C₄ + 1) := h2r.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- the half-ray and the coordinate `ξ`
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ξ := (ζ ^ 2)⁻¹ with hξdef
  have hξ : ‖ξ‖ = 1 := by rw [hξdef, norm_inv, norm_pow, hζn, one_pow, inv_one]
  have hξζ : ξ * ζ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hζ0)
  have hξη : ξ ^ 2 = η := by
    have : η = (ζ ^ 4)⁻¹ := eq_inv_of_mul_eq_one_left hζ
    rw [this, hξdef, ← inv_pow, ← pow_mul, inv_pow]
  have hAξ : A * ξ ^ 2 = -(conj A * κ) := by rw [hξη]; exact hAη
  -- the orbits in the rotating frame
  have hcμn : ∀ n : ℕ, ‖conj μ ^ n‖ = 1 := fun n => by
    rw [norm_pow, Complex.norm_conj, hμ, one_pow]
  have hrec : ∀ (y : ℝ²) (n : ℕ), conj μ ^ (n + 1) * U (F^[n + 1] y) =
      conj μ ^ n * U (F^[n] y) + cub A κ (conj μ ^ n * U (F^[n] y)) +
        quint p q s (conj μ ^ n * U (F^[n] y)) +
        conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))) := by
    intro y n
    have hU : U (F^[n] y) = μ ^ n * (conj μ ^ n * U (F^[n] y)) := by
      rw [← mul_assoc, ← mul_pow, hμc, one_pow, one_mul]
    rw [Function.iterate_succ_apply', ← nf14_frame hμ h4 hnf n, ← hU]
    ring
  have horb : ∀ y : ℝ², ‖y‖ < δL → ∀ n, ‖F^[n] y‖ < εb := fun y hy n => by
    have := hstay y (by rwa [sub_zero]) n; rwa [sub_zero] at this
  have hball' : ∀ y : ℝ², ‖y‖ < δL → ∀ n, ‖F^[n] y‖ < r₀ ∧ ‖F^[n] y‖ < ρ ∧
      2 * ‖F^[n] y‖ ≤ min r₁ r₁l := fun y hy n => by
    have h := horb y hy n
    refine ⟨h.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    have := h.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  -- the sector, read on the rotating frame
  have hsec : ∀ y : ℝ², ‖y‖ < δ₃ → (∀ lam' > 0, ∀ᶠ j : ℕ in atTop,
      quartic η (U (F^[j] y)) ≤ lam' * quartic κ (U (F^[j] y))) →
      ∀ n, |(ξ * (conj μ ^ n * U (F^[n] y)) ^ 2).im| ≤
        sg * |(ξ * (conj μ ^ n * U (F^[n] y)) ^ 2).re| := by
    intro y hy hF n
    have hq := (hfast y hy).1 hF n
    rw [← quartic_conj_pow hμ h4 n η, ← quartic_conj_pow hμ h4 n κ] at hq
    have h := im_sq_le_of_quartic hξ hξη hκn hlam1 hlam0.le hq
    set z := ξ * (conj μ ^ n * U (F^[n] y)) ^ 2
    have h2 : |z.im| ^ 2 ≤ (sg * |z.re|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs]
      calc z.im ^ 2 ≤ 2 * lam * z.re ^ 2 := h
        _ = sg ^ 2 * z.re ^ 2 := by rw [hlam]; ring
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h2
  have hr0' : 2 * r < r₀ := h2r.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  -- the orbit data, uniformly in the start
  have hU0 : ∀ z : ℝ², conj μ ^ 0 * U (F^[0] z) = U z := fun z => by simp
  have hvn : ∀ (z : ℝ²) (n : ℕ), ‖conj μ ^ n * U (F^[n] z)‖ = ‖U (F^[n] z)‖ := fun z n => by
    rw [norm_mul, hcμn, one_mul]
  have hyL : ∀ z : ℝ², ‖z‖ ≤ 2 * r → ‖z‖ < δL := fun z hz => hz.trans_lt hrL
  have hvr : ∀ z : ℝ², ‖z‖ ≤ 2 * r → ∀ n, ‖conj μ ^ n * U (F^[n] z)‖ ≤ min r₁ r₁l := by
    intro z hz n
    obtain ⟨h1, -, h3⟩ := hball' z (hyL z hz) n
    rw [hvn]
    linarith [(hloc _ h1).1.2]
  have hRb : ∀ z : ℝ², ‖z‖ ≤ 2 * r → ∀ n, ‖conj μ ^ (n + 1) * (U (F (F^[n] z)) -
      nf14 μ c d c₂ e₁ e₀ (U (F^[n] z)))‖ ≤ KK * ‖conj μ ^ n * U (F^[n] z)‖ ^ 6 := by
    intro z hz n
    obtain ⟨h1, -, -⟩ := hball' z (hyL z hz) n
    rw [norm_mul, hcμn, one_mul, hvn]
    have h2 := (hloc _ h1).2.2
    have h3 : K * ‖U (F^[n] z)‖ ^ 6 ≤ KK * ‖U (F^[n] z)‖ ^ 6 :=
      mul_le_mul_of_nonneg_right (by rw [hKK]; linarith [abs_nonneg K₃]) (by positivity)
    linarith
  have hlowb : ∀ z : ℝ², ‖z‖ ≤ 2 * r → z ≠ 0 → ∃ b > 0, ∀ᶠ n : ℕ in atTop,
      b ≤ n * ‖conj μ ^ n * U (F^[n] z)‖ ^ 2 := by
    intro z hz hz0
    refine ⟨a₂ / 4, by positivity, ?_⟩
    filter_upwards [(hpart2 z (hz.trans_lt hr2)).2.2.1 hz0] with n hn
    obtain ⟨h1, -, -⟩ := hball' z (hyL z hz) n
    rw [hvn]
    have h2 := (hloc _ h1).1.1
    have h3 : ‖F^[n] z‖ ^ 2 ≤ 4 * ‖U (F^[n] z)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      have e : (‖F^[n] z‖ / 2) ^ 2 = ‖F^[n] z‖ ^ 2 / 4 := by ring
      linarith
    have h4 : (n : ℝ) * ‖F^[n] z‖ ^ 2 ≤ n * (4 * ‖U (F^[n] z)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    have e : (n : ℝ) * (4 * ‖U (F^[n] z)‖ ^ 2) = 4 * (n * ‖U (F^[n] z)‖ ^ 2) := by ring
    linarith
  have hRRb : ∀ z z' : ℝ², ‖z‖ ≤ 2 * r → ‖z'‖ ≤ 2 * r → ∀ n,
      ‖conj μ ^ (n + 1) * (U (F (F^[n] z')) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] z'))) -
        conj μ ^ (n + 1) * (U (F (F^[n] z)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] z)))‖ ≤
      KK * max ‖conj μ ^ n * U (F^[n] z)‖ ‖conj μ ^ n * U (F^[n] z')‖ ^ 5 *
        ‖conj μ ^ n * U (F^[n] z') - conj μ ^ n * U (F^[n] z)‖ := by
    intro z z' hz hz' n
    obtain ⟨h1, h1', -⟩ := hball' z (hyL z hz) n
    obtain ⟨h2, h2', -⟩ := hball' z' (hyL z' hz') n
    simp only [← mul_sub, norm_mul, hcμn, one_mul]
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
  have hsecs : ∀ z : ℝ², ‖z‖ ≤ 2 * r → (∀ lam' > 0, ∀ᶠ j : ℕ in atTop,
      quartic η (U (F^[j] z)) ≤ lam' * quartic κ (U (F^[j] z))) →
      ∀ n, |(ξ * (conj μ ^ n * U (F^[n] z)) ^ 2).im| ≤
        s₀ * |(ξ * (conj μ ^ n * U (F^[n] z)) ^ 2).re| := fun z hz hF n =>
    (hsec z (hz.trans_lt hr3) hF n).trans
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (abs_nonneg _))
  have hsecs' : ∀ z : ℝ², ‖z‖ ≤ 2 * r → (∀ lam' > 0, ∀ᶠ j : ℕ in atTop,
      quartic η (U (F^[j] z)) ≤ lam' * quartic κ (U (F^[j] z))) →
      ∀ n, |(ξ * (conj μ ^ n * U (F^[n] z)) ^ 2).im| ≤
        s₀l * |(ξ * (conj μ ^ n * U (F^[n] z)) ^ 2).re| := fun z hz hF n =>
    (hsec z (hz.trans_lt hr3) hF n).trans
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (abs_nonneg _))
  have heb : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r → ∀ z : ℝ², ‖z‖ ≤ 2 * ρ →
      ‖U z - Map.cplx z‖ ≤ 4 * C₀ * ρ ^ 2 := fun ρ hρ hρr z hz => by
    have h1 := (hloc z ((hz.trans (by linarith)).trans_lt hr0')).2.1
    have h2 : ‖z‖ ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    calc _ ≤ C₀ * ‖z‖ ^ 2 := h1
      _ ≤ C₀ * (2 * ρ) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * C₀ * ρ ^ 2 := by ring
  -- the two transversal starts
  have hτa : |τ| ≤ 1 := abs_le.2 ⟨hτ.1, hτ.2⟩
  have hτa' : |τ'| ≤ 1 := abs_le.2 ⟨hτ'.1, hτ'.2⟩
  have hstart : ∀ ρ : ℝ, 0 < ρ → ∀ t : ℝ, |t| ≤ 1 → ∀ y : ℝ²,
      y = Map.ofCplx ((ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I)) →
      ‖y‖ ≤ 2 * ρ ∧ y ≠ 0 ∧ Map.cplx y = (ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I) := by
    intro ρ hρ t ht y hy
    have h1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hcc0 : (ρ : ℂ) * ζ * (1 + (t : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hρ.ne') hζ0) h1
    refine ⟨?_, norm_pos_iff.1 (by rw [hy, Map.norm_ofCplx]; exact norm_pos_iff.2 hcc0),
      by rw [hy, Map.cplx_ofCplx]⟩
    rw [hy, Map.norm_ofCplx, norm_mul, norm_mul, hζn, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, mul_one]
    have := norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at this
    have h2 : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h2 hρ.le
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = Map.ofCplx ((rs : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y, y = Map.ofCplx ((r : ℂ) * ζ * (1 + (τ' : ℂ) * Complex.I)) :=
    ⟨_, rfl⟩
  rw [← hy] at hFτ
  rw [← hy'] at hFτ'
  obtain ⟨hyns, hy0, hyc⟩ := hstart rs hrs τ hτa y hy
  have hyn : ‖y‖ ≤ 2 * r := hyns.trans (by linarith)
  obtain ⟨hyn', -, hyc'⟩ := hstart r hr τ' hτa' y' hy'
  have hde : ‖(U y' - Map.cplx y') - (U y - Map.cplx y)‖ ≤
      2 * C₄ * r * ‖Map.cplx y' - Map.cplx y‖ := by
    have h := hUL y y' (hyn.trans_lt hr4) (hyn'.trans_lt hr4)
    have hyy : ‖y' - y‖ = ‖Map.cplx y' - Map.cplx y‖ := by
      rw [hyc, hyc', hy, hy']
      unfold Map.ofCplx
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [hyy] at h
    have hm : max ‖y‖ ‖y'‖ ≤ 2 * r := max_le hyn hyn'
    calc _ ≤ K₄ * max ‖y‖ ‖y'‖ * ‖Map.cplx y' - Map.cplx y‖ := h
      _ ≤ C₄ * (2 * r) * ‖Map.cplx y' - Map.cplx y‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (le_abs_self _) hm (by positivity) (abs_nonneg _)
      _ = _ := by ring
  have he := heb r hr.le le_rfl y hyn
  have he' := heb r hr.le le_rfl y' hyn'
  have hes := heb rs hrs.le hsr y hyns
  rw [hyc] at he hes
  rw [hyc'] at he'
  rw [hyc, hyc'] at hde
  have hs0 := hsec y (hyn.trans_lt hr3) hFτ 0
  have hs0' := hsec y' (hyn'.trans_lt hr3) hFτ' 0
  rw [hU0] at hs0 hs0'
  -- each start alone: `Re ξw² > 0` and `|τ|, |τ'| ≤ sg`
  have hr5s : 2 * rs ≤ sg / (48 * C₀ + 1) := by linarith
  have hr6s : 2 * rs ≤ 1 / (2 * Cc + 1) := by linarith
  have hr7s : 2 * rs ≤ 1 / (4 * C₄ + 1) := by linarith
  obtain ⟨-, g2, -, -, g5⟩ := transversal_geom (C₀ := C₀) (C₄ := C₄) (M := M) hrs hτa hτa
    (by positivity) (by positivity) hsg0 hsg1 hM hζn hξ hξζ hr5s hr6s hr7s hes hes
    (by simp) hs0 hs0
  obtain ⟨-, -, -, -, g5'⟩ := transversal_geom (C₀ := C₀) (C₄ := C₄) (M := M) hr hτa' hτa'
    (by positivity) (by positivity) hsg0 hsg1 hM hζn hξ hξζ hr5 hr6 hr7 he' he'
    (by simp) hs0' hs0'
  -- the pair: close, and in the cone unless the bound holds
  obtain ⟨p1, p2, p3⟩ := transversal_pair (C₀ := C₀) (C₄ := C₄) (M := M) hrs hsr h98 g5 g5'
    (by positivity) (by positivity) hsg1 hM hζn hξ hξζ hsm he he' hde
  have hab : |r * τ' - rs * τ| ≤ 3 * (r - rs) := by
    by_contra hlt
    have hkey := huniq ξ hξ hAξ (fun n => conj μ ^ n * U (F^[n] y))
      (fun n => conj μ ^ n * U (F^[n] y'))
      (fun n => conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))))
      (fun n => conj μ ^ (n + 1) * (U (F (F^[n] y')) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y'))))
      (hrec y) (hrec y') (fun n => (hvr y hyn n).trans (min_le_left _ _)) (hRb y hyn)
      (hRb y' hyn') (hRRb y y' hyn hyn') (hsecs y hyn hFτ) (hsecs y' hyn' hFτ')
      (hlowb y hyn hy0) (by simp only [hU0]; exact p1) (by simp only [hU0]; exact g2)
      (by simp only [hU0]; exact p2 (lt_of_not_ge hlt))
    simp only [hU0] at hkey
    exact hlt (p3 hkey)
  refine ⟨hab, fun hc₀r C₅ hτ5 => ?_⟩
  rw [h90]
  -- the second-order bound: the transversal part of the separation is `O(Re z |D|)`
  have hc₀8 : c₀ ≤ 1 / 8 := min_le_left _ _
  have hc₀β : 41 * c₀ ≤ β := by
    have : c₀ ≤ β / 41 := min_le_right _ _
    linarith
  have hsg16 : ∀ t : ℝ, |t| ≤ sg → |t| ≤ 1 / 16 := fun t ht => ht.trans hsg1
  obtain ⟨q1, q2, q3⟩ := transversal_lin (C₅ := C₅) (C := Cl) hrs hsr h98 hr1 (hsg16 τ g5)
    (hsg16 τ' g5') hτ5 (by positivity) (by positivity) hCl hζn hξ hξζ hsm he he' hde hab
  refine q3 ?_
  have hx0 : 0 < (ξ * U y ^ 2).re := lt_of_lt_of_le (by positivity) q1
  have hβx : |(ξ * U y' ^ 2 - ξ * U y ^ 2).re| + |(ξ * U y' ^ 2 - ξ * U y ^ 2).im| ≤
      β * (ξ * U y ^ 2).re := by
    refine q2.trans ?_
    have k1 : r - rs ≤ c₀ * rs := by nlinarith
    have k2 : 18 * r * (r - rs) ≤ 18 * (9 / 8 * rs) * (c₀ * rs) :=
      mul_le_mul (by linarith) k1 (by linarith) (by positivity)
    have k3 : 18 * (9 / 8 * rs) * (c₀ * rs) ≤ β * (rs ^ 2 / 2) := by
      have e : 18 * (9 / 8 * rs) * (c₀ * rs) = (81 / 4 * c₀) * rs ^ 2 := by ring
      rw [e]
      have : (81 / 4 * c₀) * rs ^ 2 ≤ (β / 2) * rs ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have k4 : β * (rs ^ 2 / 2) ≤ β * (ξ * U y ^ 2).re := mul_le_mul_of_nonneg_left q1 hβ.le
    linarith
  have hkey := hlin ξ hξ hAξ (fun n => conj μ ^ n * U (F^[n] y))
    (fun n => conj μ ^ n * U (F^[n] y'))
    (fun n => conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))))
    (fun n => conj μ ^ (n + 1) * (U (F (F^[n] y')) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y'))))
    (hrec y) (hrec y') (fun n => (hvr y hyn n).trans (min_le_right _ _)) (hRb y hyn)
    (hRb y' hyn') (hRRb y y' hyn hyn') (hsecs' y hyn hFτ) (hsecs' y' hyn' hFτ')
    (by simp only [hU0]; exact p1) (by simp only [hU0]; exact hx0)
    (by simp only [hU0]; exact hβx)
  simp only [hU0] at hkey
  exact hkey


/-- Telescoping: `(t / (1 + a (N + 1) t))³ ≤ (t²/a) (1/(1 + a N t) − 1/(1 + a (N + 1) t))`. -/
@[tmio T, powerlib_foundation] private theorem cube_tele {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (N : ℕ) : (t / (1 + a * (N + 1) * t)) ^ 3 ≤
      t ^ 2 / a * (1 / (1 + a * N * t) - 1 / (1 + a * (N + 1) * t)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set u := 1 + a * N * t with hu
  set u' := 1 + a * (N + 1) * t with hu'
  have hat : 0 ≤ a * t := by positivity
  have hu1 : 1 ≤ u := by have : 0 ≤ a * N * t := by positivity
                         linarith
  have huu : u' = u + a * t := by rw [hu, hu']; ring
  have hu0 : 0 < u := by linarith
  have hu'0 : 0 < u' := by linarith
  have e : t ^ 2 / a * (1 / u - 1 / u') = t ^ 3 / (u * u') := by
    rw [huu]; field_simp; ring
  rw [e, div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : u ≤ u' := by linarith
  calc u * u' ≤ u' * u' := mul_le_mul_of_nonneg_right h1 hu'0.le
    _ ≤ u' * u' * u' := le_mul_of_one_le_right (by positivity) (by linarith)
    _ = u' ^ 3 := by ring

/-- The last step of `fast_tau_rate`: `2 r² |τ| ≤ K t² + 20 C₀ r³` with `t² ≤ 16 r⁴`,
`r ≤ 1/2` gives `|τ| ≤ (16 K + 10 C₀) r`. -/
@[tmio T, powerlib_foundation] private theorem tau_le_of_im {r τ K C₀ t : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 2) (hK : 0 ≤ K) (ht2 : t ^ 2 ≤ 16 * r ^ 4)
    (h : 2 * r ^ 2 * |τ| ≤ K * t ^ 2 + 20 * C₀ * r ^ 3) : |τ| ≤ (16 * K + 10 * C₀) * r := by
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  have h1 : K * t ^ 2 ≤ K * (16 * r ^ 4) := mul_le_mul_of_nonneg_left ht2 hK
  have h2 : r ^ 4 ≤ r ^ 3 := by
    have : r ^ 4 = r ^ 3 * r := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h3 : K * (16 * r ^ 4) ≤ K * (16 * r ^ 3) := by gcongr
  have h4 : 2 * r ^ 2 * |τ| ≤ 2 * r ^ 2 * ((8 * K + 10 * C₀) * r) := by
    have e : 2 * r ^ 2 * ((8 * K + 10 * C₀) * r) = K * (16 * r ^ 3) + 20 * C₀ * r ^ 3 := by ring
    linarith
  have h5 := le_of_mul_le_mul_left h4 hr2
  have h6 : (8 * K + 10 * C₀) * r ≤ (16 * K + 10 * C₀) * r := by
    have : 8 * K ≤ 16 * K := by linarith
    gcongr
  linarith

set_option maxHeartbeats 4000000 in
/-- **The rate of tangency.** Under the hypotheses of
`StrongResonanceBoundary.resonance14_boundary_dichotomy` with `Λ > 0`, there are `r₂ > 0` and `C`
such that every point `y = r ζ (1 + i τ)`, `0 < r < r₂`, `|τ| ≤ 1`, of `𝓕` on a segment across a
fast half-ray has `|Im (ζ^{−2} (U y)²)| ≤ C r⁴` and `|τ| ≤ C r`. Along its orbit, `Im (ξ wₙ²)`
changes only by the fifth-order part
of the step (`step_z`: the cubic step of `ξ w²` is real), `|Δ Im zₙ| ≤ C ‖wₙ‖⁶`
(`rest_lip`), and the sector rate `‖Fⁿ y‖² (1 + A n ‖y‖²) ≤ B ‖y‖²` of `resonance14_boundary`
makes `∑ ‖wₙ‖⁶ = O(‖y‖⁴)` (`cube_tele`) while `Im zₙ → 0`: `|Im z₀| = O(r⁴)`; on the segment
`Im z₀ = 2 r² τ + O(r³)`. -/
@[tmio T, powerlib_foundation] theorem fast_tau_rate {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀) :
    ∃ r₂ > 0, ∃ C : ℝ, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∀ r : ℝ, 0 < r → r < r₂ →
      ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
        lam * quartic (-c / d) (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) →
      |((ζ ^ 2)⁻¹ * U (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))) ^ 2).im| ≤
        C * r ^ 4 ∧ |τ| ≤ C * r := by
  -- the rotating frame (as in `resonance14_boundary`)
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
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  obtain ⟨K₁, hK₁⟩ := hD.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hK₀.and hK₁)
  set C₀ := |K₀| with hC₀
  set r₀ := min (ε / 2) (1 / (2 * C₀ + 2)) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  set K := 64 * |K₁| with hK
  have hloc : ∀ x : ℝ², ‖x‖ < r₀ → (‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖) ∧
      ‖U x - Map.cplx x‖ ≤ C₀ * ‖x‖ ^ 2 ∧
      ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K * ‖U x‖ ^ 6 := by
    intro x hx
    have hxε : dist x 0 < ε := by
      rw [dist_zero_right]; exact hx.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨h1, h2⟩ := hball hxε
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2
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
    refine ⟨hcomp, h1', ?_⟩
    have h6 : ‖x‖ ^ 6 ≤ 64 * ‖U x‖ ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hcomp.1 6
      calc ‖x‖ ^ 6 = 64 * (‖x‖ / 2) ^ 6 := by ring
        _ ≤ 64 * ‖U x‖ ^ 6 := by gcongr
    calc ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ |K₁| * ‖x‖ ^ 6 :=
          h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ |K₁| * (64 * ‖U x‖ ^ 6) := by gcongr
      _ = K * ‖U x‖ ^ 6 := by rw [hK]; ring
  have hK0 : 0 ≤ K := by positivity
  -- the sector rates
  obtain ⟨-, -, hpart3, -⟩ := resonance14_boundary_dichotomy hμ h4 hUx hD hFx hl hdc hΛ
  obtain ⟨δ₃, hδ₃, hfast⟩ := hpart3 (1 / 2) (by norm_num)
  obtain ⟨-, -, -, hrate, -⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
  obtain ⟨δ₄, hδ₄, Ar, hAr, Br, hBr, hrt⟩ := hrate (1 / 2) (by norm_num)
  set m := min r₀ (1 / 2) with hm
  have hm0 : 0 < m := lt_min hr₀0 (by norm_num)
  set Sq := ‖p‖ + ‖q‖ + ‖s‖ with hSq
  set C₆ := 20 * Sq + 4 * K + 2 * (6 * ‖A‖ + 5 * Sq + K) ^ 2 with hC₆
  have hC₆0 : 0 ≤ C₆ := by positivity
  set K₇ := C₆ * (64 * Br ^ 3) with hK₇
  have hK₇0 : 0 ≤ K₇ := by positivity
  set K₈ := K₇ + K₇ / Ar + 1 with hK₈
  have hK₈0 : 0 ≤ K₈ := by positivity
  refine ⟨min (min (δ₃ / 2) (δ₄ / 2)) (min (m / (2 * Br + 2)) (1 / (4 * C₀ + 2))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
    16 * K₈ + 10 * C₀, fun ζ hζ r hr hrr τ hτ hF => ?_⟩
  have hr3 : 2 * r < δ₃ := by
    have := hrr.trans_le ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hr4 : 2 * r < δ₄ := by
    have := hrr.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hrm : 2 * r * (Br + 1) < m := by
    have := hrr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hrC : r * (4 * C₀ + 2) ≤ 1 := by
    have := hrr.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at this
  have hr1 : r ≤ 1 / 2 := by
    have : 0 ≤ r * (4 * C₀) := by positivity
    linarith
  have hC0r : 4 * C₀ * r ≤ 1 := by linarith
  -- the half-ray and the coordinate `ξ`
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ξ := (ζ ^ 2)⁻¹ with hξdef
  have hξ : ‖ξ‖ = 1 := by rw [hξdef, norm_inv, norm_pow, hζn, one_pow, inv_one]
  have hξζ : ξ * ζ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hζ0)
  have hξη : ξ ^ 2 = η := by
    have : η = (ζ ^ 4)⁻¹ := eq_inv_of_mul_eq_one_left hζ
    rw [this, hξdef, ← inv_pow, ← pow_mul, inv_pow]
  have hAξ : A * ξ ^ 2 = -(conj A * κ) := by rw [hξη]; exact hAη
  -- the orbits in the rotating frame
  have hcμn : ∀ n : ℕ, ‖conj μ ^ n‖ = 1 := fun n => by
    rw [norm_pow, Complex.norm_conj, hμ, one_pow]
  have hrec : ∀ (y : ℝ²) (n : ℕ), conj μ ^ (n + 1) * U (F^[n + 1] y) =
      conj μ ^ n * U (F^[n] y) + cub A κ (conj μ ^ n * U (F^[n] y)) +
        quint p q s (conj μ ^ n * U (F^[n] y)) +
        conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))) := by
    intro y n
    have hU : U (F^[n] y) = μ ^ n * (conj μ ^ n * U (F^[n] y)) := by
      rw [← mul_assoc, ← mul_pow, hμc, one_pow, one_mul]
    rw [Function.iterate_succ_apply', ← nf14_frame hμ h4 hnf n, ← hU]
    ring
  -- the start
  set cc := (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) with hcc
  set y := Map.ofCplx cc with hy
  have hτa : |τ| ≤ 1 := abs_le.2 ⟨hτ.1, hτ.2⟩
  have hnc1 : 1 ≤ ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ := by
    have := Complex.abs_re_le_norm (1 + (τ : ℂ) * Complex.I)
    simpa using this
  have hnc2 : ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) ((τ : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at this
    linarith
  have hccn : ‖cc‖ = r * ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ := by
    rw [hcc, norm_mul, norm_mul, hζn, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hyn : ‖y‖ = ‖cc‖ := by rw [hy, Map.norm_ofCplx]
  have hyc : Map.cplx y = cc := by rw [hy, Map.cplx_ofCplx]
  have hyr : r ≤ ‖y‖ := by rw [hyn, hccn]; exact le_mul_of_one_le_right hr.le hnc1
  have hcc2 : ‖cc‖ ≤ 2 * r := by
    rw [hccn]; have := mul_le_mul_of_nonneg_left hnc2 hr.le; linarith
  have hy2 : ‖y‖ ≤ 2 * r := by rw [hyn]; exact hcc2
  set t := ‖y‖ ^ 2 with ht
  have ht0 : 0 < t := pow_pos (hr.trans_le hyr) 2
  have ht4 : t ≤ 4 * r ^ 2 :=
    calc t = ‖y‖ ^ 2 := rfl
      _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
      _ = 4 * r ^ 2 := by ring
  have ht1 : t ≤ 1 := by
    have : r ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hr.le hr1 2
    linarith
  -- the orbit stays in the ball of radius `m`
  have hFt : ∀ n : ℕ, ‖F^[n] y‖ ^ 2 ≤ Br * t / (1 + Ar * n * t) := by
    intro n
    have h := hrt y (by linarith) ((hfast y (by linarith)).1 hF) n
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hFm : ∀ n : ℕ, ‖F^[n] y‖ < m := by
    intro n
    have h1 := hFt n
    have h2 : Br * t / (1 + Ar * n * t) ≤ Br * t :=
      div_le_self (by positivity) (by have : 0 ≤ Ar * n * t := by positivity
                                      linarith)
    have h3 : Br * t ≤ (2 * r * (Br + 1)) ^ 2 := by
      have : Br ≤ (Br + 1) ^ 2 := by
        have h := sq_nonneg Br
        have e : (Br + 1) ^ 2 = Br + (Br ^ 2 + Br + 1) := by ring
        rw [e]; linarith
      calc Br * t ≤ (Br + 1) ^ 2 * (4 * r ^ 2) :=
            mul_le_mul this ht4 ht0.le (by positivity)
        _ = (2 * r * (Br + 1)) ^ 2 := by ring
    have h4 : (2 * r * (Br + 1)) ^ 2 < m ^ 2 :=
      pow_lt_pow_left₀ hrm (by positivity) (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 hm0.le (by linarith)
  -- the orbit in the rotating frame
  set v : ℕ → ℂ := fun n => conj μ ^ n * U (F^[n] y) with hv
  set R : ℕ → ℂ := fun n =>
    conj μ ^ (n + 1) * (U (F (F^[n] y)) - nf14 μ c d c₂ e₁ e₀ (U (F^[n] y))) with hR
  have hvn : ∀ n, ‖v n‖ = ‖U (F^[n] y)‖ := fun n => by
    rw [hv]; simp only; rw [norm_mul, hcμn, one_mul]
  have hloc' : ∀ n, ‖v n‖ ≤ 2 * ‖F^[n] y‖ ∧ ‖R n‖ ≤ K * ‖v n‖ ^ 6 := by
    intro n
    have hn := (hFm n).trans_le (min_le_left _ _)
    obtain ⟨⟨-, h2⟩, -, h3⟩ := hloc _ hn
    refine ⟨by rw [hvn]; exact h2, ?_⟩
    rw [hR, hvn]; simp only; rw [norm_mul, hcμn, one_mul]; exact h3
  have hv1 : ∀ n, ‖v n‖ ≤ 1 := fun n => by
    have := (hloc' n).1; have := hFm n
    have : m ≤ 1 / 2 := min_le_right _ _
    linarith
  -- one step of `Im z`
  have hstep : ∀ n : ℕ, |(ξ * v (n + 1) ^ 2).im - (ξ * v n ^ 2).im| ≤ C₆ * ‖v n‖ ^ 6 := by
    intro n
    have hvr : v (n + 1) = v n + cub A κ (v n) + quint p q s (v n) + R n := hrec y n
    have hz := step_z (p := p) (q := q) (s := s) hk hξ hAξ (v n) (R n)
    rw [← hvr] at hz
    have hRab : ‖R n - 0‖ ≤ K * ‖v n‖ ^ 5 * ‖v n - 0‖ := by
      rw [sub_zero, sub_zero]
      calc _ ≤ K * ‖v n‖ ^ 6 := (hloc' n).2
        _ = _ := by ring
    have hE := rest_lip (p := p) (q := q) (s := s) (A := A) hk hK0 (a := v n) (b := 0)
      (Ra := R n) (Rb := 0) (ρ := ‖v n‖) hξ le_rfl (by rw [norm_zero]; exact norm_nonneg _)
      (hv1 n) (hloc' n).2 (by rw [norm_zero]; positivity) hRab
    have h0 : ξ * (2 * (0 : ℂ) * (quint p q s 0 + 0) + (cub A κ 0 + quint p q s 0 + 0) ^ 2)
        = 0 := by simp [cub, quint]
    rw [h0, sub_zero, sub_zero] at hE
    rw [hz]
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    rw [add_sub_cancel_left]
    calc _ ≤ ‖ξ * (2 * v n * (quint p q s (v n) + R n) +
          (cub A κ (v n) + quint p q s (v n) + R n) ^ 2)‖ := Complex.abs_im_le_norm _
      _ ≤ C₆ * ‖v n‖ ^ 5 * ‖v n‖ := hE
      _ = C₆ * ‖v n‖ ^ 6 := by ring
  have hstep' : ∀ n : ℕ, |(ξ * v (n + 1) ^ 2).im - (ξ * v n ^ 2).im| ≤
      K₇ * (t / (1 + Ar * n * t)) ^ 3 := by
    intro n
    have h1 := (hloc' n).1
    have h2 : ‖v n‖ ^ 6 ≤ 64 * (‖F^[n] y‖ ^ 2) ^ 3 := by
      calc ‖v n‖ ^ 6 ≤ (2 * ‖F^[n] y‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h1 6
        _ = 64 * (‖F^[n] y‖ ^ 2) ^ 3 := by ring
    have h3 : (‖F^[n] y‖ ^ 2) ^ 3 ≤ (Br * t / (1 + Ar * n * t)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (hFt n) 3
    have e : (Br * t / (1 + Ar * n * t)) ^ 3 = Br ^ 3 * (t / (1 + Ar * n * t)) ^ 3 := by
      rw [mul_div_assoc, mul_pow]
    calc _ ≤ C₆ * ‖v n‖ ^ 6 := hstep n
      _ ≤ C₆ * (64 * (Br ^ 3 * (t / (1 + Ar * n * t)) ^ 3)) := by
        rw [← e]; gcongr; exact h2.trans (by gcongr)
      _ = _ := by rw [hK₇]; ring
  -- telescoping
  have htel : ∀ N : ℕ, |(ξ * v (N + 1) ^ 2).im - (ξ * v 0 ^ 2).im| ≤
      K₇ * (t ^ 3 + t ^ 2 / Ar - t ^ 2 / Ar * (1 / (1 + Ar * N * t))) := by
    intro N
    induction N with
    | zero =>
      have := hstep' 0
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, div_one, mul_one] at this ⊢
      linarith
    | succ N ih =>
      have h1 := hstep' (N + 1)
      have h2 := cube_tele ht0.le hAr N
      have h3 := abs_sub_le (ξ * v (N + 1 + 1) ^ 2).im (ξ * v (N + 1) ^ 2).im
        (ξ * v 0 ^ 2).im
      push_cast at h1 ⊢
      have h4 : K₇ * (t / (1 + Ar * (N + 1) * t)) ^ 3 ≤
          K₇ * (t ^ 2 / Ar * (1 / (1 + Ar * N * t) - 1 / (1 + Ar * (N + 1) * t))) :=
        mul_le_mul_of_nonneg_left h2 hK₇0
      linarith
  -- `Im z₀ = O(t²)`
  have hz0 : |(ξ * v 0 ^ 2).im| ≤ K₈ * t ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * Br / (Ar * t ^ 2))
    have h1 := htel N
    have h2 : |(ξ * v (N + 1) ^ 2).im| ≤ t ^ 2 := by
      have a1 : |(ξ * v (N + 1) ^ 2).im| ≤ ‖v (N + 1)‖ ^ 2 := by
        have := Complex.abs_im_le_norm (ξ * v (N + 1) ^ 2)
        rwa [norm_mul, hξ, one_mul, norm_pow] at this
      have a2 : ‖v (N + 1)‖ ^ 2 ≤ 4 * (Br * t / (1 + Ar * ((N + 1 : ℕ) : ℝ) * t)) := by
        have b1 := pow_le_pow_left₀ (norm_nonneg _) (hloc' (N + 1)).1 2
        have b2 := hFt (N + 1)
        have e : (2 * ‖F^[N + 1] y‖) ^ 2 = 4 * ‖F^[N + 1] y‖ ^ 2 := by ring
        linarith
      have a3 : 4 * (Br * t / (1 + Ar * ((N + 1 : ℕ) : ℝ) * t)) ≤ t ^ 2 := by
        have hN' : 4 * Br < Ar * t ^ 2 * ((N + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ (by positivity)] at hN
          have : 0 < Ar * t ^ 2 := by positivity
          push_cast; linarith
        have h5 := mul_lt_mul_of_pos_right hN' ht0
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have := sq_nonneg t
        linarith
      linarith
    have h3 : 0 ≤ t ^ 2 / Ar * (1 / (1 + Ar * N * t)) := by positivity
    have h4 := abs_sub_abs_le_abs_sub (ξ * v 0 ^ 2).im (ξ * v (N + 1) ^ 2).im
    rw [abs_sub_comm] at h4
    have h5 : t ^ 3 ≤ t ^ 2 := by
      have := mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)
      linarith
    have h6 : K₇ * (t ^ 3 + t ^ 2 / Ar - t ^ 2 / Ar * (1 / (1 + Ar * N * t))) ≤
        K₇ * t ^ 2 + K₇ / Ar * t ^ 2 := by
      have : t ^ 3 + t ^ 2 / Ar - t ^ 2 / Ar * (1 / (1 + Ar * N * t)) ≤ t ^ 2 + t ^ 2 / Ar := by
        linarith
      calc _ ≤ K₇ * (t ^ 2 + t ^ 2 / Ar) := mul_le_mul_of_nonneg_left this hK₇0
        _ = _ := by ring
    have e : K₈ * t ^ 2 = K₇ * t ^ 2 + K₇ / Ar * t ^ 2 + t ^ 2 := by rw [hK₈]; ring
    linarith
  -- the start on the segment
  have hv0 : v 0 = U y := by rw [hv]; simp
  have hU0 : ‖U y - cc‖ ≤ 4 * C₀ * r ^ 2 := by
    have h := (hloc y ((hFm 0).trans_le (min_le_left _ _))).2.1
    rw [hyc] at h
    calc _ ≤ C₀ * ‖y‖ ^ 2 := h
      _ ≤ C₀ * (2 * r) ^ 2 := by gcongr
      _ = _ := by ring
  have hsq : ξ * cc ^ 2 =
      ((r ^ 2 * (1 - τ ^ 2) : ℝ) : ℂ) + ((2 * r ^ 2 * τ : ℝ) : ℂ) * Complex.I := by
    rw [hcc]; push_cast
    linear_combination ((r : ℂ) ^ 2 * (1 + (τ : ℂ) * Complex.I) ^ 2) * hξζ +
      ((r : ℂ) ^ 2 * (τ : ℂ) ^ 2) * Complex.I_sq
  have hsqi : (ξ * cc ^ 2).im = 2 * r ^ 2 * τ := by
    rw [hsq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hdiff : |(ξ * (U y) ^ 2).im - 2 * r ^ 2 * τ| ≤ 20 * C₀ * r ^ 3 := by
    rw [← hsqi, ← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    have e : ξ * U y ^ 2 - ξ * cc ^ 2 = ξ * ((U y - cc) * (U y + cc)) := by ring
    rw [e, norm_mul, hξ, one_mul, norm_mul]
    have h1 : ‖U y + cc‖ ≤ 5 * r := by
      have := norm_add_le (U y - cc) (2 * cc)
      rw [show U y - cc + 2 * cc = U y + cc by ring, norm_mul] at this
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2] at this
      have h4 := mul_le_mul_of_nonneg_right hC0r hr.le
      linarith
    calc _ ≤ 4 * C₀ * r ^ 2 * (5 * r) :=
          mul_le_mul hU0 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hv0] at hz0
  have hfin : 2 * r ^ 2 * |τ| ≤ K₈ * t ^ 2 + 20 * C₀ * r ^ 3 := by
    have := abs_sub_abs_le_abs_sub (2 * r ^ 2 * τ) (ξ * U y ^ 2).im
    rw [abs_sub_comm] at this
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r ^ 2)] at this
    linarith
  have ht2 : t ^ 2 ≤ 16 * r ^ 4 := by
    have := pow_le_pow_left₀ ht0.le ht4 2
    linarith
  refine ⟨?_, tau_le_of_im hr hr1 hK₈0 ht2 hfin⟩
  have h1 : K₈ * t ^ 2 ≤ K₈ * (16 * r ^ 4) := mul_le_mul_of_nonneg_left ht2 hK₈0
  have h2 : 0 ≤ 10 * C₀ * r ^ 4 := by positivity
  linarith

/-- Chaining over radii: a bound `|g r' − g r| ≤ L (r' − r)` for nearby radii
`0 < r ≤ r' ≤ q r` (`q > 1`), `r' < a`, holds for all `0 < r ≤ r' < a` (split `[r, r']` at the
points `qʲ r`). -/
@[tmio T, powerlib_foundation] private theorem chain_ratio {g : ℝ → ℝ} {L a q : ℝ} (hq : 1 < q)
    (h : ∀ r r' : ℝ, 0 < r → r ≤ r' → r' ≤ q * r → r' < a → |g r' - g r| ≤ L * (r' - r))
    {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < a) : |g r' - g r| ≤ L * (r' - r) := by
  have hk : ∀ k : ℕ, ∀ r r' : ℝ, 0 < r → r ≤ r' → r' ≤ q ^ k * r → r' < a →
      |g r' - g r| ≤ L * (r' - r) := by
    intro k
    induction k with
    | zero =>
      intro r r' _ hrr hk _
      have e : r' = r := le_antisymm (by simpa using hk) hrr
      subst e; simp
    | succ k ih =>
      intro r r' hr hrr hk hr'
      by_cases h98 : r' ≤ q * r
      · exact h r r' hr hrr h98 hr'
      rw [not_le] at h98
      have hm0 : 0 < q * r := by positivity
      have hqr : r ≤ q * r := by nlinarith
      have e : q ^ (k + 1) * r = q ^ k * (q * r) := by ring
      have h1 := h r (q * r) hr hqr le_rfl (by linarith)
      have h2 := ih (q * r) r' hm0 (by linarith) (by rw [← e]; exact hk) hr'
      calc |g r' - g r| = |(g r' - g (q * r)) + (g (q * r) - g r)| := by ring_nf
        _ ≤ |g r' - g (q * r)| + |g (q * r) - g r| := abs_add_le _ _
        _ ≤ L * (r' - q * r) + L * (q * r - r) := add_le_add h2 h1
        _ = L * (r' - r) := by ring
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (r' / r) hq
  exact hk k r r' hr hrr ((div_lt_iff₀ hr).1 hk').le hr'

/-- **`𝓕` is a curve across each fast half-ray** (Lipschitz control of the remainders). In the
setting of `StrongResonanceBoundary.resonance14_boundary_dichotomy` (`F`, `U` continuous,
`Λ > 0`), assume moreover that the remainder `U ∘ F − nf14 ∘ U` is Lipschitz with constant
`O(‖x‖⁵)` in `U` and that `U − cplx` is Lipschitz with constant `O(‖x‖)`. Then for every
fourth root `ζ` of `1/η` (the four fast half-rays `ℝ₊ ζ`) there is a function `φ`, continuous on
`(0, r₁)`, with `r ↦ r φ r` `3`-Lipschitz there, `φ` Lipschitz there and `|φ r| ≤ C r`, such
that the segment
`r ζ (1 + iτ)`, `|τ| ≤ 1`, meets `𝓕` exactly at `τ = φ r`.
Uniqueness comes from the separation of two orbits in the sector: the coordinate `z = ξ w²`
(`ξ² = η`) makes `Im z` a first integral of the cubic step, the difference `D = z' − z` stays in
a cone `|Re D| ≲ |Im D|`, and `|Im D| / Re z` grows like `1 + |Re A| ∑ Re zₙ = ∞`
(the lower rate `‖Fᵏ y‖² ≳ 1/k` of the second part), against the sector bound. Continuity:
the graph of `φ` is closed (near `0`, `𝓕` is cut out by countably many closed conditions, third
part) and `[-1, 1]` is compact. Lipschitz: `|r' φ r' − r φ r| ≤ 3 (r' − r)` for
`r ≤ r' ≤ 9r/8` (two nearby radii, `transversal_unique`), chained over radii (`chain_ratio`);
`|φ r' − φ r| ≤ L (r' − r)` for `r ≤ r' ≤ (1 + c₀) r` (second part of `transversal_unique`: the
separation of two fast orbits is transversally of second order, `pair_lin`), chained likewise.
The constant is explicit near `0`: for any constants `K₀, K₁, K₃, K₄` of the four bounds on a
ball `‖x‖ < ρ` (`‖U x − cplx x‖ ≤ K₀ ‖x‖²`, `‖R x‖ ≤ K₁ ‖x‖⁶`, the two Lipschitz bounds with
`K₃`, `K₄`) and any rate constant `C₅` (`|φ r| ≤ C₅ r`), `φ` is Lipschitz on some `(0, r₂)` with
constant `11610 (20 S + 4 K + 2 (6 ‖c₁‖ + 5 S + K)²) / |Re(μ̄ c₁)| + 3 C₅ + 40 |K₀| + 50 |K₄|`,
`S = ‖c₂‖ + ‖e₁‖ + ‖e₀‖`, `K = 64 |K₁| + 32 |K₃|`. `φ` need not be differentiable
(`resonance14_fast_curve_not_differentiable`).
Rate of tangency, `|φ r| ≤ C r` (hence `φ r → 0` as `r → 0⁺`): `Im (ξ w²)` is a first
integral of the cubic step, so along the fast orbit it moves by `O(‖wₙ‖⁶)` per step, and the
sector rate `‖Fⁿ y‖² (1 + A n ‖y‖²) ≤ B ‖y‖²` of `resonance14_boundary` sums this to `O(r⁴)`
(`fast_tau_rate`); on the segment `Im z₀ = 2 r² τ + O(r³)`. The two Lipschitz hypotheses follow
from derivative bounds of the remainders (`lipschitz_of_fderiv`) or from `C²`/`C⁶` smoothness
(`lipschitz_of_jet`). -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Ioo 0 r₁) ∧ LipschitzOnWith 3 (fun r => r * φ r) (Set.Ioo 0 r₁) ∧
      (∃ L : NNReal, LipschitzOnWith L φ (Set.Ioo 0 r₁)) ∧
      (∀ K₀ K₁ K₃ K₄ C₅ ρ : ℝ, 0 < ρ →
        (∀ x : ℝ², ‖x‖ < ρ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2) →
        (∀ x : ℝ², ‖x‖ < ρ → ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K₁ * ‖x‖ ^ 6) →
        (∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
          ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
            K₃ * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖) →
        (∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
          ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K₄ * max ‖x‖ ‖x'‖ * ‖x' - x‖) →
        (∀ r ∈ Set.Ioo 0 r₁, |φ r| ≤ C₅ * r) →
        ∃ r₂ > 0, LipschitzOnWith (Real.toNNReal (11610 * (20 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) +
          4 * (64 * |K₁| + 32 * |K₃|) +
          2 * (6 * ‖c‖ + 5 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + (64 * |K₁| + 32 * |K₃|)) ^ 2) /
            -(conj μ * c).re + 3 * C₅ + 40 * |K₀| + 50 * |K₄|)) φ (Set.Ioo 0 r₂)) ∧
      (∃ C : ℝ, ∀ r ∈ Set.Ioo 0 r₁, |φ r| ≤ C * r) ∧ Tendsto φ (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
            (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic (-c / d)
            (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r) := by
  obtain ⟨-, -, hpart3, hpart4⟩ := resonance14_boundary_dichotomy hμ h4 hUx hD hFx hl hdc hΛ
  obtain ⟨rE, hrE, hex⟩ := hpart4 hFc hUc
  -- the constants of the four bounds, on one ball
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  obtain ⟨K₁, hK₁⟩ := hD.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hK₀.and hK₁)
  obtain ⟨K₃, ρ₃, hρ₃, hDL'⟩ := hDL
  obtain ⟨K₄, ρ₄, hρ₄, hUL'⟩ := hUL
  set ρ := min ε (min ρ₃ ρ₄) with hρ
  have hρ0 : 0 < ρ := lt_min hε (lt_min hρ₃ hρ₄)
  have hρ3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ ρ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hbρ : ∀ x : ℝ², ‖x‖ < ρ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2 ∧
      ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K₁ * ‖x‖ ^ 6 := fun x hx => by
    have hxε : dist x 0 < ε := by
      rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hball hxε
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨rU, hrU, c₀, hc₀, huniq⟩ := transversal_unique hμ h4 hUx hD hFx hl hdc hΛ
    hρ0 (fun x hx => (hbρ x hx).1) (fun x hx => (hbρ x hx).2)
    (fun x x' hx hx' => hDL' x x' (hx.trans_le hρ3) (hx'.trans_le hρ3))
    (fun x x' hx hx' => hUL' x x' (hx.trans_le hρ4) (hx'.trans_le hρ4))
  obtain ⟨δ, hδ, hiff⟩ := hpart3 1 one_pos
  set r₁ := min (min rE rU) (δ / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hrE hrU) (by positivity)
  refine ⟨r₁, hr₁0, fun ζ hζ => ?_⟩
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    have hηn : ‖μ ^ 2 * conj c / d‖ = 1 := by
      have hc0 : c ≠ 0 := fun h => by
        rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
      rw [norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
        div_self (norm_ne_zero_iff.2 hc0)]
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  -- the transversal points and their size
  set y : ℝ → ℝ → ℝ² := fun r τ => Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))
    with hydef
  have hyn : ∀ r τ : ℝ, 0 < r → |τ| ≤ 1 → ‖y r τ‖ ≤ 2 * r := by
    intro r τ hr hτ
    rw [hydef, Map.norm_ofCplx, norm_mul, norm_mul, hζn, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_one]
    have := norm_add_le (1 : ℂ) ((τ : ℂ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at this
    have h2 : ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h2 hr.le
    linarith
  have hyδ : ∀ r ∈ Set.Ioo 0 r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ‖y r τ‖ < δ := by
    intro r hr τ hτ
    have := hyn r τ hr.1 (abs_le.2 hτ)
    have h2 : r < δ / 2 := hr.2.trans_le (min_le_right _ _)
    linarith
  -- the point on each segment
  have hex' : ∀ r ∈ Set.Ioo 0 r₁, ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
      quartic (μ ^ 2 * conj c / d) (U (F^[j] (y r τ))) ≤
        lam * quartic (-c / d) (U (F^[j] (y r τ))) := fun r hr =>
    hex ζ hζ r hr.1 (hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  classical
  set φ : ℝ → ℝ := fun r => if h : r ∈ Set.Ioo 0 r₁ then (hex' r h).choose else 0 with hφ
  have hφr : ∀ r (h : r ∈ Set.Ioo 0 r₁), φ r = (hex' r h).choose := fun r h => by
    rw [hφ]; simp only [h, ↓reduceDIte]
  have hφmem : ∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 := fun r h => by
    rw [hφr r h]; exact (hex' r h).choose_spec.1
  have hφiff : ∀ r ∈ Set.Ioo 0 r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] (y r τ))) ≤
        lam * quartic (-c / d) (U (F^[j] (y r τ)))) ↔ τ = φ r) := by
    intro r hr τ hτ
    have hspec := (hex' r hr).choose_spec
    rw [hφr r hr]
    constructor
    · intro hF
      have h := (huniq ζ hζ r r hr.1 le_rfl (by linarith [hr.1])
        (hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        τ hτ _ hspec.1 hF hspec.2).1
      rw [sub_self, mul_zero, ← mul_sub, abs_mul, abs_of_pos hr.1] at h
      have h0 : |(hex' r hr).choose - τ| = 0 :=
        le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact h) hr.1) (abs_nonneg _)
      exact (sub_eq_zero.1 (abs_eq_zero.1 h0)).symm
    · intro h; rw [h]; exact hspec.2
  -- the rate of tangency: `|φ r| ≤ C r` near `0` (`fast_tau_rate`), `|φ r| ≤ 1` away from `0`
  have hrateφ : ∃ C : ℝ, ∀ r ∈ Set.Ioo 0 r₁, |φ r| ≤ C * r := by
    obtain ⟨r₂, hr₂, C, hrate⟩ := fast_tau_rate hμ h4 hUx hD hFx hl hdc hΛ
    refine ⟨max C (1 / r₂), fun r hr => ?_⟩
    have hF := (hφiff r hr (φ r) (hφmem r hr)).2 rfl
    by_cases hrr : r < r₂
    · exact (hrate ζ hζ r hr.1 hrr (φ r) (hφmem r hr) hF).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
    · rw [not_lt] at hrr
      have h1 : |φ r| ≤ 1 := abs_le.2 ⟨(hφmem r hr).1, (hφmem r hr).2⟩
      have h2 : 1 ≤ 1 / r₂ * r := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr₂, one_mul]; exact hrr
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le))
  -- chaining a local Lipschitz bound over radii
  have hchain : ∀ L q a : ℝ, 1 < q → (∀ r r' : ℝ, 0 < r → r ≤ r' → r' ≤ q * r → r' < a →
      |φ r' - φ r| ≤ L * (r' - r)) → LipschitzOnWith (Real.toNNReal L) φ (Set.Ioo 0 a) := by
    intro L q a hq hloc
    refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hL := Real.le_coe_toNNReal L
    rcases le_total r r' with h | h
    · rw [abs_sub_comm (φ r), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 h)]
      exact (chain_ratio hq hloc hr.1 h hr'.2).trans
        (mul_le_mul_of_nonneg_right hL (sub_nonneg.2 h))
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (chain_ratio hq hloc hr'.1 h hr.2).trans
        (mul_le_mul_of_nonneg_right hL (sub_nonneg.2 h))
  refine ⟨φ, ?_, ?_, ?_, ?_, hrateφ, ?_, fun r hr => ⟨hφmem r hr, fun τ hτ => hφiff r hr τ hτ⟩⟩
  rotate_left
  -- Lipschitz: `|r' φ r' − r φ r| ≤ 3 (r' − r)` for nearby radii, then chaining
  · have hpair : ∀ r r' : ℝ, 0 < r → r ≤ r' → 8 * r' ≤ 9 * r → r' < r₁ →
        |r' * φ r' - r * φ r| ≤ 3 * (r' - r) := by
      intro r r' hr hrr' h98 hr'
      have hrI : r ∈ Set.Ioo 0 r₁ := ⟨hr, hrr'.trans_lt hr'⟩
      have hrI' : r' ∈ Set.Ioo 0 r₁ := ⟨hr.trans_le hrr', hr'⟩
      exact (huniq ζ hζ r r' hr hrr' h98
        (hr'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (φ r) (hφmem r hrI) (φ r') (hφmem r' hrI') ((hφiff r hrI _ (hφmem r hrI)).2 rfl)
        ((hφiff r' hrI' _ (hφmem r' hrI')).2 rfl)).1
    have hpair' : ∀ r r' : ℝ, 0 < r → r ≤ r' → r' ≤ 9 / 8 * r → r' < r₁ →
        |r' * φ r' - r * φ r| ≤ 3 * (r' - r) := fun r r' hr hrr' h98 hr' =>
      hpair r r' hr hrr' (by linarith) hr'
    refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    rcases le_total r r' with h | h
    · rw [abs_sub_comm (r * φ r), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 h)]
      exact chain_ratio (g := fun r => r * φ r) (by norm_num : (1 : ℝ) < 9 / 8) hpair' hr.1 h
        hr'.2
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact chain_ratio (g := fun r => r * φ r) (by norm_num : (1 : ℝ) < 9 / 8) hpair' hr'.1 h
        hr.2
  -- the uniform Lipschitz bound of `φ` (`transversal_unique`, second part), chained over radii
  · obtain ⟨C, hC⟩ := hrateφ
    set c₁ := min c₀ (1 / 8) with hc₁
    have hc₁0 : 0 < c₁ := lt_min hc₀ (by norm_num)
    refine ⟨_, hchain (11610 * (20 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + 4 * (64 * |K₁| + 32 * |K₃|) +
      2 * (6 * ‖c‖ + 5 * (‖c₂‖ + ‖e₁‖ + ‖e₀‖) + (64 * |K₁| + 32 * |K₃|)) ^ 2) /
        -(conj μ * c).re + 3 * C + 40 * |K₀| + 50 * |K₄|) (1 + c₁) r₁ (by linarith) ?_⟩
    intro r r' hr hrr' hq hr'
    have hrI : r ∈ Set.Ioo 0 r₁ := ⟨hr, hrr'.trans_lt hr'⟩
    have hrI' : r' ∈ Set.Ioo 0 r₁ := ⟨hr.trans_le hrr', hr'⟩
    have h8 : (1 + c₁) * r ≤ 9 / 8 * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right c₀ (1 / 8)]) hr.le
    have hq0 : (1 + c₁) * r ≤ (1 + c₀) * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left c₀ (1 / 8)]) hr.le
    exact (huniq ζ hζ r r' hr hrr' (by linarith)
      (hr'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (φ r) (hφmem r hrI) (φ r') (hφmem r' hrI') ((hφiff r hrI _ (hφmem r hrI)).2 rfl)
      ((hφiff r' hrI' _ (hφmem r' hrI')).2 rfl)).2 (hq.trans hq0) C (hC r hrI)
  -- the same bound with any constants of the four bounds and any rate constant
  · intro K₀' K₁' K₃' K₄' C₅ ρ' hρ' b0 b1 b3 b4 hC₅
    obtain ⟨rV, hrV, c₀', hc₀', hV⟩ :=
      transversal_unique hμ h4 hUx hD hFx hl hdc hΛ hρ' b0 b1 b3 b4
    set c₁ := min c₀' (1 / 8) with hc₁
    have hc₁0 : 0 < c₁ := lt_min hc₀' (by norm_num)
    refine ⟨min r₁ rV, lt_min hr₁0 hrV, hchain _ (1 + c₁) _ (by linarith) ?_⟩
    intro r r' hr hrr' hq hr'
    have hr'1 : r' < r₁ := hr'.trans_le (min_le_left _ _)
    have hrI : r ∈ Set.Ioo 0 r₁ := ⟨hr, hrr'.trans_lt hr'1⟩
    have hrI' : r' ∈ Set.Ioo 0 r₁ := ⟨hr.trans_le hrr', hr'1⟩
    have h8 : (1 + c₁) * r ≤ 9 / 8 * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right c₀' (1 / 8)]) hr.le
    have hq0 : (1 + c₁) * r ≤ (1 + c₀') * r :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left c₀' (1 / 8)]) hr.le
    exact (hV ζ hζ r r' hr hrr' (by linarith) (hr'.trans_le (min_le_right _ _))
      (φ r) (hφmem r hrI) (φ r') (hφmem r' hrI') ((hφiff r hrI _ (hφmem r hrI)).2 rfl)
      ((hφiff r' hrI' _ (hφmem r' hrI')).2 rfl)).2 (hq.trans hq0) C₅ (hC₅ r hrI)
  -- tangency: from the rate
  · obtain ⟨C, hC⟩ := hrateφ
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min r₁ (ε / (|C| + 1)), lt_min hr₁0 (by positivity), fun r hr hrd => ?_⟩
    have hr0 : (0 : ℝ) < r := hr
    rw [dist_zero_right, Real.norm_of_nonneg hr0.le] at hrd
    have hrI : r ∈ Set.Ioo 0 r₁ := ⟨hr0, hrd.trans_le (min_le_left _ _)⟩
    have h2 : r < ε / (|C| + 1) := hrd.trans_le (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs]
    calc |φ r| ≤ C * r := hC r hrI
      _ ≤ (|C| + 1) * r := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hr0.le
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := by field_simp
  -- continuity: a closed graph in a compact target
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  set f : Set.Ioo 0 r₁ → Set.Icc (-1 : ℝ) 1 := fun r => ⟨φ r, hφmem r r.2⟩ with hf
  have hcont : Continuous f := by
    apply continuous_of_isClosed_graph
    have hg : ∀ j : ℕ, Continuous fun p : Set.Ioo 0 r₁ × Set.Icc (-1 : ℝ) 1 =>
        quartic (μ ^ 2 * conj c / d) (U (F^[j] (y p.1 p.2))) -
          1 * quartic (-c / d) (U (F^[j] (y p.1 p.2))) := by
      intro j
      have hq : ∀ g : ℂ, Continuous fun w : ℂ => quartic g w := fun g => by
        unfold quartic; fun_prop
      have hy : Continuous fun p : Set.Ioo 0 r₁ × Set.Icc (-1 : ℝ) 1 => y p.1 p.2 := by
        rw [hydef]
        refine (Complex.orthonormalBasisOneI.repr.continuous).comp ?_
        fun_prop
      have hFU : Continuous fun p : Set.Ioo 0 r₁ × Set.Icc (-1 : ℝ) 1 =>
          U (F^[j] (y p.1 p.2)) := hUc.comp ((hFc.iterate j).comp hy)
      exact ((hq _).comp hFU).sub (continuous_const.mul ((hq _).comp hFU))
    have hcl : IsClosed {p : Set.Ioo 0 r₁ × Set.Icc (-1 : ℝ) 1 | ∀ j : ℕ,
        quartic (μ ^ 2 * conj c / d) (U (F^[j] (y p.1 p.2))) -
          1 * quartic (-c / d) (U (F^[j] (y p.1 p.2))) ≤ 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (hg j) continuous_const
    convert hcl using 1
    ext ⟨r, τ⟩
    simp only [Function.graph, Set.mem_ofPred_eq, hf, Subtype.ext_iff]
    rw [eq_comm, ← hφiff r r.2 τ τ.2, hiff _ (hyδ r r.2 τ τ.2)]
    simp only [sub_nonpos]
  exact continuous_subtype_val.comp hcont

/-- The mean value inequality on the ball of radius `max ‖x‖ ‖x'‖` (it contains the segment):
if `‖Dg(z)‖ ≤ K ‖z‖^N` for `‖z‖ < ρ`, then `‖g x' − g x‖ ≤ |K| max(‖x‖, ‖x'‖)^N ‖x' − x‖` for
`‖x‖, ‖x'‖ < ρ`. -/
@[tmio T, powerlib_foundation] private theorem mvt_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ² → E} {ρ K : ℝ} {N : ℕ}
    (hg : ∀ z : ℝ², ‖z‖ < ρ → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ K * ‖z‖ ^ N)
    {x x' : ℝ²} (hx : ‖x‖ < ρ) (hx' : ‖x'‖ < ρ) :
    ‖g x' - g x‖ ≤ |K| * max ‖x‖ ‖x'‖ ^ N * ‖x' - x‖ := by
  have hm : max ‖x‖ ‖x'‖ < ρ := max_lt hx hx'
  refine (convex_closedBall (0 : ℝ²) (max ‖x‖ ‖x'‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z ((mem_closedBall_zero_iff.1 hz).trans_lt hm)).1) (fun z hz => ?_)
    (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _))
  have hzm : ‖z‖ ≤ max ‖x‖ ‖x'‖ := mem_closedBall_zero_iff.1 hz
  calc ‖fderiv ℝ g z‖ ≤ K * ‖z‖ ^ N := (hg z (hzm.trans_lt hm)).2
    _ ≤ |K| * ‖z‖ ^ N := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * max ‖x‖ ‖x'‖ ^ N := by gcongr

/-- **The Lipschitz hypotheses of `resonance14_fast_curve` from derivative bounds.** Let
`U − cplx` be differentiable near `0` with `‖D(U − cplx)(z)‖ ≤ K₁ ‖z‖`, and the remainder
`R = U ∘ F − nf14 ∘ U` differentiable near `0` with `‖DR(z)‖ ≤ K₂ ‖z‖⁵` (e.g. `F` and `U` of
class `C⁶` with `U ∘ F − nf14 ∘ U = O(‖x‖⁶)` and `U − cplx = O(‖x‖²)` as jets). Then both
Lipschitz hypotheses of `resonance14_fast_curve` hold:
`‖R x' − R x‖ ≤ K max(‖x‖, ‖x'‖)⁵ ‖U x' − U x‖` and
`‖(U − cplx)(x') − (U − cplx)(x)‖ ≤ K max(‖x‖, ‖x'‖) ‖x' − x‖` near `0` (the mean value
inequality on the ball of radius `max(‖x‖, ‖x'‖)`; for the first, `‖x' − x‖ ≤ 2 ‖U x' − U x‖`
once `K₁ max(‖x‖, ‖x'‖) ≤ 1/2`, since `cplx` is an isometry). -/
@[tmio T, powerlib_foundation] theorem lipschitz_of_fderiv {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ}
    (hUd : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ², ‖z‖ < ρ →
      DifferentiableAt ℝ (fun x => U x - Map.cplx x) z ∧
      ‖fderiv ℝ (fun x => U x - Map.cplx x) z‖ ≤ K * ‖z‖)
    (hDd : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ z : ℝ², ‖z‖ < ρ →
      DifferentiableAt ℝ (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) z ∧
      ‖fderiv ℝ (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) z‖ ≤ K * ‖z‖ ^ 5) :
    (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖) ∧
    (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) := by
  obtain ⟨K₁, ρ₁, hρ₁, h₁⟩ := hUd
  obtain ⟨K₂, ρ₂, hρ₂, h₂⟩ := hDd
  have h₁' : ∀ z : ℝ², ‖z‖ < ρ₁ → DifferentiableAt ℝ (fun x => U x - Map.cplx x) z ∧
      ‖fderiv ℝ (fun x => U x - Map.cplx x) z‖ ≤ K₁ * ‖z‖ ^ 1 := fun z hz => by
    rw [pow_one]; exact h₁ z hz
  have hUL : ∀ x x' : ℝ², ‖x‖ < ρ₁ → ‖x'‖ < ρ₁ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ |K₁| * max ‖x‖ ‖x'‖ * ‖x' - x‖ :=
    fun x x' hx hx' => (mvt_ball h₁' hx hx').trans_eq (by rw [pow_one])
  refine ⟨⟨2 * |K₂|, min (min ρ₁ ρ₂) (1 / (2 * |K₁| + 1)), by positivity,
    fun x x' hx hx' => ?_⟩, ⟨|K₁|, ρ₁, hρ₁, hUL⟩⟩
  have hx1 : ‖x‖ < ρ₁ := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx1' : ‖x'‖ < ρ₁ := hx'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ < ρ₂ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hx2' : ‖x'‖ < ρ₂ := hx'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hm : max ‖x‖ ‖x'‖ < 1 / (2 * |K₁| + 1) :=
    max_lt (hx.trans_le (min_le_right _ _)) (hx'.trans_le (min_le_right _ _))
  have hKm : |K₁| * max ‖x‖ ‖x'‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hm
    nlinarith [abs_nonneg K₁, le_max_left ‖x‖ ‖x'‖, norm_nonneg x]
  have hsep : ‖x' - x‖ ≤ 2 * ‖U x' - U x‖ := by
    have h3 := hUL x x' hx1 hx1'
    have h4 : ‖x' - x‖ ≤ ‖U x' - U x‖ + |K₁| * max ‖x‖ ‖x'‖ * ‖x' - x‖ :=
      calc ‖x' - x‖ = ‖(U x' - U x) - ((U x' - Map.cplx x') - (U x - Map.cplx x))‖ := by
            rw [← Map.norm_cplx, Map.cplx_sub]; congr 1; ring
        _ ≤ ‖U x' - U x‖ + ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h5 : |K₁| * max ‖x‖ ‖x'‖ * ‖x' - x‖ ≤ 1 / 2 * ‖x' - x‖ :=
      mul_le_mul_of_nonneg_right hKm (norm_nonneg _)
    linarith
  calc _ ≤ |K₂| * max ‖x‖ ‖x'‖ ^ 5 * ‖x' - x‖ := mvt_ball h₂ hx2 hx2'
    _ ≤ |K₂| * max ‖x‖ ‖x'‖ ^ 5 * (2 * ‖U x' - U x‖) := by gcongr
    _ = 2 * |K₂| * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖ := by ring

/-- **The Lipschitz hypotheses of `resonance14_fast_curve` from smoothness.** If `U − cplx` is of
class `C²` and `O(‖x‖²)`, and the remainder `R = U ∘ F − nf14 ∘ U` is of class `C⁶` and `O(‖x‖⁶)`
at `0` (the hypotheses `hUx`, `hD` of `resonance14_fast_curve`), then both Lipschitz hypotheses of
`resonance14_fast_curve` hold near `0`: the jets vanish (`D(U − cplx)(0) = 0` and
`D^j R(0) = 0`, `j = 1, …, 5`, uniqueness of the Taylor polynomial,
`iteratedFDeriv_eq_zero_of_isLittleO`), `norm_fderiv_le_of_iteratedFDeriv_eq_zero` gives
`‖D(U − cplx)(z)‖ ≤ K ‖z‖` and `‖DR(z)‖ ≤ K ‖z‖⁵` for `‖z‖ ≤ 1`, and `lipschitz_of_fderiv`
concludes. -/
@[tmio T, powerlib_foundation] theorem lipschitz_of_jet {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hU : ContDiff ℝ 2 (fun x => U x - Map.cplx x))
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hR : ContDiff ℝ 6 (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)))
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6) :
    (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖) ∧
    (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) := by
  obtain ⟨K₁, h₁⟩ := norm_fderiv_le_of_iteratedFDeriv_eq_zero (N := 1) (hU.of_le (by norm_num))
    fun j _ hj => iteratedFDeriv_eq_zero_of_isLittleO (N := 1) (hU.of_le (by norm_num))
      (hUx.trans_isLittleO (Asymptotics.isLittleO_norm_pow_norm_pow (by norm_num))) j hj
  obtain ⟨K₂, h₂⟩ := norm_fderiv_le_of_iteratedFDeriv_eq_zero (N := 5) (hR.of_le (by norm_num))
    fun j _ hj => iteratedFDeriv_eq_zero_of_isLittleO (N := 5) (hR.of_le (by norm_num))
      (hD.trans_isLittleO (Asymptotics.isLittleO_norm_pow_norm_pow (by norm_num))) j hj
  exact lipschitz_of_fderiv
    ⟨K₁, 1, one_pos, fun z hz => ⟨(hU.differentiable (by norm_num)).differentiableAt,
      by simpa using h₁ z hz.le⟩⟩
    ⟨K₂, 1, one_pos, fun z hz => ⟨(hR.differentiable (by norm_num)).differentiableAt,
      h₂ z hz.le⟩⟩

/-! ## The curve need not be differentiable -/

/-- A simple zero is a corner of `|f|`: if `f a = 0`, `f` has derivative `f'` at `a` and `|f|` is
differentiable at `a`, then `f' = 0` (the derivative of `|f|` vanishes at its minimum, and the
slopes of `|f|` are the absolute values of those of `f`). -/
@[tmio T, powerlib_foundation] private theorem deriv_eq_zero_of_differentiableAt_abs
    {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) (h0 : f a = 0)
    (hd : DifferentiableAt ℝ (fun x => |f x|) a) : f' = 0 := by
  have hD := hd.hasDerivAt
  have hmin : IsLocalMin (fun x => |f x|) a :=
    Filter.Eventually.of_forall fun x => by simp only [h0, abs_zero]; exact abs_nonneg _
  rw [hmin.hasDerivAt_eq_zero hD] at hD
  rw [hasDerivAt_iff_tendsto_slope] at hf hD
  have e : (fun x => |slope (fun x => |f x|) a x|) = fun x => |slope f a x| := by
    funext x; simp only [slope_def_field, h0, abs_zero, sub_zero, abs_div, abs_abs]
  have h2 := hD.abs
  rw [e, abs_zero] at h2
  exact abs_eq_zero.1 (tendsto_nhds_unique hf.abs h2)

/-- `t ↦ t |sin log t|` is `2`-Lipschitz on `[0, ∞)`: `t |log t' − log t| ≤ t' − t`. -/
@[tmio T, powerlib_foundation] private theorem kink_lip {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    abs (t' * |Real.sin (Real.log t')| - t * |Real.sin (Real.log t)|) ≤ 2 * (t' - t) := by
  have hs' : |Real.sin (Real.log t')| ≤ 1 := Real.abs_sin_le_one _
  have hs0 : 0 ≤ |Real.sin (Real.log t')| := abs_nonneg _
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_mul, sub_zero, abs_mul, abs_abs, sub_zero, abs_of_nonneg htt]
    nlinarith
  · have h1 : 1 ≤ t' / t := (one_le_div hpos).2 htt
    have hlog : |Real.log t' - Real.log t| ≤ t' / t - 1 := by
      rw [← Real.log_div (by linarith) hpos.ne', abs_of_nonneg (Real.log_nonneg h1)]
      exact Real.log_le_sub_one_of_pos (by linarith)
    have hss : abs (|Real.sin (Real.log t')| - |Real.sin (Real.log t)|) ≤ t' / t - 1 :=
      ((abs_abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sin_sub_sin_le _ _)).trans hlog
    have e : t' * |Real.sin (Real.log t')| - t * |Real.sin (Real.log t)| =
        (t' - t) * |Real.sin (Real.log t')| +
          t * (|Real.sin (Real.log t')| - |Real.sin (Real.log t)|) := by ring
    rw [e]
    have k1 : abs ((t' - t) * |Real.sin (Real.log t')|) ≤ t' - t := by
      rw [abs_mul, abs_abs, abs_of_nonneg (sub_nonneg.2 htt)]; nlinarith
    have k2 : |t * (|Real.sin (Real.log t')| - |Real.sin (Real.log t)|)| ≤ t' - t := by
      rw [abs_mul, abs_of_pos hpos]
      have := mul_le_mul_of_nonneg_left hss hpos.le
      have e2 : t * (t' / t - 1) = t' - t := by field_simp
      linarith
    linarith [abs_add_le ((t' - t) * |Real.sin (Real.log t')|)
      (t * (|Real.sin (Real.log t')| - |Real.sin (Real.log t)|))]

/-- The kinked profile `h u = |u| |sin log |u||` is `2`-Lipschitz on `ℝ`. -/
@[tmio T, powerlib_foundation] private theorem kink_lip_abs (u u' : ℝ) :
    abs (|u'| * |Real.sin (Real.log u')| - |u| * |Real.sin (Real.log u)|) ≤ 2 * |u' - u| := by
  rw [← Real.log_abs u, ← Real.log_abs u']
  have hab := abs_abs_sub_abs_le_abs_sub u' u
  rcases le_total |u| |u'| with h | h
  · have := kink_lip (abs_nonneg u) h
    rw [abs_of_nonneg (sub_nonneg.2 h)] at hab
    linarith
  · have := kink_lip (abs_nonneg u') h
    have hab' := abs_abs_sub_abs_le_abs_sub u u'
    rw [abs_of_nonneg (sub_nonneg.2 h)] at hab'
    rw [abs_sub_comm, abs_sub_comm u' u]
    linarith
/-- **The curve need not be differentiable** (counterexample to a `C¹` curve under the
hypotheses of `resonance14_fast_curve`). For `μ = 1`, `c₁ = d = c₂ = −1`, `e₁ = e₀ = 0`
(`Re(μ̄ c₁) = −1 < 0`, `|d| = |c₁|`, `Λ = 1 > 0`, fast half-ray `ζ = 1`) take the shear
`U x = cplx x + i u h(u)`, `u = Re cplx x`, `h u = |u| |sin log |u||`, and `F = U⁻¹ ∘ nf14 ∘ U`.
All hypotheses of `resonance14_fast_curve` hold (`U ∘ F − nf14 ∘ U = 0`; `U − cplx = O(‖x‖²)`
is Lipschitz with constant `3 max(‖x‖, ‖x'‖)`), and the real axis is invariant under `nf14`, on
which `quartic η = 0`; so `r (1 + iτ) ∈ 𝓕` for `τ = −h r`, and every `φ` describing `𝓕` across
the half-ray is `−h` near `0`. It has a corner at each `r = exp(−2πk)`: on no interval
`(0, r₂)` is `φ` differentiable. The value and Lipschitz hypotheses control `U − cplx` only to
first order; differentiability of the curve needs derivative control of `U` (and `F`) beyond
them. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_not_differentiable :
    ∃ (F : ℝ² → ℝ²) (U : ℝ² → ℂ), (conj (1 : ℂ) * -1).re < 0 ∧
      0 < r14BoundaryCoeff (-1) (-1) (-1) 0 0 ∧
      (fun x => U x - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) ∧
      (fun x => U (F x) - nf14 1 (-1) (-1) (-1) 0 0 (U x)) =O[𝓝 0] (fun x => ‖x‖ ^ 6) ∧
      F =O[𝓝 0] (fun x => ‖x‖) ∧ Continuous F ∧ Continuous U ∧
      (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
        ‖(U (F x') - nf14 1 (-1) (-1) (-1) 0 0 (U x')) -
            (U (F x) - nf14 1 (-1) (-1) (-1) 0 0 (U x))‖ ≤
          K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖) ∧
      (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
        ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) ∧
      ∀ r₁ : ℝ, 0 < r₁ → ∀ φ : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic (-(-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r)) →
        ∀ r₂ : ℝ, 0 < r₂ → ¬ DifferentiableOn ℝ φ (Set.Ioo 0 r₂) := by
  -- the kinked profile `h u = |u| |sin log |u||` and the shear `U = cplx + i u h u`
  set h : ℝ → ℝ := fun u => |u| * |Real.sin (Real.log u)| with hh
  set g : ℝ → ℝ := fun u => u * h u with hg
  have hh0 : ∀ u, 0 ≤ h u := fun u => by positivity
  have hhu : ∀ u, h u ≤ |u| := fun u => by
    have := Real.abs_sin_le_one (Real.log u)
    have := abs_nonneg u
    simp only [hh]; nlinarith
  have hglip : ∀ u u', |g u' - g u| ≤ 3 * max |u| |u'| * |u' - u| := by
    intro u u'
    have e : g u' - g u = (u' - u) * h u' + u * (h u' - h u) := by simp only [hg]; ring
    rw [e]
    have k1 : |(u' - u) * h u'| ≤ max |u| |u'| * |u' - u| := by
      rw [abs_mul, abs_of_nonneg (hh0 u'), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hhu u').trans (le_max_right _ _)) (abs_nonneg _)
    have k2 : |u * (h u' - h u)| ≤ max |u| |u'| * (2 * |u' - u|) := by
      rw [abs_mul]
      exact mul_le_mul (le_max_left _ _) (kink_lip_abs u u') (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((u' - u) * h u') (u * (h u' - h u))]
  have hgsq : ∀ u, |g u| ≤ u ^ 2 := fun u => by
    simp only [hg]
    rw [abs_mul, abs_of_nonneg (hh0 u)]
    have := mul_le_mul_of_nonneg_left (hhu u) (abs_nonneg u)
    rw [← sq_abs u, sq]; linarith
  have hhc : Continuous h := by
    refine (LipschitzWith.of_dist_le_mul fun u u' => ?_ : LipschitzWith 2 h).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    exact kink_lip_abs u' u
  have hgc : Continuous g := continuous_id.mul hhc
  have hcplx : ∀ x : ℝ², Map.cplx x = Complex.orthonormalBasisOneI.repr.symm x := fun x => by
    unfold Map.cplx; simp
  have hcc : Continuous Map.cplx := by
    have : Map.cplx = fun x => Complex.orthonormalBasisOneI.repr.symm x := funext hcplx
    rw [this]; exact Complex.orthonormalBasisOneI.repr.symm.continuous
  set U : ℝ² → ℂ := fun x => Map.cplx x + (g (Map.cplx x).re : ℂ) * Complex.I with hU
  set V : ℂ → ℝ² := fun w => Map.ofCplx (w - (g w.re : ℂ) * Complex.I) with hV
  set N : ℂ → ℂ := fun w => nf14 1 (-1) (-1) (-1) 0 0 w with hN
  set F : ℝ² → ℝ² := fun x => V (N (U x)) with hF
  have hUV : ∀ w, U (V w) = w := fun w => by
    simp only [hU, hV, Map.cplx_ofCplx]
    have : (w - (g w.re : ℂ) * Complex.I).re = w.re := by simp
    rw [this]; ring
  have hUF : ∀ x, U (F x) = N (U x) := fun x => hUV _
  have hUc : Continuous U := by
    simp only [hU]
    exact hcc.add ((Complex.continuous_ofReal.comp (hgc.comp (Complex.continuous_re.comp hcc))).mul
      continuous_const)
  have hNc : Continuous N := by simp only [hN]; unfold nf14; fun_prop
  have hVc : Continuous V := by
    simp only [hV]
    refine Complex.orthonormalBasisOneI.repr.continuous.comp ?_
    exact continuous_id.sub ((Complex.continuous_ofReal.comp (hgc.comp Complex.continuous_re)).mul
      continuous_const)
  have hUcx : ∀ x, U x - Map.cplx x = (g (Map.cplx x).re : ℂ) * Complex.I := fun x => by
    simp only [hU]; ring
  have hre : ∀ x : ℝ², |(Map.cplx x).re| ≤ ‖x‖ := fun x =>
    (Complex.abs_re_le_norm _).trans_eq (Map.norm_cplx x)
  -- real starts stay real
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
  have hgI : ∀ u : ℝ, ‖(g u : ℂ) * Complex.I‖ = |g u| := fun u => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∀ (u : ℝ) (a : ℝ), |u| ≤ a → u ^ 2 ≤ a ^ 2 := fun u a hua => by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hua 2
  -- the bounds on the plane
  have hUn : ∀ x : ℝ², ‖U x‖ ≤ ‖x‖ + ‖x‖ ^ 2 := fun x => by
    have h1 := norm_add_le (Map.cplx x) ((g (Map.cplx x).re : ℂ) * Complex.I)
    rw [Map.norm_cplx, hgI] at h1
    have h2 := (hgsq (Map.cplx x).re).trans (hsq _ _ (hre x))
    simp only [hU]; linarith
  have hVn : ∀ w : ℂ, ‖V w‖ ≤ ‖w‖ + ‖w‖ ^ 2 := fun w => by
    have h1 := norm_sub_le w ((g w.re : ℂ) * Complex.I)
    rw [hgI] at h1
    have h2 := (hgsq w.re).trans (hsq _ _ (Complex.abs_re_le_norm w))
    simp only [hV, Map.norm_ofCplx]; linarith
  have hNn : ∀ w : ℂ, ‖N w‖ ≤ ‖w‖ + 2 * ‖w‖ ^ 3 + ‖w‖ ^ 5 := fun w => by
    have e : N w = w - w ^ 2 * conj w - conj w ^ 3 - w ^ 3 * conj w ^ 2 := by
      simp only [hN, nf14]; ring
    rw [e]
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
  refine ⟨F, U, by simp, ?_, ?_, ?_, ?_, hVc.comp (hNc.comp hUc), hUc, ?_, ?_, ?_⟩
  · unfold r14BoundaryCoeff; norm_num
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [hUcx, hgI, one_mul, norm_pow, norm_norm]
    exact (hgsq _).trans (hsq _ _ (hre x))
  · have : (fun x => U (F x) - N (U x)) = fun _ => (0 : ℂ) := funext fun x => by
      rw [hUF, sub_self]
    rw [this]; exact Asymptotics.isBigO_zero _ _
  · refine Asymptotics.IsBigO.of_bound 16 (Metric.eventually_nhds_iff.2 ⟨1 / 8, by norm_num,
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
  · refine ⟨0, 1, one_pos, fun x x' _ _ => ?_⟩
    rw [hUF, hUF, sub_self, sub_self, sub_self, norm_zero]
    simp
  · refine ⟨3, 1, one_pos, fun x x' _ _ => ?_⟩
    rw [hUcx, hUcx, ← sub_mul, ← Complex.ofReal_sub, hrI]
    refine (hglip _ _).trans ?_
    have hd : |(Map.cplx x').re - (Map.cplx x).re| ≤ ‖x' - x‖ := by
      rw [← Complex.sub_re, ← Map.cplx_sub]; exact hre _
    have hm : max |(Map.cplx x).re| |(Map.cplx x').re| ≤ max ‖x‖ ‖x'‖ :=
      max_le_max (hre x) (hre x')
    have := mul_le_mul hm hd (abs_nonneg _) (by positivity)
    nlinarith
  -- the curve is the graph of `−h`, which has a corner at every `exp (−2πk)`
  intro r₁ hr₁ φ hφ r₂ hr₂ hdiff
  set ε := min (min r₁ 1) r₂ with hε
  have hε0 : 0 < ε := lt_min (lt_min hr₁ one_pos) hr₂
  have hφeq : ∀ r ∈ Set.Ioo 0 ε, φ r = -h r := by
    intro r hr
    have hr1 : r < r₁ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr1' : r ≤ 1 := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hhr : h r ≤ r := (hhu r).trans_eq (abs_of_pos hr.1)
    have hτ : -h r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [hh0 r]⟩
    refine ((hφ r ⟨hr.1, hr1⟩ (-h r) hτ).1 fun lam hlam => Filter.Eventually.of_forall
      fun j => ?_).symm
    have hst : U (Map.ofCplx ((r : ℂ) * 1 * (1 + ((-h r : ℝ) : ℂ) * Complex.I))) = (r : ℂ) := by
      simp only [hU, Map.cplx_ofCplx]
      have : ((r : ℂ) * 1 * (1 + ((-h r : ℝ) : ℂ) * Complex.I)).re = r := by simp
      rw [this]; simp only [hg]; push_cast; ring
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
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set t := Real.exp (-(k * (2 * Real.pi))) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have htε : t < ε := by
    have h1 := Real.add_one_le_exp (k * (2 * Real.pi))
    have hpi := Real.two_le_pi
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have h2 : 1 / ε < Real.exp (k * (2 * Real.pi)) := by nlinarith
    rw [ht, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hε0, ← one_div]
    exact h2
  have hd : DifferentiableAt ℝ φ t :=
    hdiff.differentiableAt (Ioo_mem_nhds ht0 (htε.trans_le (min_le_right _ _)))
  have heq : (fun x => |x * Real.sin (Real.log x)|) =ᶠ[𝓝 t] fun x => -φ x := by
    filter_upwards [Ioo_mem_nhds ht0 htε] with x hx
    rw [hφeq x hx, neg_neg, abs_mul]
  have hdab := hd.neg.congr_of_eventuallyEq heq
  have hlog : Real.log t = -(k * (2 * Real.pi)) := Real.log_exp _
  have hsin : Real.sin (Real.log t) = 0 := by
    rw [hlog, Real.sin_neg, neg_eq_zero]
    have := Real.sin_nat_mul_pi (2 * k)
    push_cast at this
    rw [← this]; ring_nf
  have hcos : Real.cos (Real.log t) = 1 := by
    rw [hlog, Real.cos_neg]; exact Real.cos_nat_mul_two_pi k
  have hder := (hasDerivAt_id' t).mul ((Real.hasDerivAt_log ht0.ne').sin)
  have h0 := deriv_eq_zero_of_differentiableAt_abs hder (by simp [hsin]) hdab
  rw [hsin, hcos, mul_zero, zero_add, one_mul, mul_inv_cancel₀ ht0.ne'] at h0
  exact one_ne_zero h0

end Curve

end powerlib.Map.StrongResonanceFastCurve
