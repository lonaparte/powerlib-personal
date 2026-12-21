import theorem.Map.StrongResonance
import theorem.Map.NeimarkSackerHigher
import theorem.Map.Wazewski

/-! # Strong resonance `1:4` on the band `|d| = |c₁|`: the fifth-order verdict

`theorem/Map/StrongResonance.lean` decides the strong resonance `1:4` (`μ = ±i`) of a planar map
by the cubic normal form `w ↦ μ w + c₁ w² w̄ + d w̄³ + O(|w|⁴)` (Arnold's conditions
`|d| ≷ |c₁|`), shows that `ℓ₁ = Re(μ̄ c₁) > 0` destabilizes for every `d`, and leaves the band
`ℓ₁ < 0`, `|d| = |c₁|` open (`Map.resonance14_equal_undecided`: two maps with the same cubic jet,
one stable, one unstable). This module finds the decisive quantity on that band and proves the
verdict.

* **The neutral ray.** In the rotating frame (`A = μ̄c₁`, `B = μ̄d`, `|A| = |B|`) the averaged
  cubic flow `ẇ = A|w|²w + B w̄³` has, besides the contracting rays (radial rate `2 Re A < 0`), the
  neutral invariant ray `A + B e^{−4iφ} = 0`, i.e. `w⁴ ∈ u₀ ℝ₊`, `u₀ = −Ā/B̄ = κ̄`, `κ = −c₁/d`;
  on it the cubic part of the map vanishes (`cub A κ w = 0` iff `S(w) = |w|⁴ − Re(κ w⁴) = 0`,
  `|cub A κ w|² = 2|A|² |w|² S(w)`, `norm_cub_sq`).
* **The decisive quantity** (`r14BoundaryCoeff`): with the fifth-order resonant terms
  `c₂ w³ w̄² + e₁ w w̄⁴ + e₀ w⁵` (normal form `nf14`),
  `Λ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄)) = Re(Ā ν)`, `ν = μ̄(c₂ + e₁ ū₀ + e₀ u₀)` the fifth-order
  rate on the neutral ray; `Λ/Re A = Re ν + (Im A/Re A) Im ν` is the radial rate plus the angular
  rate times the slope of the centre direction of the blown-up flow (the centre manifold of the
  semi-hyperbolic point of the blow-up is tilted by `O(|w|²)`).
* **The verdict** (`resonance14_boundary`): `ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0` ⇒ locally
  asymptotically stable; `Λ < 0` ⇒ unstable. The quartic form `V = |w|⁴ − Re(γ w⁴)`,
  `γ = (A − Ā)κ/(2A)` (`|γ| = |Im A|/|A| < 1`), has the cubic increment `4 ℓ₁ |w|² S(w) ≤ 0`
  (`lin_cub`), vanishing exactly on the neutral ray, and the fifth-order increment
  `4 ℓ₁ Λ |w|⁸/|c₁|²` there (`quint_ray`); off the ray the fifth-order defect
  `≤ 4(|c₂| + |e₁| + 3|e₀|) |w|⁴ |w⁴ − κ̄|w|⁴|` (`lin_quint_gen`) is absorbed by `S` since
  `|w⁴ − κ̄|w|⁴|² = 2|w|⁴ S` (`dist4_sq`, `step_stable`). For `Λ < 0` the horn `S ≤ e²|w|⁶` around
  the ray is forward invariant (`S` contracts at the rate `8 ℓ₁ |w|²`, `lin_cub_self`), `V` grows
  by `(2 ℓ₁ Λ/|c₁|²) |w|⁸` in it (`step_unstable`), and points mapped exactly onto the ray exist
  arbitrarily close to `0` (`exists_ray_point`, intermediate values). For `Λ > 0` the decay is
  at least algebraic: `‖Fᵏ y‖⁴ (1 + A k ‖y‖⁴) ≤ B ‖y‖⁴`, i.e. `‖Fᵏ y‖ = O(k^{−1/4})` (`√V`
  decreases like `t ↦ t − c t³`, `AlgebraicRate.norm_rate_of_lyapunov_pow` with `m = 2`).
* **The lower rate and the fast ray** (`resonance14_boundary`, `r14Example_fast_ray`). Besides
  the neutral ray the cubic flow has the contracting ray `A + B e^{−4iφ} = 2 Re A` (the fast ray,
  `η w⁴ ∈ ℝ₊`, `η = μ² c̄₁/d = −κĀ/A`), on which `quartic η = 2V − S` vanishes. `V − S/2` has
  zero cubic increment (`lin_cub`, `lin_cub_self`: a first integral of the cubic flow), so the
  sector `θ S ≤ V − S/2` is forward invariant and `V − (1/2 + θ/2) S ≍ |w|⁴` loses at most
  `C |w|⁸` per step on it (`step_sector`, `rate_off_fast_ray`): off every sector
  `λ S < quartic η` around the fast ray `‖y‖⁴ ≤ B ‖Fᵏ y‖⁴ (1 + B k ‖y‖⁴)`, i.e.
  `‖Fᵏ y‖ ≍ k^{−1/4}`. On a ball only `‖Fᵏ y‖ ≳ k^{−1/2}` holds, and it is sharp: the diagonal of
  `Map.r14Example μ σ` (`σ ≤ 0`) is the fast ray and decays like `k^{−1/2}`
  (`r14Example_fast_ray`), so no uniform lower bound `k^{−1/4}` exists. Conversely, in the closed
  sector `quartic η ≤ λ S` the cubic increment of `V` is `≤ −(8|ℓ₁|/(1 + λ)) |w|² V`
  (`step_fast`), so the orbits that stay in it decay like `k^{−1/2}`:
  `‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²` (`rate_in_fast_sector`). Every orbit either stays in that
  sector (rate `k^{−1/2}`) or leaves it at some `k₀` (then the rate is `k^{−1/4}` from `F^{k₀} y`,
  so `a ≤ k ‖Fᵏ y‖⁴` for all large `k`: `liminf k^{1/4} ‖Fᵏ y‖ > 0`;
  `resonance14_boundary_dichotomy`). Exactly the orbits that are eventually in every closed
  sector around the fast ray have `liminf k^{1/4} ‖Fᵏ y‖ = 0`, and they are `≍ k^{−1/2}`:
  `a ≤ k ‖Fᵏ y‖² ≤ b` for large `k` (`resonance14_boundary_dichotomy`, second part; `a`, `b` and
  the lower constant of the others are uniform on a ball, the thresholds in `k` are not).
* **Starts that stay near the fast ray exist** (`exists_stay_fast_sector`, Ważewski). In the
  coordinate `z = ξ w²` (`ξ² = μ² c̄₁/d`) the fast ray is `Im z = 0`, `2 V − S = 2 (Im z)²` and
  `|A|² S = 2 (Re (A z))²` (`fast_coord`), so in the closed off-sector region `λ S ≤ 2 V − S` one
  has `(Im z)² ≳ |w|⁴`, and a step moves `z` by `O(|w|⁴)`: the side `sign Im z` (read in the
  rotating frame) is kept there (`step_side`). On an arc across one sector the starts whose
  orbits leave on the left and those whose orbits leave on the right are disjoint open sets
  (`F`, `U` continuous), and `Map.Wazewski.exists_stay_of_exits` gives a start `y ≠ 0`, arbitrarily
  close to `0` on every segment across each fast half-ray, whose orbit stays in the sector. Near
  `0`, `𝓕` is exactly the set of starts that stay in one sector (any width), so these starts are
  in `𝓕`, and `𝓕` is tangent to the fast ray (`resonance14_boundary`,
  `resonance14_boundary_dichotomy`, third and fourth parts).
* **Instance** (`r14Example_boundary`): the maps `z ↦ μ(z − z² z̄ + z̄³ + σ z |z|⁴)` have `Λ = −σ`:
  stable for every `σ < 0`, unstable for every `σ > 0`.

Scope.
* Planar maps `F : ℝ² → ℝ²` with a coordinate `U = cplx + O(‖x‖²)` in which `F` is the normal form
  `nf14` up to `O(‖x‖⁶)`; `U` continuous for the unstable verdict; the map semantics of
  `theorem/Map/Defs.lean`. The near-identity change that brings a map with the Taylor polynomial of
  degree five to `nf14` (every quartic term and every quintic term other than `w³w̄²`, `w w̄⁴`, `w⁵`
  is nonresonant at `μ⁴ = 1`) is constructed in `theorem/Map/StrongResonanceNormalForm.lean`
  (`StrongResonanceNormalForm.resonance14_nf14_of_jet`, coefficients
  `StrongResonanceNormalForm.nf14Coeff`, verdict
  `StrongResonanceNormalForm.resonance14_boundary_of_jet`); `Λ = 0` is not decided (both verdicts
  occur with the same `nf14`: `StrongResonanceDegenerate.resonance14_boundary_zero_undecided`); for
  `Λ > 0` the rates `k^{−1/2} ≲ ‖Fᵏ y‖ ≲ k^{−1/4}` on a ball and `‖Fᵏ y‖ ≳ k^{−1/4}` off every
  sector around the fast ray, `‖Fᵏ y‖ ≲ k^{−1/2}` for the orbits that stay in such a sector
  (`resonance14_boundary`); a lower bound `k^{−1/4}` uniform on a ball is false
  (`r14Example_fast_ray`); every orbit that leaves a closed sector around the fast ray has
  `liminf k^{1/4} ‖Fᵏ y‖ > 0` (`resonance14_boundary_dichotomy`); the set `𝓕` of starts whose
  orbits are eventually in every closed sector around the fast ray is invariant
  (`F y ∈ 𝓕 ⟺ y ∈ 𝓕`), its orbits are `≍ k^{−1/2}`, and every small `y ∉ 𝓕` has
  `liminf k^{1/4} ‖Fᵏ y‖ > 0` (`resonance14_boundary_dichotomy`, second part); near `0`, `𝓕` is
  the set of starts whose orbits stay in one closed sector, so it is tangent at `0` to the fast
  ray (third part); for `F` and `U` continuous, `𝓕` meets every segment `r ζ (1 + iτ)`,
  `|τ| ≤ 1`, across each of the four fast half-rays `ℝ₊ ζ` at every small distance `r` (fourth
  part; Ważewski). Not proved from these hypotheses alone: that `𝓕` is a single curve (one point
  on each such segment): uniqueness needs the angular expansion of the difference of two orbits
  in the sector, i.e. derivative (Lipschitz) control of the remainder, while the hypotheses
  control `F` only to `O(‖x‖⁶)` in value. Under Lipschitz bounds of the remainders
  (`U ∘ F − nf14 ∘ U` with constant `O(‖x‖⁵)`, `U − cplx` with constant `O(‖x‖)`), `𝓕` meets each
  segment in exactly one point `r ζ (1 + iφ(r))`, `φ` continuous and Lipschitz, `r ↦ r φ(r)`
  `3`-Lipschitz, `|φ(r)| ≤ C r` (tangent to the half-ray at rate `O(r)`)
  (`StrongResonanceFastCurve.resonance14_fast_curve`, `theorem/Map/StrongResonanceFastCurve.lean`);
  under these hypotheses `φ` need not be differentiable
  (`StrongResonanceFastCurve.resonance14_fast_curve_not_differentiable`). No invariant circles.
* Not covered: a criterion on the band `ℓ₁ = 0`, `|d| = |c₁| > 0` (`A` imaginary: the neutral ray
  is then a double zero of the angular flow, the cubic flow has the semidefinite first integral
  `Im(A|w|⁴ + B w̄⁴)`, and the passage through the ray is decided by a principal-value balance of
  the fifth-order terms). A stable and an unstable family with the same `nf14` on that band are
  `StrongResonanceDegenerate.resonance14_lyapunov_zero_examples`
  (`theorem/Map/StrongResonanceDegenerate.lean`).
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35
(the resonance `1:4`, the conditions `|A| ≷ |B|` and the degenerate case `|A| = |B|`);
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5.4; the open band of
`theorem/Map/StrongResonance.lean` (`Map.resonance14_equal_undecided`); the Lyapunov and Chetaev
tools `Map.NeimarkSackerHigher.localAsymptoticStable_of_lyapunov_pow`,
`Map.unstable_of_add_pow_le`.

Results.
* `quartic`, `quarticLin`, `cub`, `quint`, `dist4`, `nf14` — the forms and the normal form.
* **`r14BoundaryCoeff`**, **`resonance14_boundary`** — the decisive quantity and the verdict.
* **`resonance14_boundary_dichotomy`** — every orbit stays in a closed sector around the fast ray
  or has `liminf k^{1/4} ‖Fᵏ y‖ > 0`; `liminf k^{1/4} ‖Fᵏ y‖ > 0` exactly off the orbits that are
  eventually in every such sector, and those are `≍ k^{−1/2}`; near `0` they are the orbits that
  stay in one sector (tangency); for continuous `F` and `U` they start on every segment across
  each fast half-ray at every small distance.
* **`r14Example_boundary`** — the family `Map.r14Example` decided for every `σ ≠ 0`.
* **`r14Example_fast_ray`** — its fast ray decays like `k^{−1/2}`: no uniform lower rate
  `k^{−1/4}`.

Corrections.
None: an extension (the band `ℓ₁ < 0`, `|d| = |c₁|` left open by
`theorem/Map/StrongResonance.lean`). The radial fifth-order rate `Re ν` on the neutral ray alone
does not decide (`Λ` adds the angular rate times `Im A/Re A`; numerically, maps with `Re ν < 0` and
`Λ < 0` are unstable). The matching lower bound `‖Fᵏ y‖ ≳ k^{−1/4}` on a ball, left open in an
earlier version of this module, is false (`r14Example_fast_ray`); it holds off a sector around the
fast ray (`resonance14_boundary`).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map.StrongResonanceBoundary

open Filter Topology Asymptotics ComplexConjugate

/-! ## The quartic form and its increment -/

section Quartic

/-- The quartic form `|w|⁴ − Re(γ w⁴)`. -/
def quartic (γ w : ℂ) : ℝ := ‖w‖ ^ 4 - (γ * w ^ 4).re

/-- The linear part of the increment of `quartic γ` at `w` in the direction `δ`:
`4|w|² Re(w̄ δ) − 4 Re(γ w³ δ)`. -/
def quarticLin (γ w δ : ℂ) : ℝ := 4 * ‖w‖ ^ 2 * (conj w * δ).re - 4 * (γ * w ^ 3 * δ).re

@[tmio T, powerlib_foundation] private theorem norm_sq_add_eq (w δ : ℂ) :
    ‖w + δ‖ ^ 2 = ‖w‖ ^ 2 + 2 * (conj w * δ).re + ‖δ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have : (w * conj δ).re = (conj w * δ).re := by
    rw [← Complex.conj_re (w * conj δ)]; simp [map_mul, mul_comm]
  rw [this]; ring

/-- **The quartic increment up to second order.** For `‖γ‖ ≤ 1` and `‖δ‖ ≤ ‖w‖`:
`|quartic γ (w + δ) − quartic γ w − quarticLin γ w δ| ≤ 22 |w|² |δ|²`. -/
@[tmio T, powerlib_foundation] private theorem quartic_expand {γ w δ : ℂ} (hγ : ‖γ‖ ≤ 1)
    (hδ : ‖δ‖ ≤ ‖w‖) :
    |quartic γ (w + δ) - quartic γ w - quarticLin γ w δ| ≤ 22 * ‖w‖ ^ 2 * ‖δ‖ ^ 2 := by
  set r := ‖w‖ with hr
  set n := ‖δ‖ with hn
  have hr0 : 0 ≤ r := norm_nonneg _
  have hn0 : 0 ≤ n := norm_nonneg _
  set σ := 2 * (conj w * δ).re + n ^ 2 with hσ
  have h1 : ‖w + δ‖ ^ 4 = (r ^ 2 + σ) ^ 2 := by
    rw [show ‖w + δ‖ ^ 4 = (‖w + δ‖ ^ 2) ^ 2 by ring, norm_sq_add_eq]; ring
  have hX : (w + δ) ^ 4 = w ^ 4 + 4 * w ^ 3 * δ + δ ^ 2 * (6 * w ^ 2 + 4 * w * δ + δ ^ 2) := by
    ring
  have hre : |(conj w * δ).re| ≤ r * n := by
    have := Complex.abs_re_le_norm (conj w * δ)
    rwa [norm_mul, Complex.norm_conj] at this
  have hσb : |σ| ≤ 3 * r * n := by
    have hnn : n ^ 2 ≤ r * n := by nlinarith
    rw [hσ, abs_le]; constructor <;> nlinarith [abs_le.mp hre]
  have hY : |(γ * (δ ^ 2 * (6 * w ^ 2 + 4 * w * δ + δ ^ 2))).re| ≤ 11 * r ^ 2 * n ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h6 : ‖6 * w ^ 2 + 4 * w * δ + δ ^ 2‖ ≤ 11 * r ^ 2 := by
      calc ‖6 * w ^ 2 + 4 * w * δ + δ ^ 2‖ ≤ ‖6 * w ^ 2‖ + ‖4 * w * δ‖ + ‖δ ^ 2‖ :=
            norm_add₃_le
        _ = 6 * r ^ 2 + 4 * r * n + n ^ 2 := by
            simp only [norm_mul, norm_pow, hr, hn]; norm_num
        _ ≤ 11 * r ^ 2 := by nlinarith
    calc ‖γ‖ * (n ^ 2 * ‖6 * w ^ 2 + 4 * w * δ + δ ^ 2‖) ≤ 1 * (n ^ 2 * (11 * r ^ 2)) := by
          gcongr
      _ = 11 * r ^ 2 * n ^ 2 := by ring
  have e : quartic γ (w + δ) - quartic γ w - quarticLin γ w δ =
      2 * r ^ 2 * n ^ 2 + σ ^ 2 - (γ * (δ ^ 2 * (6 * w ^ 2 + 4 * w * δ + δ ^ 2))).re := by
    have hre4 : (γ * (w + δ) ^ 4).re = (γ * w ^ 4).re + 4 * (γ * w ^ 3 * δ).re +
        (γ * (δ ^ 2 * (6 * w ^ 2 + 4 * w * δ + δ ^ 2))).re := by
      have : γ * (w + δ) ^ 4 = γ * w ^ 4 + ((4 : ℝ) : ℂ) * (γ * w ^ 3 * δ) +
          γ * (δ ^ 2 * (6 * w ^ 2 + 4 * w * δ + δ ^ 2)) := by rw [hX]; push_cast; ring
      rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
    simp only [quartic, quarticLin]
    rw [h1, hre4, ← hr, hσ]; ring
  rw [e]
  have hσ2 : σ ^ 2 ≤ 9 * r ^ 2 * n ^ 2 := by
    have := sq_le_sq' (abs_le.mp hσb).1 (abs_le.mp hσb).2
    nlinarith
  rw [abs_le]; constructor <;> nlinarith [abs_le.mp hY, sq_nonneg σ]

/-- `quartic` is invariant under a rotation by a fourth root of unity. -/
@[tmio T, powerlib_foundation] private theorem quartic_rot {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (γ z : ℂ) : quartic γ (μ * z) = quartic γ z := by
  simp only [quartic, norm_mul, hμ, one_mul, mul_pow, h4]

/-- `|quarticLin γ w δ| ≤ 8 |w|³ |δ|` for `‖γ‖ ≤ 1`. -/
@[tmio T, powerlib_foundation] private theorem quarticLin_le {γ w δ : ℂ} (hγ : ‖γ‖ ≤ 1) :
    |quarticLin γ w δ| ≤ 8 * ‖w‖ ^ 3 * ‖δ‖ := by
  have h1 := Complex.abs_re_le_norm (conj w * δ)
  have h2 := Complex.abs_re_le_norm (γ * w ^ 3 * δ)
  rw [norm_mul, Complex.norm_conj] at h1
  rw [norm_mul, norm_mul, norm_pow] at h2
  have h3 : ‖γ‖ * ‖w‖ ^ 3 * ‖δ‖ ≤ ‖w‖ ^ 3 * ‖δ‖ := by
    have := mul_le_mul_of_nonneg_right hγ (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 3 * ‖δ‖)
    linarith
  simp only [quarticLin]
  rw [abs_le]; constructor <;> nlinarith [abs_le.mp h1, abs_le.mp h2, norm_nonneg w]

@[tmio T, powerlib_foundation] private theorem quarticLin_add (γ w δ ε : ℂ) :
    quarticLin γ w (δ + ε) = quarticLin γ w δ + quarticLin γ w ε := by
  simp only [quarticLin, mul_add, Complex.add_re]; ring

end Quartic

/-! ## The normal form at `1:4` in the rotating frame -/

section NormalForm

/-- The cubic part of the `1:4` normal form in the rotating frame, `A w² w̄ + B w̄³` with
`B = −A κ̄` (`|B| = |A|`; `κ = −A/B`, `|κ| = 1`). -/
def cub (A κ w : ℂ) : ℂ := A * w ^ 2 * conj w - A * conj κ * conj w ^ 3

/-- The resonant quintic part of the `1:4` normal form in the rotating frame,
`p w³ w̄² + q w w̄⁴ + s w⁵`. -/
def quint (p q s w : ℂ) : ℂ := p * w ^ 3 * conj w ^ 2 + q * w * conj w ^ 4 + s * w ^ 5

/-- The distance `|w⁴ − κ̄ |w|⁴|` of `w⁴` from the neutral ray `w⁴ ∈ κ̄ ℝ₊`. -/
def dist4 (κ w : ℂ) : ℝ := ‖w ^ 4 - conj κ * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2‖

@[tmio T, powerlib_foundation] private theorem cplx_normSq (w : ℂ) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[tmio T, powerlib_foundation] private theorem quartic_cplx (κ w : ℂ) :
    ((2 * quartic κ w : ℝ) : ℂ) = 2 * (w * conj w) ^ 2 - (κ * w ^ 4 + conj κ * conj w ^ 4) := by
  have h := Complex.add_conj (κ * w ^ 4)
  simp only [map_mul, map_pow] at h
  rw [h, ← cplx_normSq]; simp only [quartic]; push_cast; ring

@[tmio T, powerlib_foundation] private theorem quarticLin_cplx (γ w δ : ℂ) :
    ((2 * quarticLin γ w δ : ℝ) : ℂ) = 4 * (w * conj w) * (conj w * δ + w * conj δ) -
      4 * (γ * w ^ 3 * δ + conj γ * conj w ^ 3 * conj δ) := by
  have h1 := Complex.add_conj (conj w * δ)
  have h2 := Complex.add_conj (γ * w ^ 3 * δ)
  simp only [map_mul, map_pow, Complex.conj_conj] at h1 h2
  rw [h1, h2, ← cplx_normSq]; simp only [quarticLin]; push_cast; ring

variable {A κ γ p q s : ℂ}

/-- **The cubic increment of the quartic Lyapunov form.** With `2Aγ = (A − Ā)κ`:
`quarticLin γ w (cub A κ w) = 4 Re(A) |w|² S(w)`, `S = quartic κ`. -/
@[tmio T, powerlib_foundation] private theorem lin_cub (hA : A ≠ 0)
    (hγ : 2 * A * γ = (A - conj A) * κ) (w : ℂ) :
    quarticLin γ w (cub A κ w) = 4 * A.re * ‖w‖ ^ 2 * quartic κ w := by
  have hγc : 2 * conj A * conj γ = (conj A - A) * conj κ := by
    have := congrArg conj hγ; simpa [map_mul, map_sub, map_ofNat] using this
  have hAc : (2 * A * conj A : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hA) ((map_ne_zero _).mpr hA)
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hAc
  have e1 := quarticLin_cplx γ w (cub A κ w)
  have e2 := quartic_cplx κ w
  have e3 := Complex.add_conj A
  have e4 := cplx_normSq w
  calc 2 * A * conj A * ((quarticLin γ w (cub A κ w) : ℝ) : ℂ) =
        A * conj A * ((2 * quarticLin γ w (cub A κ w) : ℝ) : ℂ) := by push_cast; ring
    _ = A * conj A * 2 * ((2 * A.re : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) *
          ((2 * quartic κ w : ℝ) : ℂ) := by
        rw [e1, ← e3, e4, e2]
        simp only [cub, map_sub, map_mul, map_pow, Complex.conj_conj]
        linear_combination (-2 * A * conj w * conj A * w ^ 3 *
          (-(conj w) ^ 2 * conj κ + w ^ 2)) * hγ +
          (2 * A * conj w ^ 3 * conj A * w * (-(conj w) ^ 2 + κ * w ^ 2)) * hγc
    _ = 2 * A * conj A * ((4 * A.re * ‖w‖ ^ 2 * quartic κ w : ℝ) : ℂ) := by push_cast; ring

/-- **The cubic increment of the distance form.** `quarticLin κ w (cub A κ w) = 8 Re(A) |w|² S(w)`
for `|κ| = 1`. -/
@[tmio T, powerlib_foundation] private theorem lin_cub_self (hk : κ * conj κ = 1) (w : ℂ) :
    quarticLin κ w (cub A κ w) = 8 * A.re * ‖w‖ ^ 2 * quartic κ w := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have e1 := quarticLin_cplx κ w (cub A κ w)
  have e2 := quartic_cplx κ w
  have e3 := Complex.add_conj A
  have e4 := cplx_normSq w
  calc 2 * ((quarticLin κ w (cub A κ w) : ℝ) : ℂ) =
        ((2 * quarticLin κ w (cub A κ w) : ℝ) : ℂ) := by push_cast; ring
    _ = 4 * ((2 * A.re : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) * ((2 * quartic κ w : ℝ) : ℂ) := by
        rw [e1, ← e3, e4, e2]
        simp only [cub, map_sub, map_mul, map_pow, Complex.conj_conj]
        linear_combination (4 * conj w ^ 3 * w ^ 3 * (A + conj A)) * hk
    _ = 2 * ((8 * A.re * ‖w‖ ^ 2 * quartic κ w : ℝ) : ℂ) := by push_cast; ring

/-- **The size of the cubic part.** `|cub A κ w|² = 2 |A|² |w|² S(w)` for `|κ| = 1`. -/
@[tmio T, powerlib_foundation] private theorem norm_cub_sq (hk : κ * conj κ = 1) (w : ℂ) :
    ‖cub A κ w‖ ^ 2 = 2 * ‖A‖ ^ 2 * ‖w‖ ^ 2 * quartic κ w := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have e2 := quartic_cplx κ w
  calc 2 * ((‖cub A κ w‖ ^ 2 : ℝ) : ℂ) = 2 * (cub A κ w * conj (cub A κ w)) := by
        rw [cplx_normSq]
    _ = 2 * (A * conj A) * (w * conj w) * ((2 * quartic κ w : ℝ) : ℂ) := by
        rw [e2]
        simp only [cub, map_sub, map_mul, map_pow, Complex.conj_conj]
        linear_combination (2 * A * conj w ^ 3 * conj A * w ^ 3) * hk
    _ = 2 * ((2 * ‖A‖ ^ 2 * ‖w‖ ^ 2 * quartic κ w : ℝ) : ℂ) := by
        rw [← cplx_normSq, ← cplx_normSq]; push_cast; ring

/-- **The distance to the neutral ray.** `dist4 κ w ² = 2 |w|⁴ S(w)` for `|κ| = 1`. -/
@[tmio T, powerlib_foundation] private theorem dist4_sq (hk : κ * conj κ = 1) (w : ℂ) :
    dist4 κ w ^ 2 = 2 * ‖w‖ ^ 4 * quartic κ w := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  have e2 := quartic_cplx κ w
  calc 2 * ((dist4 κ w ^ 2 : ℝ) : ℂ) = 2 * ((w ^ 4 - conj κ * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2) *
        conj (w ^ 4 - conj κ * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)) := by rw [dist4, cplx_normSq]
    _ = 2 * (w * conj w) ^ 2 * ((2 * quartic κ w : ℝ) : ℂ) := by
        rw [e2]
        simp only [map_sub, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
        rw [cplx_normSq]
        linear_combination (2 * conj w ^ 4 * w ^ 4) * hk
    _ = 2 * ((2 * ‖w‖ ^ 4 * quartic κ w : ℝ) : ℂ) := by
        rw [← cplx_normSq]; push_cast; ring

/-- **The quintic increment, up to the distance from the neutral ray.** For `|κ| = 1`,
`‖γ‖ ≤ 1`: `quarticLin γ w (quint p q s w)` differs from its value on the ray,
`Re(4|w|⁸ (1 − γκ̄) ν)`, `ν = p + qκ + sκ̄`, by at most `4(|p| + |q| + 3|s|) |w|⁴ dist4 κ w`. -/
@[tmio T, powerlib_foundation] private theorem lin_quint_gen (hk : κ * conj κ = 1) (hγ : ‖γ‖ ≤ 1)
    (w : ℂ) :
    |quarticLin γ w (quint p q s w) - (4 * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 4 * (1 - γ * conj κ) *
        (p + q * κ + s * conj κ)).re| ≤
      4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * ‖w‖ ^ 4 * dist4 κ w := by
  set ρc : ℂ := ((‖w‖ ^ 2 : ℝ) : ℂ) with hρc
  set X : ℂ := w ^ 4 - conj κ * ρc ^ 2 with hX
  set Err : ℂ := 4 * ρc ^ 2 * (q * conj X + s * X) -
    4 * γ * (p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2)) with hErr
  have hZ : quarticLin γ w (quint p q s w) = (((4 * ‖w‖ ^ 2 : ℝ) : ℂ) * (conj w * quint p q s w) -
      ((4 : ℝ) : ℂ) * (γ * w ^ 3 * quint p q s w)).re := by
    simp only [quarticLin, Complex.sub_re, Complex.re_ofReal_mul]
  have hid : ((4 * ‖w‖ ^ 2 : ℝ) : ℂ) * (conj w * quint p q s w) -
      ((4 : ℝ) : ℂ) * (γ * w ^ 3 * quint p q s w) =
      4 * ρc ^ 4 * (1 - γ * conj κ) * (p + q * κ + s * conj κ) + Err := by
    have hc : ρc = w * conj w := cplx_normSq w
    simp only [hErr, hX, quint, map_sub, map_mul, map_pow, Complex.conj_conj, hρc,
      Complex.conj_ofReal]
    rw [Complex.ofReal_mul, ← hρc, hc, Complex.ofReal_ofNat]
    linear_combination (4 * conj w ^ 4 * γ * q * w ^ 4) * hk
  have hκn : ‖conj κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    rw [Complex.norm_conj]; nlinarith [norm_nonneg κ]
  have hρn : ‖ρc‖ = ‖w‖ ^ 2 := by
    rw [hρc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hY : ‖w ^ 4 + conj κ * ρc ^ 2‖ ≤ 2 * ‖w‖ ^ 4 := by
    calc ‖w ^ 4 + conj κ * ρc ^ 2‖ ≤ ‖w ^ 4‖ + ‖conj κ * ρc ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖w‖ ^ 4 := by rw [norm_mul, norm_pow, norm_pow, hκn, hρn]; ring
  have hE : ‖Err‖ ≤ 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * ‖w‖ ^ 4 * ‖X‖ := by
    have h1 : ‖4 * ρc ^ 2 * (q * conj X + s * X)‖ ≤ 4 * ‖w‖ ^ 4 * ((‖q‖ + ‖s‖) * ‖X‖) := by
      rw [norm_mul, norm_mul, norm_pow, hρn]
      have : ‖q * conj X + s * X‖ ≤ (‖q‖ + ‖s‖) * ‖X‖ := by
        calc ‖q * conj X + s * X‖ ≤ ‖q * conj X‖ + ‖s * X‖ := norm_add_le _ _
          _ = (‖q‖ + ‖s‖) * ‖X‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring
      calc ‖(4 : ℂ)‖ * (‖w‖ ^ 2) ^ 2 * ‖q * conj X + s * X‖ =
            4 * ‖w‖ ^ 4 * ‖q * conj X + s * X‖ := by
              rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]; ring
        _ ≤ 4 * ‖w‖ ^ 4 * ((‖q‖ + ‖s‖) * ‖X‖) := by gcongr
    have h2 : ‖4 * γ * (p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2))‖ ≤
        4 * ‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖) := by
      have h3 : ‖p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2)‖ ≤
          ‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖) := by
        calc ‖p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2)‖ ≤
              ‖p * ρc ^ 2 * X‖ + ‖s * X * (w ^ 4 + conj κ * ρc ^ 2)‖ := norm_add_le _ _
          _ ≤ ‖p‖ * ‖w‖ ^ 4 * ‖X‖ + ‖s‖ * ‖X‖ * (2 * ‖w‖ ^ 4) := by
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hρn]
              gcongr
              exact le_of_eq (by ring)
          _ = ‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖) := by ring
      rw [norm_mul, norm_mul]
      calc ‖(4 : ℂ)‖ * ‖γ‖ * ‖p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2)‖ ≤
            4 * 1 * (‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖)) := by
              rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
              gcongr
        _ = 4 * ‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖) := by ring
    calc ‖Err‖ ≤ ‖4 * ρc ^ 2 * (q * conj X + s * X)‖ +
          ‖4 * γ * (p * ρc ^ 2 * X + s * X * (w ^ 4 + conj κ * ρc ^ 2))‖ := norm_sub_le _ _
      _ ≤ 4 * ‖w‖ ^ 4 * ((‖q‖ + ‖s‖) * ‖X‖) + 4 * ‖w‖ ^ 4 * ((‖p‖ + 2 * ‖s‖) * ‖X‖) :=
          add_le_add h1 h2
      _ = 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * ‖w‖ ^ 4 * ‖X‖ := by ring
  rw [hZ, hid, Complex.add_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans hE

/-- The value of the quintic increment on the ray, for the Lyapunov form: with `2Aγ = (A − Ā)κ`,
`|κ| = 1`, `Re(4|w|⁸ (1 − γκ̄) ν) = 4 Re(A) Re(Ā ν) |w|⁸ / |A|²`. -/
@[tmio T, powerlib_foundation] private theorem quint_ray (hA : A ≠ 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (w : ℂ) :
    (4 * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 4 * (1 - γ * conj κ) * (p + q * κ + s * conj κ)).re =
      4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 * ‖w‖ ^ 8 := by
  have hA2 : (‖A‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 1 - γ * conj κ = ((A.re / ‖A‖ ^ 2 : ℝ) : ℂ) * conj A := by
    have hAc : ((‖A‖ ^ 2 : ℝ) : ℂ) = A * conj A := cplx_normSq A
    have hre : ((A.re : ℝ) : ℂ) = (A + conj A) / 2 := Complex.re_eq_add_conj A
    have hAc0 : A * conj A ≠ 0 := mul_ne_zero hA ((map_ne_zero _).mpr hA)
    have hAb : conj A ≠ 0 := (map_ne_zero _).mpr hA
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hA : (2 * A : ℂ) ≠ 0)
    rw [Complex.ofReal_div, hAc, hre]
    have e1 : 2 * A * (1 - γ * conj κ) = A + conj A := by
      linear_combination (-(conj κ)) * hγ - (A - conj A) * hk
    have e2 : 2 * A * ((A + conj A) / 2 / (A * conj A) * conj A) = A + conj A := by
      field_simp
    rw [e1, e2]
  rw [h1]
  have e : 4 * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 4 * (((A.re / ‖A‖ ^ 2 : ℝ) : ℂ) * conj A) *
      (p + q * κ + s * conj κ) = ((4 * A.re / ‖A‖ ^ 2 * ‖w‖ ^ 8 : ℝ) : ℂ) *
        (conj A * (p + q * κ + s * conj κ)) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]; ring

end NormalForm

/-! ## One step of the normal form -/

section Step

variable {A κ γ p q s : ℂ}

@[tmio T, powerlib_foundation] private theorem norm_cub_le (hk : κ * conj κ = 1) (w : ℂ) :
    ‖cub A κ w‖ ≤ 2 * ‖A‖ * ‖w‖ ^ 3 := by
  have hκn : ‖conj κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    rw [Complex.norm_conj]; nlinarith [norm_nonneg κ]
  calc ‖cub A κ w‖ ≤ ‖A * w ^ 2 * conj w‖ + ‖A * conj κ * conj w ^ 3‖ := norm_sub_le _ _
    _ = 2 * ‖A‖ * ‖w‖ ^ 3 := by
      simp only [norm_mul, norm_pow, Complex.norm_conj, hκn]; ring

@[tmio T, powerlib_foundation] private theorem norm_quint_le (w : ℂ) :
    ‖quint p q s w‖ ≤ (‖p‖ + ‖q‖ + ‖s‖) * ‖w‖ ^ 5 := by
  calc ‖quint p q s w‖ ≤ ‖p * w ^ 3 * conj w ^ 2‖ + ‖q * w * conj w ^ 4‖ + ‖s * w ^ 5‖ :=
        norm_add₃_le
    _ = (‖p‖ + ‖q‖ + ‖s‖) * ‖w‖ ^ 5 := by
      simp only [norm_mul, norm_pow, Complex.norm_conj]; ring

@[tmio T, powerlib_foundation] private theorem quartic_bounds {γ : ℂ} (w : ℂ) :
    (1 - ‖γ‖) * ‖w‖ ^ 4 ≤ quartic γ w ∧ quartic γ w ≤ (1 + ‖γ‖) * ‖w‖ ^ 4 := by
  have := Complex.abs_re_le_norm (γ * w ^ 4)
  rw [norm_mul, norm_pow] at this
  simp only [quartic]
  constructor <;> nlinarith [(abs_le.mp this).1, (abs_le.mp this).2]

/-- `M r⁴ D ≤ t r² S + M² r¹⁰/(2t)` when `D² = 2 r⁴ S` (`t > 0`). -/
@[tmio T, powerlib_foundation] private theorem amgm_dist {t M r D S : ℝ} (ht : 0 < t)
    (hr : 0 ≤ r) (hD2 : D ^ 2 = 2 * r ^ 4 * S) :
    M * r ^ 4 * D ≤ t * r ^ 2 * S + M ^ 2 * r ^ 10 / (2 * t) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]; simp
  · have hpos : 0 < 2 * t * r ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    have e : 2 * t * r ^ 2 * (t * r ^ 2 * S + M ^ 2 * r ^ 10 / (2 * t)) =
        t ^ 2 * D ^ 2 + M ^ 2 * r ^ 12 := by rw [hD2]; field_simp
    rw [e]
    nlinarith [sq_nonneg (t * D - M * r ^ 6)]

/-- **The one-step estimates.** Let `|κ| = 1`, `2Aγ = (A − Ā)κ`, `‖γ‖ ≤ 1`, and let
`δ = cub A κ w + quint p q s w + R` with `‖R‖ ≤ K |w|⁶`, `|w| = r ≤ 1`,
`r² (2|A| + P + K) ≤ 1` (`P = |p| + |q| + |s|`). With `S = quartic κ w`, `D = dist4 κ w`,
`Q₀ = 4 Re(A) Re(Ā ν)/|A|²`, `ν = p + qκ + sκ̄`, `M = 4(|p| + |q| + 3|s|)`,
`E = M r⁴ D + 8K r⁹ + 22 r² (4|A|² r² S + 2(P + K)² r¹⁰)`:
* `|quartic γ (w + δ) − quartic γ w − 4 Re(A) r² S − Q₀ r⁸| ≤ E`;
* `quartic κ (w + δ) ≤ S + 8 Re(A) r² S + E`;
* `|w + δ|² ≥ r² − 2|A| D − 2(P + K) r⁶`. -/
@[tmio T, powerlib_foundation] private theorem step_bounds (hA : A ≠ 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K) {w δ : ℂ}
    (hr1 : ‖w‖ ≤ 1)
    (hr2 : ‖w‖ ^ 2 * (2 * ‖A‖ + (‖p‖ + ‖q‖ + ‖s‖) + K) ≤ 1)
    (hR : ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6) :
    |quartic γ (w + δ) - quartic γ w - 4 * A.re * ‖w‖ ^ 2 * quartic κ w -
        4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 * ‖w‖ ^ 8| ≤
      4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * ‖w‖ ^ 4 * dist4 κ w + 8 * K * ‖w‖ ^ 9 +
        22 * ‖w‖ ^ 2 * (4 * ‖A‖ ^ 2 * ‖w‖ ^ 2 * quartic κ w +
          2 * ((‖p‖ + ‖q‖ + ‖s‖) + K) ^ 2 * ‖w‖ ^ 10) ∧
    quartic κ (w + δ) ≤ quartic κ w + 8 * A.re * ‖w‖ ^ 2 * quartic κ w +
      (4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * ‖w‖ ^ 4 * dist4 κ w + 8 * K * ‖w‖ ^ 9 +
        22 * ‖w‖ ^ 2 * (4 * ‖A‖ ^ 2 * ‖w‖ ^ 2 * quartic κ w +
          2 * ((‖p‖ + ‖q‖ + ‖s‖) + K) ^ 2 * ‖w‖ ^ 10)) ∧
    ‖w‖ ^ 2 - 2 * ‖A‖ * dist4 κ w - 2 * ((‖p‖ + ‖q‖ + ‖s‖) + K) * ‖w‖ ^ 6 ≤ ‖w + δ‖ ^ 2 := by
  set r := ‖w‖ with hr
  set P := ‖p‖ + ‖q‖ + ‖s‖ with hP
  set S := quartic κ w with hS
  set D := dist4 κ w with hD
  set R := δ - cub A κ w - quint p q s w with hRdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hP0 : 0 ≤ P := by positivity
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  have hδ : δ = cub A κ w + (quint p q s w + R) := by rw [hRdef]; ring
  have hD2 : D ^ 2 = 2 * r ^ 4 * S := dist4_sq hk w
  have hS0 : 0 ≤ S := by
    have : 0 ≤ D ^ 2 := sq_nonneg _
    rcases (eq_or_lt_of_le hr0) with h | h
    · rw [hS, quartic, ← hr, ← h]
      have hw : w = 0 := norm_eq_zero.mp h.symm
      simp [hw]
    · nlinarith [pow_pos h 4]
  have hD0 : 0 ≤ D := norm_nonneg _
  have hcub := norm_cub_le (A := A) hk w
  have hcub2 : ‖cub A κ w‖ ^ 2 = 2 * ‖A‖ ^ 2 * r ^ 2 * S := norm_cub_sq hk w
  have hquint := norm_quint_le (p := p) (q := q) (s := s) w
  have hr5 : r ^ 6 ≤ r ^ 5 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hQR : ‖quint p q s w + R‖ ≤ (P + K) * r ^ 5 := by
    calc ‖quint p q s w + R‖ ≤ ‖quint p q s w‖ + ‖R‖ := norm_add_le _ _
      _ ≤ P * r ^ 5 + K * r ^ 5 := add_le_add hquint (hR.trans (by gcongr))
      _ = (P + K) * r ^ 5 := by ring
  have hδn2 : ‖δ‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10 := by
    have h1 : ‖δ‖ ≤ ‖cub A κ w‖ + ‖quint p q s w + R‖ := by rw [hδ]; exact norm_add_le _ _
    have h2 : ‖δ‖ ^ 2 ≤ 2 * ‖cub A κ w‖ ^ 2 + 2 * ‖quint p q s w + R‖ ^ 2 := by
      nlinarith [sq_nonneg (‖cub A κ w‖ - ‖quint p q s w + R‖), norm_nonneg δ]
    have h3 : ‖quint p q s w + R‖ ^ 2 ≤ ((P + K) * r ^ 5) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hQR 2
    nlinarith
  have hδw : ‖δ‖ ≤ r := by
    have h1 : ‖δ‖ ≤ ‖cub A κ w‖ + ‖quint p q s w + R‖ := by rw [hδ]; exact norm_add_le _ _
    have h3 : r ^ 5 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
    have : ‖δ‖ ≤ r * (r ^ 2 * (2 * ‖A‖ + P + K)) := by
      calc ‖δ‖ ≤ 2 * ‖A‖ * r ^ 3 + (P + K) * r ^ 5 := h1.trans (add_le_add hcub hQR)
        _ ≤ 2 * ‖A‖ * r ^ 3 + (P + K) * r ^ 3 := by gcongr
        _ = r * (r ^ 2 * (2 * ‖A‖ + P + K)) := by ring
    calc ‖δ‖ ≤ r * (r ^ 2 * (2 * ‖A‖ + P + K)) := this
      _ ≤ r * 1 := by gcongr
      _ = r := mul_one r
  -- the linear parts
  have hlin : ∀ g : ℂ, quarticLin g w δ = quarticLin g w (cub A κ w) +
      quarticLin g w (quint p q s w) + quarticLin g w R := fun g => by
    rw [hδ, quarticLin_add, quarticLin_add]; ring
  have hlinR : ∀ g : ℂ, ‖g‖ ≤ 1 → |quarticLin g w R| ≤ 8 * K * r ^ 9 := fun g hg => by
    refine (quarticLin_le hg).trans ?_
    calc 8 * r ^ 3 * ‖R‖ ≤ 8 * r ^ 3 * (K * r ^ 6) := by gcongr
      _ = 8 * K * r ^ 9 := by ring
  have hEV := quartic_expand hγn hδw
  have hES := quartic_expand (le_of_eq hκn) hδw
  have hqγ := lin_quint_gen (p := p) (q := q) (s := s) hk hγn w
  have hqκ := lin_quint_gen (p := p) (q := q) (s := s) hk (le_of_eq hκn) w
  rw [quint_ray hA hk hγ w] at hqγ
  have hray : (4 * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 4 * (1 - κ * conj κ) *
      (p + q * κ + s * conj κ)).re = 0 := by rw [hk, sub_self, mul_zero, zero_mul,
        Complex.zero_re]
  rw [hray, sub_zero] at hqκ
  have hc1 := lin_cub hA hγ w
  have hc2 := lin_cub_self (A := A) hk w
  have hR1 := hlinR γ hγn
  have hR2 := hlinR κ (le_of_eq hκn)
  rw [hlin] at hEV hES
  rw [← hr] at hEV hES hc1 hc2 hqγ hqκ
  have hE22 : 22 * r ^ 2 * ‖δ‖ ^ 2 ≤ 22 * r ^ 2 *
      (4 * ‖A‖ ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10) := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at hEV hqγ hR1 ⊢
    constructor <;> linarith [hEV.1, hEV.2, hqγ.1, hqγ.2, hR1.1, hR1.2]
  · rw [abs_le] at hES hqκ hR2
    linarith [hES.1, hES.2, hqκ.1, hqκ.2, hR2.1, hR2.2]
  · -- `|w + δ|² = r² + 2 Re(w̄ δ) + |δ|²`
    have hsplit : (conj w * δ).re = (conj w * cub A κ w).re +
        (conj w * (quint p q s w + R)).re := by rw [hδ, mul_add, Complex.add_re]
    rw [norm_sq_add_eq, hsplit, ← hr]
    have h1 : |(conj w * cub A κ w).re| ≤ ‖A‖ * D := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj, ← hr]
      have h2 : (r * ‖cub A κ w‖) ^ 2 = (‖A‖ * D) ^ 2 := by
        rw [mul_pow, hcub2, mul_pow, hD2]; ring
      exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h2
    have h2 : |(conj w * (quint p q s w + R)).re| ≤ (P + K) * r ^ 6 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, ← hr]
      calc r * ‖quint p q s w + R‖ ≤ r * ((P + K) * r ^ 5) := by gcongr
        _ = (P + K) * r ^ 6 := by ring
    rw [abs_le] at h1 h2
    have := sq_nonneg ‖δ‖
    linarith [h1.1, h2.1]

set_option maxHeartbeats 1000000 in
/-- **The stable step.** In the setting of `step_bounds` with `Re(A) < 0` and `Q₀ < 0`, there is
`r₁ ∈ (0, 1]` with `quartic γ (w + δ) ≤ quartic γ w + (Q₀/2) |w|⁸` for `|w| ≤ r₁`. -/
@[tmio T, powerlib_foundation] private theorem step_stable (hA : A.re < 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hQ : 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 < 0) :
    ∃ r₁ > 0, r₁ ≤ 1 ∧ ∀ w δ : ℂ, ‖w‖ ≤ r₁ →
      ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6 →
      quartic γ (w + δ) ≤ quartic γ w +
        4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 / 2 * ‖w‖ ^ 8 := by
  set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
  set t := -A.re with ht
  have ht0 : 0 < t := by linarith
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hA; exact lt_irrefl _ hA
  set P := ‖p‖ + ‖q‖ + ‖s‖ with hP
  set M := 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) with hM
  set C := M ^ 2 / (2 * t) + 8 * K + 44 * (P + K) ^ 2 with hC
  have hP0 : 0 ≤ P := by positivity
  have hC0 : 0 ≤ C := by positivity
  set a := ‖A‖ with ha
  refine ⟨min (min 1 (1 / (2 * a + P + K + 1))) (min (3 * t / (88 * a ^ 2 + 1))
    ((-Q / 2) / (C + 1))), lt_min (lt_min one_pos (by positivity))
      (lt_min (by positivity) (div_pos (by linarith) (by positivity))),
    (min_le_left _ _).trans (min_le_left _ _),
    fun w δ hw hR => ?_⟩
  set r := ‖w‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / (2 * a + P + K + 1) := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ 3 * t / (88 * a ^ 2 + 1) := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ (-Q / 2) / (C + 1) := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : r ^ 2 ≤ r := by nlinarith
  have hsmall : r ^ 2 * (2 * a + P + K) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hr2
    have : r ^ 2 * (2 * a + P + K) ≤ r * (2 * a + P + K + 1) := by
      have : 0 ≤ 2 * a + P + K := by positivity
      nlinarith
    linarith
  obtain ⟨hV, -, -⟩ := step_bounds hA0 hk hγ hγn hK (w := w) (δ := δ) hr1 hsmall hR
  rw [← hQdef, ← hr, ← ha] at hV
  set S := quartic κ w with hS
  set D := dist4 κ w with hD
  have hS0 : 0 ≤ S := by
    have := (quartic_bounds (γ := κ) w).1
    have hκn : ‖κ‖ = 1 := by
      have h1 : ‖κ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
      nlinarith [norm_nonneg κ]
    rw [hκn, sub_self, zero_mul] at this; exact this
  have hD2 : D ^ 2 = 2 * r ^ 4 * S := dist4_sq hk w
  have hMD := amgm_dist (M := M) ht0 hr0 hD2
  have h88 : 88 * a ^ 2 * r ^ 2 ≤ 3 * t := by
    rw [le_div_iff₀ (by positivity)] at hr3
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 88 * a ^ 2)
    have : 88 * a ^ 2 * r ^ 2 ≤ r * (88 * a ^ 2 + 1) := by linarith
    linarith
  have hS1 : 88 * a ^ 2 * r ^ 4 * S ≤ 3 * t * r ^ 2 * S := by
    have := mul_le_mul_of_nonneg_right h88 (by positivity : 0 ≤ r ^ 2 * S)
    linarith
  have hr9 : r ^ 10 ≤ r ^ 9 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hr12 : r ^ 12 ≤ r ^ 9 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have htail : M ^ 2 * r ^ 10 / (2 * t) + 8 * K * r ^ 9 + 44 * (P + K) ^ 2 * r ^ 12 ≤
      C * r ^ 9 := by
    have e1 : M ^ 2 * r ^ 10 / (2 * t) ≤ M ^ 2 / (2 * t) * r ^ 9 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr9 (sq_nonneg M))
        (by positivity)
    have e2 : 44 * (P + K) ^ 2 * r ^ 12 ≤ 44 * (P + K) ^ 2 * r ^ 9 :=
      mul_le_mul_of_nonneg_left hr12 (by positivity)
    have e3 : C * r ^ 9 = M ^ 2 / (2 * t) * r ^ 9 + 8 * K * r ^ 9 +
        44 * (P + K) ^ 2 * r ^ 9 := by rw [hC]; ring
    linarith
  have hCr : C * r ^ 9 ≤ (-Q / 2) * r ^ 8 := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < C + 1)] at hr4
    have : C * r ≤ -Q / 2 := by linarith
    have h8 : 0 ≤ r ^ 8 := by positivity
    calc C * r ^ 9 = (C * r) * r ^ 8 := by ring
      _ ≤ (-Q / 2) * r ^ 8 := by gcongr
  have hV' := (abs_le.mp hV).2
  have : 22 * r ^ 2 * (4 * a ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10) =
      88 * a ^ 2 * r ^ 4 * S + 44 * (P + K) ^ 2 * r ^ 12 := by ring
  have hAre : A.re = -t := by rw [ht]; ring
  rw [hAre] at hV'
  linarith

set_option maxHeartbeats 2000000 in
/-- **The unstable step: a horn around the neutral ray is invariant and the Lyapunov form grows
in it.** In the setting of `step_bounds` with `Re(A) < 0` and `Q₀ > 0`, there are `e > 0` and
`r₁ ∈ (0, 1]` such that for `|w| ≤ r₁` in the horn `S(w) ≤ e² |w|⁶`:
`quartic γ (w + δ) ≥ quartic γ w + (Q₀/2) |w|⁸` and `S(w + δ) ≤ e² |w + δ|⁶`. -/
@[tmio T, powerlib_foundation] private theorem step_unstable (hA : A.re < 0)
    (hk : κ * conj κ = 1) (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) (hQ : 0 < 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2) :
    ∃ e > 0, ∃ r₁ > 0, r₁ ≤ 1 ∧ ∀ w δ : ℂ, ‖w‖ ≤ r₁ →
      ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6 → quartic κ w ≤ e ^ 2 * ‖w‖ ^ 6 →
      quartic γ w + 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 / 2 * ‖w‖ ^ 8 ≤
          quartic γ (w + δ) ∧
        quartic κ (w + δ) ≤ e ^ 2 * ‖w + δ‖ ^ 6 := by
  set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
  set t := -A.re with ht
  have ht0 : 0 < t := by linarith
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hA; exact lt_irrefl _ hA
  set P := ‖p‖ + ‖q‖ + ‖s‖ with hP
  set M := 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) with hM
  have hP0 : 0 ≤ P := by positivity
  have hM0 : 0 ≤ M := by positivity
  set a := ‖A‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set e := min 1 (Q / (16 * t)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : 4 * t * e ^ 2 ≤ Q / 4 := by
    have h1 : e ≤ Q / (16 * t) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : e ^ 2 ≤ e := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * t)
    linarith
  set C₁ := 2 * M + 8 * K + 88 * a ^ 2 + 44 * (P + K) ^ 2 with hC₁
  set C₂ := 12 * a + 6 * (P + K) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set r₁ := min (min (min 1 (1 / (2 * a + P + K + 1))) (min (1 / (8 * t + 1))
    (1 / (4 * a + 2 * (P + K) + 1)))) (min ((Q / 4) / (C₁ + 1))
    ((8 * t * e ^ 2) / (C₁ + C₂ + 1))) with hr₁
  have hr₁0 : 0 < r₁ := by
    refine lt_min (lt_min (lt_min one_pos ?_) (lt_min ?_ ?_)) (lt_min ?_ ?_)
    all_goals apply div_pos <;> [skip; linarith]
    all_goals positivity
  refine ⟨e, he0, r₁, hr₁0, (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
    fun w δ hw hR hH => ?_⟩
  set r := ‖w‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hw.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hr2 : r ≤ 1 / (2 * a + P + K + 1) :=
    hw.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr3 : r ≤ 1 / (8 * t + 1) :=
    hw.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr4 : r ≤ 1 / (4 * a + 2 * (P + K) + 1) :=
    hw.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr5 : r ≤ (Q / 4) / (C₁ + 1) :=
    hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr6 : r ≤ (8 * t * e ^ 2) / (C₁ + C₂ + 1) :=
    hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : r ^ 2 ≤ r := pow_le_of_le_one hr0 hr1 two_ne_zero
  have hsmall : r ^ 2 * (2 * a + P + K) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hr2
    have h1 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * a + P + K)
    linarith
  obtain ⟨hV, hSs, hρ⟩ := step_bounds hA0 hk hγ hγn hK (w := w) (δ := δ) hr1 hsmall hR
  rw [← hQdef, ← hr, ← ha] at hV
  rw [← hr, ← ha] at hSs hρ
  set S := quartic κ w with hS
  set D := dist4 κ w with hD
  have hS0 : 0 ≤ S := by
    have := (quartic_bounds (γ := κ) w).1
    have hκn : ‖κ‖ = 1 := by
      have h1 : ‖κ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
      nlinarith [norm_nonneg κ]
    rw [hκn, sub_self, zero_mul] at this; exact this
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD2 : D ^ 2 = 2 * r ^ 4 * S := dist4_sq hk w
  have hDle : D ≤ 2 * e * r ^ 5 := by
    have h1 : D ^ 2 ≤ (2 * e * r ^ 5) ^ 2 := by
      rw [hD2]
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 2 * r ^ 4)
      have : 0 ≤ e ^ 2 * r ^ 10 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ hD0 (by positivity) two_ne_zero).mp h1
  have hr9 : ∀ n : ℕ, 9 ≤ n → r ^ n ≤ r ^ 9 := fun n hn => pow_le_pow_of_le_one hr0 hr1 hn
  have hMD : M * r ^ 4 * D ≤ 2 * M * r ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_left hDle (by positivity : (0 : ℝ) ≤ M * r ^ 4)
    have h2 : M * r ^ 4 * (2 * e * r ^ 5) ≤ 2 * M * r ^ 9 := by
      have : M * r ^ 4 * (2 * e * r ^ 5) = 2 * M * r ^ 9 * e := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) he1
    linarith
  have hAS : 88 * a ^ 2 * r ^ 4 * S ≤ 88 * a ^ 2 * r ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 88 * a ^ 2 * r ^ 4)
    have h2 : 88 * a ^ 2 * r ^ 4 * (e ^ 2 * r ^ 6) ≤ 88 * a ^ 2 * r ^ 9 := by
      have he2' : e ^ 2 ≤ 1 := by nlinarith
      have : 88 * a ^ 2 * r ^ 4 * (e ^ 2 * r ^ 6) = 88 * a ^ 2 * r ^ 10 * e ^ 2 := by ring
      rw [this]
      calc 88 * a ^ 2 * r ^ 10 * e ^ 2 ≤ 88 * a ^ 2 * r ^ 10 * 1 :=
            mul_le_mul_of_nonneg_left he2' (by positivity)
        _ ≤ 88 * a ^ 2 * r ^ 9 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (hr9 10 (by norm_num)) (by positivity)
    linarith
  have hPK : 44 * (P + K) ^ 2 * r ^ 12 ≤ 44 * (P + K) ^ 2 * r ^ 9 :=
    mul_le_mul_of_nonneg_left (hr9 12 (by norm_num)) (by positivity)
  have hE : M * r ^ 4 * D + 8 * K * r ^ 9 + 22 * r ^ 2 * (4 * a ^ 2 * r ^ 2 * S +
      2 * (P + K) ^ 2 * r ^ 10) ≤ C₁ * r ^ 9 := by
    have : 22 * r ^ 2 * (4 * a ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10) =
        88 * a ^ 2 * r ^ 4 * S + 44 * (P + K) ^ 2 * r ^ 12 := by ring
    have e3 : C₁ * r ^ 9 = 2 * M * r ^ 9 + 8 * K * r ^ 9 + 88 * a ^ 2 * r ^ 9 +
        44 * (P + K) ^ 2 * r ^ 9 := by rw [hC₁]; ring
    linarith
  have h4S : t * r ^ 2 * S ≤ t * e ^ 2 * r ^ 8 := by
    have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ t * r ^ 2)
    linarith
  have hAre : A.re = -t := by rw [ht]; ring
  rw [hAre] at hV hSs
  refine ⟨?_, ?_⟩
  · -- growth
    have hC : C₁ * r ^ 9 ≤ Q / 4 * r ^ 8 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < C₁ + 1)] at hr5
      have : C₁ * r ≤ Q / 4 := by linarith
      calc C₁ * r ^ 9 = (C₁ * r) * r ^ 8 := by ring
        _ ≤ Q / 4 * r ^ 8 := by gcongr
    have h1 : 4 * t * r ^ 2 * S ≤ Q / 4 * r ^ 8 := by
      have := mul_le_mul_of_nonneg_right he2 (by positivity : (0 : ℝ) ≤ r ^ 8)
      linarith
    have hV' := (abs_le.mp hV).1
    linarith
  · -- invariance of the horn
    set X := 4 * a * e * r ^ 5 + 2 * (P + K) * r ^ 6 with hX
    have hX0 : 0 ≤ X := by positivity
    have hρ' : r ^ 2 - X ≤ ‖w + δ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hDle (by positivity : (0 : ℝ) ≤ 2 * a)
      linarith
    have hXr : X ≤ r ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hr4
      have h3 : r ^ 3 ≤ r := pow_le_of_le_one hr0 hr1 (by norm_num)
      have : X ≤ r ^ 2 * (r * (4 * a + 2 * (P + K))) := by
        have h5 : r ^ 6 ≤ r ^ 5 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
        have : 4 * a * e * r ^ 5 ≤ 4 * a * r ^ 5 := by
          have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ 4 * a * r ^ 5)
          linarith
        have h6 : 2 * (P + K) * r ^ 6 ≤ 2 * (P + K) * r ^ 5 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h7 : r ^ 5 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
        have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 4 * a)
        have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * (P + K))
        linarith
      have h10 : r * (4 * a + 2 * (P + K)) ≤ 1 := by linarith
      have h11 := mul_le_mul_of_nonneg_left h10 (sq_nonneg r)
      linarith
    have hcube : r ^ 6 - 3 * r ^ 4 * X ≤ ‖w + δ‖ ^ 6 := by
      have h1 : (r ^ 2 - X) ^ 3 ≤ (‖w + δ‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hρ' 3
      have h2 : r ^ 6 - 3 * r ^ 4 * X ≤ (r ^ 2 - X) ^ 3 := by
        have e5 : (r ^ 2 - X) ^ 3 = r ^ 6 - 3 * r ^ 4 * X + X ^ 2 * (3 * r ^ 2 - X) := by ring
        have := mul_nonneg (sq_nonneg X) (by linarith : (0 : ℝ) ≤ 3 * r ^ 2 - X)
        linarith
      calc r ^ 6 - 3 * r ^ 4 * X ≤ (‖w + δ‖ ^ 2) ^ 3 := h2.trans h1
        _ = ‖w + δ‖ ^ 6 := by ring
    have hlow : e ^ 2 * r ^ 6 - C₂ * r ^ 9 ≤ e ^ 2 * ‖w + δ‖ ^ 6 := by
      have h1 := mul_le_mul_of_nonneg_left hcube (sq_nonneg e)
      have h2 : e ^ 2 * (3 * r ^ 4 * X) ≤ C₂ * r ^ 9 := by
        have he3 : e ^ 3 ≤ 1 := pow_le_one₀ he0.le he1
        have he2' : e ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
        have h10 : r ^ 10 ≤ r ^ 9 := hr9 10 (by norm_num)
        have e4 : e ^ 2 * (3 * r ^ 4 * X) = 12 * a * e ^ 3 * r ^ 9 +
            6 * (P + K) * e ^ 2 * r ^ 10 := by rw [hX]; ring
        rw [e4, hC₂]
        have k1 : 12 * a * e ^ 3 * r ^ 9 ≤ 12 * a * r ^ 9 := by
          have := mul_le_mul_of_nonneg_left he3 (by positivity : (0 : ℝ) ≤ 12 * a * r ^ 9)
          linarith
        have k2 : 6 * (P + K) * e ^ 2 * r ^ 10 ≤ 6 * (P + K) * r ^ 9 := by
          have := mul_le_mul_of_nonneg_left he2' (by positivity : (0 : ℝ) ≤ 6 * (P + K) * r ^ 10)
          have := mul_le_mul_of_nonneg_left h10 (by positivity : (0 : ℝ) ≤ 6 * (P + K))
          linarith
        linarith
      have : e ^ 2 * (r ^ 6 - 3 * r ^ 4 * X) = e ^ 2 * r ^ 6 - e ^ 2 * (3 * r ^ 4 * X) := by ring
      linarith
    have hup : quartic κ (w + δ) ≤ e ^ 2 * r ^ 6 - 8 * t * e ^ 2 * r ^ 8 + C₁ * r ^ 9 := by
      have h1 : 0 ≤ 1 - 8 * t * r ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at hr3
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 8 * t)
        linarith
      have h2 : S * (1 - 8 * t * r ^ 2) ≤ e ^ 2 * r ^ 6 * (1 - 8 * t * r ^ 2) :=
        mul_le_mul_of_nonneg_right hH h1
      have hV2 := hSs
      linarith
    have hC : (C₁ + C₂) * r ^ 9 ≤ 8 * t * e ^ 2 * r ^ 8 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < C₁ + C₂ + 1)] at hr6
      have : (C₁ + C₂) * r ≤ 8 * t * e ^ 2 := by linarith
      calc (C₁ + C₂) * r ^ 9 = ((C₁ + C₂) * r) * r ^ 8 := by ring
        _ ≤ 8 * t * e ^ 2 * r ^ 8 := by gcongr
    linarith

set_option maxHeartbeats 1000000 in
/-- **The step off the fast ray.** In the setting of `step_bounds` with `Re(A) < 0` and
`0 < θ ≤ 1`, there are `r₁ ∈ (0, 1]` and `C ≥ 0` such that, for `|w| ≤ r₁`, the form
`L = V − (1/2 + θ) S` (`V = quartic γ`, `S = quartic κ`) satisfies
`L(w + δ) ≥ L(w) + 4 |Re A| θ |w|² S(w) − C |w|⁸`: the cubic increment of `V − S/2` vanishes
(`lin_cub`, `lin_cub_self`), that of `−θ S` is `8 |Re A| θ |w|² S`, and it absorbs the
fifth-order defect off the neutral ray (`amgm_dist`). -/
@[tmio T, powerlib_foundation] private theorem step_sector (hA : A.re < 0)
    (hk : κ * conj κ = 1) (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ r₁ > 0, r₁ ≤ 1 ∧ ∃ C ≥ 0, ∀ w δ : ℂ, ‖w‖ ≤ r₁ →
      ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6 →
      quartic γ w - (1 / 2 + θ) * quartic κ w + 4 * (-A.re) * θ * ‖w‖ ^ 2 * quartic κ w -
          C * ‖w‖ ^ 8 ≤ quartic γ (w + δ) - (1 / 2 + θ) * quartic κ (w + δ) := by
  set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
  set t := -A.re with ht
  have ht0 : 0 < t := by linarith
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hA; exact lt_irrefl _ hA
  set P := ‖p‖ + ‖q‖ + ‖s‖ with hP
  set M := 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) with hM
  have hP0 : 0 ≤ P := by positivity
  set a := ‖A‖ with ha
  set C' := (5 / 2 * M) ^ 2 / (2 * (2 * t * θ)) + 20 * K + 110 * (P + K) ^ 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨min (min 1 (1 / (2 * a + P + K + 1))) (2 * t * θ / (220 * a ^ 2 + 1)),
    lt_min (lt_min one_pos (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), C' + |Q|, by positivity,
    fun w δ hw hR => ?_⟩
  set r := ‖w‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / (2 * a + P + K + 1) := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ 2 * t * θ / (220 * a ^ 2 + 1) := hw.trans (min_le_right _ _)
  have hsq : r ^ 2 ≤ r := by nlinarith
  have hsmall : r ^ 2 * (2 * a + P + K) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hr2
    have : r ^ 2 * (2 * a + P + K) ≤ r * (2 * a + P + K + 1) := by
      have : 0 ≤ 2 * a + P + K := by positivity
      nlinarith
    linarith
  obtain ⟨hV, hS', -⟩ := step_bounds hA0 hk hγ hγn hK (w := w) (δ := δ) hr1 hsmall hR
  rw [← hQdef, ← hr, ← ha] at hV
  rw [← hr, ← ha] at hS'
  set S := quartic κ w with hS
  set D := dist4 κ w with hD
  set E := 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * r ^ 4 * D + 8 * K * r ^ 9 +
    22 * r ^ 2 * (4 * a ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10) with hE
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hV
  have hS0 : 0 ≤ S := by
    have := (quartic_bounds (γ := κ) w).1
    have hκn : ‖κ‖ = 1 := by
      have h1 : ‖κ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
      nlinarith [norm_nonneg κ]
    rw [hκn, sub_self, zero_mul] at this; exact this
  have hD2 : D ^ 2 = 2 * r ^ 4 * S := dist4_sq hk w
  have hMD := amgm_dist (M := 5 / 2 * M) (mul_pos (mul_pos two_pos ht0) hθ) hr0 hD2
  have h220 : 220 * a ^ 2 * r ^ 2 ≤ 2 * t * θ := by
    rw [le_div_iff₀ (by positivity)] at hr3
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 220 * a ^ 2)
    have : 220 * a ^ 2 * r ^ 2 ≤ r * (220 * a ^ 2 + 1) := by linarith
    linarith
  have hS1 : 220 * a ^ 2 * r ^ 4 * S ≤ 2 * t * θ * r ^ 2 * S := by
    have := mul_le_mul_of_nonneg_right h220 (by positivity : 0 ≤ r ^ 2 * S)
    linarith
  have hr8 : r ^ 9 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hr10 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hr12 : r ^ 12 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hE5 : (3 / 2 + θ) * E ≤ 5 / 2 * E := by
    have := mul_le_mul_of_nonneg_right hθ1 hE0; linarith
  have hEb : 5 / 2 * E ≤ 4 * t * θ * r ^ 2 * S + C' * r ^ 8 := by
    have e1 : (5 / 2 * M) ^ 2 * r ^ 10 / (2 * (2 * t * θ)) ≤
        (5 / 2 * M) ^ 2 / (2 * (2 * t * θ)) * r ^ 8 := by
      rw [div_mul_eq_mul_div _ _ (r ^ 8)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr10 (sq_nonneg _))
        (by have := mul_pos ht0 hθ; linarith : (0 : ℝ) ≤ 2 * (2 * t * θ))
    have e2 : 5 / 2 * E = 5 / 2 * M * r ^ 4 * D + 20 * K * r ^ 9 +
        5 / 2 * 88 * a ^ 2 * r ^ 4 * S + 110 * (P + K) ^ 2 * r ^ 12 := by
      rw [hE, hM]; ring
    have e3 : 20 * K * r ^ 9 ≤ 20 * K * r ^ 8 := mul_le_mul_of_nonneg_left hr8 (by positivity)
    have e4 : 110 * (P + K) ^ 2 * r ^ 12 ≤ 110 * (P + K) ^ 2 * r ^ 8 :=
      mul_le_mul_of_nonneg_left hr12 (by positivity)
    have e5 : C' * r ^ 8 = (5 / 2 * M) ^ 2 / (2 * (2 * t * θ)) * r ^ 8 + 20 * K * r ^ 8 +
        110 * (P + K) ^ 2 * r ^ 8 := by rw [hC']; ring
    linarith
  have hV' := (abs_le.mp hV).1
  have hQa : -|Q| * r ^ 8 ≤ Q * r ^ 8 := by
    have := neg_abs_le Q
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hAre : A.re = -t := by rw [ht]; ring
  rw [hAre] at hV' hS'
  have hθS : 0 ≤ (1 / 2 + θ) := by linarith
  have hS'' := mul_le_mul_of_nonneg_left hS' hθS
  linarith

set_option maxHeartbeats 1000000 in
/-- **The step in a sector around the fast ray.** In the setting of `step_bounds` with
`Re(A) < 0`, `‖γ‖ < 1` and `λ > 0`, there are `r₁ ∈ (0, 1]` and `c > 0` such that, for `|w| ≤ r₁`
in the closed sector `2 V − S ≤ λ S` around the fast ray (`V = quartic γ`, `S = quartic κ`),
`V(w + δ) ≤ V(w) − c |w|² V(w)`: the cubic increment `4 Re(A) |w|² S` of `V` (`lin_cub`) is
`≤ −(8 |Re A|/(1 + λ)) |w|² V` there, and the fifth-order defect is absorbed (`amgm_dist`). -/
@[tmio T, powerlib_foundation] private theorem step_fast (hA : A.re < 0)
    (hk : κ * conj κ = 1) (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ < 1) {K : ℝ}
    (hK : 0 ≤ K) {lam : ℝ} (hlam : 0 < lam) :
    ∃ r₁ > 0, r₁ ≤ 1 ∧ ∃ c > 0, ∀ w δ : ℂ, ‖w‖ ≤ r₁ →
      ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6 →
      2 * quartic γ w - quartic κ w ≤ lam * quartic κ w →
      quartic γ (w + δ) ≤ quartic γ w - c * ‖w‖ ^ 2 * quartic γ w := by
  set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
  set t := -A.re with ht
  have ht0 : 0 < t := by linarith
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hA; exact lt_irrefl _ hA
  set P := ‖p‖ + ‖q‖ + ‖s‖ with hP
  set M := 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) with hM
  have hP0 : 0 ≤ P := by positivity
  set a := ‖A‖ with ha
  set g := ‖γ‖ with hg
  have hg1 : 0 < 1 - g := by linarith
  set C₀ := M ^ 2 / (2 * t) + 8 * K + 44 * (P + K) ^ 2 + |Q| with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set c := 2 * t / (1 + lam) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min (min 1 (1 / (2 * a + P + K + 1))) (min (t / (88 * a ^ 2 + 1))
      (c * (1 - g) / (C₀ + 1))), lt_min (lt_min one_pos (by positivity))
      (lt_min (by positivity) (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), c, hc0, fun w δ hw hR hsec => ?_⟩
  set r := ‖w‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / (2 * a + P + K + 1) := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ t / (88 * a ^ 2 + 1) := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ c * (1 - g) / (C₀ + 1) := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : r ^ 2 ≤ r := by nlinarith
  have hsmall : r ^ 2 * (2 * a + P + K) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hr2
    have : r ^ 2 * (2 * a + P + K) ≤ r * (2 * a + P + K + 1) := by
      have : 0 ≤ 2 * a + P + K := by positivity
      nlinarith
    linarith
  obtain ⟨hV, -, -⟩ := step_bounds hA0 hk hγ hγn.le hK (w := w) (δ := δ) hr1 hsmall hR
  rw [← hQdef, ← hr, ← ha] at hV
  set S := quartic κ w with hS
  set V := quartic γ w with hVdef
  set D := dist4 κ w with hD
  have hS0 : 0 ≤ S := by
    have := (quartic_bounds (γ := κ) w).1
    have hκn : ‖κ‖ = 1 := by
      have h1 : ‖κ‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
      nlinarith [norm_nonneg κ]
    rw [hκn, sub_self, zero_mul] at this; exact this
  have hVlow : (1 - g) * r ^ 4 ≤ V := (quartic_bounds (γ := γ) w).1
  have hD2 : D ^ 2 = 2 * r ^ 4 * S := dist4_sq hk w
  have hMD := amgm_dist (M := M) ht0 hr0 hD2
  have h88 : 88 * a ^ 2 * r ^ 2 ≤ t := by
    rw [le_div_iff₀ (by positivity)] at hr3
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 88 * a ^ 2)
    have : 88 * a ^ 2 * r ^ 2 ≤ r * (88 * a ^ 2 + 1) := by linarith
    linarith
  have hS1 : 88 * a ^ 2 * r ^ 4 * S ≤ t * r ^ 2 * S := by
    have := mul_le_mul_of_nonneg_right h88 (by positivity : 0 ≤ r ^ 2 * S)
    linarith
  have hr8 : r ^ 9 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hr10 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hr12 : r ^ 12 ≤ r ^ 8 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
  have hVb : quartic γ (w + δ) ≤ V - 2 * t * r ^ 2 * S + C₀ * r ^ 8 := by
    have hV' := (abs_le.mp hV).2
    have e1 : M ^ 2 * r ^ 10 / (2 * t) ≤ M ^ 2 / (2 * t) * r ^ 8 := by
      rw [div_mul_eq_mul_div _ _ (r ^ 8)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr10 (sq_nonneg _))
        (by linarith)
    have e3 : 8 * K * r ^ 9 ≤ 8 * K * r ^ 8 := mul_le_mul_of_nonneg_left hr8 (by positivity)
    have e4 : 44 * (P + K) ^ 2 * r ^ 12 ≤ 44 * (P + K) ^ 2 * r ^ 8 :=
      mul_le_mul_of_nonneg_left hr12 (by positivity)
    have hQa : Q * r ^ 8 ≤ |Q| * r ^ 8 :=
      mul_le_mul_of_nonneg_right (le_abs_self Q) (by positivity)
    have hAre : A.re = -t := by rw [ht]; ring
    rw [hAre] at hV'
    have e5 : 4 * (‖p‖ + ‖q‖ + 3 * ‖s‖) * r ^ 4 * D = M * r ^ 4 * D := by rw [hM]
    have e6 : 22 * r ^ 2 * (4 * a ^ 2 * r ^ 2 * S + 2 * (P + K) ^ 2 * r ^ 10) =
        88 * a ^ 2 * r ^ 4 * S + 44 * (P + K) ^ 2 * r ^ 12 := by ring
    have e7 : C₀ * r ^ 8 = M ^ 2 / (2 * t) * r ^ 8 + 8 * K * r ^ 8 + 44 * (P + K) ^ 2 * r ^ 8 +
        |Q| * r ^ 8 := by rw [hC₀]; ring
    linarith
  have hSV : 2 * V ≤ (1 + lam) * S := by linarith
  have h1 : 2 * c * r ^ 2 * V ≤ 2 * t * r ^ 2 * S := by
    have hl1 : 0 < 1 + lam := by linarith
    have e : 2 * c * r ^ 2 * V = (2 * t * r ^ 2 / (1 + lam)) * (2 * V) := by
      rw [hc]; field_simp
    have e' : (2 * t * r ^ 2 / (1 + lam)) * ((1 + lam) * S) = 2 * t * r ^ 2 * S := by
      field_simp
    rw [e, ← e']
    exact mul_le_mul_of_nonneg_left hSV (by positivity)
  have h2 : C₀ * r ^ 8 ≤ c * r ^ 2 * V := by
    have k1 : C₀ * r ^ 2 ≤ c * (1 - g) := by
      rw [le_div_iff₀ (by positivity)] at hr4
      have : C₀ * r ^ 2 ≤ C₀ * r := mul_le_mul_of_nonneg_left hsq hC₀0
      nlinarith
    have k3 : (C₀ * r ^ 2) * (r ^ 2 * r ^ 4) ≤ c * (1 - g) * (r ^ 2 * r ^ 4) :=
      mul_le_mul_of_nonneg_right k1 (by positivity)
    have k5 : c * r ^ 2 * ((1 - g) * r ^ 4) ≤ c * r ^ 2 * V :=
      mul_le_mul_of_nonneg_left hVlow (by positivity)
    have k2 : C₀ * r ^ 8 = (C₀ * r ^ 2) * (r ^ 2 * r ^ 4) := by ring
    have k4 : c * (1 - g) * (r ^ 2 * r ^ 4) = c * r ^ 2 * ((1 - g) * r ^ 4) := by ring
    linarith
  linarith

/-- **The coordinate in which the fast ray is real.** For `ξ² = 2γ − κ` (`η = 2γ − κ = μ²c̄₁/d` in
`resonance14_boundary`) and `z = ξ w²`: `|w|⁴ = |z|²`, the form vanishing on the fast ray is
`2 V − S = quartic η w = 2 (Im z)²`, and `|A|² S = 2 (Re (A z))²` (`A η = −Ā κ`); `|ξ| = 1`. So the
fast ray is `Im z = 0` and the neutral ray `Re (A z) = 0`. -/
@[tmio T, powerlib_foundation] private theorem fast_coord (hA0 : A ≠ 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) {ξ : ℂ} (hξ : ξ ^ 2 = 2 * γ - κ) (w : ℂ) :
    ‖w‖ ^ 4 = (ξ * w ^ 2).re ^ 2 + (ξ * w ^ 2).im ^ 2 ∧
      2 * quartic γ w - quartic κ w = 2 * (ξ * w ^ 2).im ^ 2 ∧
      (A.re ^ 2 + A.im ^ 2) * quartic κ w =
        2 * (A.re * (ξ * w ^ 2).re - A.im * (ξ * w ^ 2).im) ^ 2 ∧ ‖ξ‖ = 1 := by
  have hAξ : A * ξ ^ 2 = -(conj A * κ) := by linear_combination A * hξ + hγ
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  have hξn : ‖ξ‖ ^ 2 = 1 := by
    have h := congrArg norm hAξ
    rw [norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_conj, hκn, mul_one] at h
    have hA : 0 < ‖A‖ := norm_pos_iff.2 hA0
    nlinarith
  set z := ξ * w ^ 2 with hz
  have hzn : ‖w‖ ^ 4 = z.re ^ 2 + z.im ^ 2 := by
    have : ‖z‖ ^ 2 = ‖w‖ ^ 4 := by
      rw [hz, norm_mul, norm_pow, mul_pow, hξn, one_mul]; ring
    rw [← this, Complex.sq_norm, Complex.normSq_apply]; ring
  have hz2 : z ^ 2 = (2 * γ - κ) * w ^ 4 := by rw [hz, mul_pow, hξ]; ring
  refine ⟨hzn, ?_, ?_, by nlinarith [norm_nonneg ξ]⟩
  · have e : ((2 * γ - κ) * w ^ 4).re = 2 * (γ * w ^ 4).re - (κ * w ^ 4).re := by
      rw [sub_mul, Complex.sub_re, mul_assoc]; simp
    have e2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    simp only [quartic]
    rw [hz2] at e2
    linarith
  · have hN : ((A.re ^ 2 + A.im ^ 2 : ℝ) : ℂ) = A * conj A := by
      rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    have e : ((A.re ^ 2 + A.im ^ 2 : ℝ) : ℂ) * (κ * w ^ 4) = -(A * z) ^ 2 := by
      rw [hN]
      have : (A * z) ^ 2 = A * (A * ξ ^ 2) * w ^ 4 := by rw [hz]; ring
      rw [this, hAξ]; ring
    have e2 : (A.re ^ 2 + A.im ^ 2) * (κ * w ^ 4).re = -((A * z) ^ 2).re := by
      rw [← Complex.re_ofReal_mul, e, Complex.neg_re]
    have e3 : ∀ u : ℂ, ((A * u) ^ 2).re = (A.re * u.re - A.im * u.im) ^ 2 -
        (A.re * u.im + A.im * u.re) ^ 2 := fun u => by
      rw [sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
    simp only [quartic]
    rw [mul_sub, hzn, e2, e3]; ring


set_option maxHeartbeats 1000000 in
/-- **The side of the fast ray is kept off the sector.** In the setting of `step_sector` with
`‖γ‖ < 1` and `0 < θ ≤ 1/4`, there is `r₁ > 0` such that, for `|w| ≤ r₁` in the closed region
`V − (1/2 + θ) S ≥ 0` off the sector around the fast ray, `w + δ` is again in that region and, for
every `ξ` with `ξ² = 2γ − κ`, `Im (ξ w²) > 0` implies `Im (ξ (w + δ)²) > 0`: in the region
`(Im z)² ≥ (θ (Re A)²/(3|A|²)) |w|⁴` (`fast_coord`), while `|ξ (w + δ)² − ξ w²| ≤ 3 D |w|⁴`. -/
@[tmio T, powerlib_foundation] private theorem step_side (hA : A.re < 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ < 1) {K : ℝ} (hK : 0 ≤ K) {θ : ℝ}
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    ∃ r₁ > 0, ∀ w δ : ℂ, ‖w‖ ≤ r₁ → ‖δ - cub A κ w - quint p q s w‖ ≤ K * ‖w‖ ^ 6 →
      0 ≤ quartic γ w - (1 / 2 + θ) * quartic κ w →
      0 ≤ quartic γ (w + δ) - (1 / 2 + θ) * quartic κ (w + δ) ∧
      ∀ ξ : ℂ, ξ ^ 2 = 2 * γ - κ → 0 < (ξ * w ^ 2).im → 0 < (ξ * (w + δ) ^ 2).im := by
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hA; exact lt_irrefl _ hA
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  have hS0 : ∀ z : ℂ, 0 ≤ quartic κ z := fun z => by
    have := (quartic_bounds (γ := κ) z).1
    rw [hκn, sub_self, zero_mul] at this; exact this
  obtain ⟨r₃, hr₃, -, C₃, hC₃, hst⟩ := step_sector (p := p) (q := q) (s := s) hA hk hγ
    hγn.le hK hθ (by linarith)
  set g' := 1 - ‖γ‖ with hg'
  have hg'0 : 0 < g' := by rw [hg']; linarith
  set t := -A.re with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  set N := A.re ^ 2 + A.im ^ 2 with hN
  have hN0 : 0 < N := by rw [hN]; nlinarith [sq_nonneg A.im]
  set c := θ * A.re ^ 2 / (3 * N) with hc
  have hc0 : 0 < c := div_pos (mul_pos hθ (by nlinarith)) (by linarith)
  set D := 2 * ‖A‖ + (‖p‖ + ‖q‖ + ‖s‖) + K with hD
  have hD0 : 0 ≤ D := by positivity
  set r₁ := min (min r₃ 1) (min (min (2 * t * θ * g' / (C₃ + 1)) (5 / 8 * g' / (C₃ + 1)))
    (min (1 / (D + 1)) (c / (18 * D ^ 2 + 1)))) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (lt_min hr₃ one_pos) (lt_min (lt_min (by positivity)
    (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨r₁, hr₁0, fun w δ hw hR hL => ⟨?_, fun ξ hξ hy => ?_⟩⟩
  all_goals
    set r := ‖w‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr3 : r ≤ r₃ := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr1 : r ≤ 1 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hrA : r ≤ 2 * t * θ * g' / (C₃ + 1) := hw.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
    have hrB : r ≤ 5 / 8 * g' / (C₃ + 1) := hw.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
    have hrD : r ≤ 1 / (D + 1) := hw.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hrc : r ≤ c / (18 * D ^ 2 + 1) := hw.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  · -- the closed off-sector region is forward invariant
    have h3 := hst w δ hr3 hR
    rw [← hr] at h3
    have hsq : r ^ 2 ≤ r := pow_le_of_le_one hr0 hr1 two_ne_zero
    have hC3r : C₃ * r ^ 2 ≤ 2 * t * θ * g' ∧ C₃ * r ^ 2 ≤ 5 / 8 * g' := by
      rw [le_div_iff₀ (by linarith)] at hrA hrB
      have h1 : C₃ * r ^ 2 ≤ C₃ * r := mul_le_mul_of_nonneg_left hsq hC₃
      constructor <;> linarith
    have hVlow := (quartic_bounds (γ := γ) w).1
    rw [← hr, ← hg'] at hVlow
    have hSw := hS0 w
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hr6 : 0 ≤ r ^ 6 := by positivity
    by_cases hSc : g' / 2 * r ^ 4 ≤ quartic κ w
    · have e1 : 4 * t * θ * r ^ 2 * (g' / 2 * r ^ 4) ≤ 4 * t * θ * r ^ 2 * quartic κ w :=
        mul_le_mul_of_nonneg_left hSc (by positivity)
      have e2 : C₃ * r ^ 8 ≤ 2 * t * θ * g' * r ^ 6 := by
        have := mul_le_mul_of_nonneg_right hC3r.1 hr6
        calc C₃ * r ^ 8 = C₃ * r ^ 2 * r ^ 6 := by ring
          _ ≤ _ := this
      linarith
    · push Not at hSc
      have e2 : C₃ * r ^ 8 ≤ 5 / 8 * g' * r ^ 4 := by
        have h44 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
        have : C₃ * r ^ 4 ≤ 5 / 8 * g' := le_trans
          (mul_le_mul_of_nonneg_left h44 hC₃) hC3r.2
        have := mul_le_mul_of_nonneg_right this hr4
        calc C₃ * r ^ 8 = C₃ * r ^ 4 * r ^ 4 := by ring
          _ ≤ _ := this
      have e3 : 0 ≤ 4 * t * θ * r ^ 2 * quartic κ w := by positivity
      have e4 : (1 / 2 + θ) * quartic κ w ≤ 3 / 4 * (g' / 2 * r ^ 4) := by
        have : (1 / 2 + θ) * quartic κ w ≤ 3 / 4 * quartic κ w :=
          mul_le_mul_of_nonneg_right (by linarith) hSw
        linarith
      linarith
  · -- the side of the fast ray is kept
    obtain ⟨hzn, h2VS, hNS, hξn⟩ := fast_coord hA0 hk hγ hξ w
    set x := (ξ * w ^ 2).re with hx
    set y := (ξ * w ^ 2).im with hy'
    rw [← hr] at hzn
    have hSw := hS0 w
    -- `c r⁴ ≤ y²` in the region
    have hlow : c * r ^ 4 ≤ y ^ 2 := by
      have h1 : θ * quartic κ w ≤ y ^ 2 := by linarith
      have h2 : θ * (N * quartic κ w) ≤ N * y ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 hN0.le
        have e : θ * (N * quartic κ w) = N * (θ * quartic κ w) := by ring
        linarith
      rw [hNS] at h2
      have h3 : θ * (A.re ^ 2 * x ^ 2) ≤ (N + 2 * θ * A.im ^ 2) * y ^ 2 := by
        have hsq := mul_nonneg hθ.le (sq_nonneg (A.re * x - 2 * A.im * y))
        have e : θ * (2 * (A.re * x - A.im * y) ^ 2) = θ * (A.re ^ 2 * x ^ 2) -
            2 * θ * A.im ^ 2 * y ^ 2 + θ * (A.re * x - 2 * A.im * y) ^ 2 := by ring
        linarith
      have h4 : θ * A.re ^ 2 * r ^ 4 ≤ 3 * N * y ^ 2 := by
        rw [hzn]
        have hb : θ * A.im ^ 2 ≤ 1 / 4 * A.im ^ 2 :=
          mul_le_mul_of_nonneg_right hθ4 (sq_nonneg _)
        have ha : θ * A.re ^ 2 ≤ 1 / 4 * A.re ^ 2 :=
          mul_le_mul_of_nonneg_right hθ4 (sq_nonneg _)
        have hb' : 2 * θ * A.im ^ 2 * y ^ 2 ≤ N / 2 * y ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [hN]; nlinarith [sq_nonneg A.re]
        have ha' : θ * A.re ^ 2 * y ^ 2 ≤ N / 4 * y ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [hN]; linarith [sq_nonneg A.im]
        have e : θ * A.re ^ 2 * (x ^ 2 + y ^ 2) =
            θ * (A.re ^ 2 * x ^ 2) + θ * A.re ^ 2 * y ^ 2 := by ring
        have e2 : (N + 2 * θ * A.im ^ 2) * y ^ 2 = N * y ^ 2 + 2 * θ * A.im ^ 2 * y ^ 2 := by
          ring
        have : 0 ≤ N * y ^ 2 := by positivity
        linarith
      rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    -- `‖δ‖ ≤ D r³`
    have hδ : ‖δ‖ ≤ D * r ^ 3 := by
      have h1 := norm_cub_le (A := A) hk w
      have h2 := norm_quint_le (p := p) (q := q) (s := s) w
      have h3 : ‖δ‖ ≤ ‖δ - cub A κ w - quint p q s w‖ + ‖cub A κ w‖ + ‖quint p q s w‖ := by
        have := norm_add₃_le (a := δ - cub A κ w - quint p q s w) (b := cub A κ w)
          (c := quint p q s w)
        have e : δ - cub A κ w - quint p q s w + cub A κ w + quint p q s w = δ := by ring
        rwa [e] at this
      rw [← hr] at h1 h2
      have h5 : r ^ 5 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
      have h6 : r ^ 6 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
      have : (‖p‖ + ‖q‖ + ‖s‖) * r ^ 5 ≤ (‖p‖ + ‖q‖ + ‖s‖) * r ^ 3 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      have : K * r ^ 6 ≤ K * r ^ 3 := mul_le_mul_of_nonneg_left h6 hK
      rw [hD]; linarith
    have hDr : D * r ≤ 1 := by
      have h := (le_div_iff₀ (by linarith : (0 : ℝ) < D + 1)).1 hrD
      linarith
    have hdz : ‖ξ * (w + δ) ^ 2 - ξ * w ^ 2‖ ≤ 3 * D * r ^ 4 := by
      have e : ξ * (w + δ) ^ 2 - ξ * w ^ 2 = ξ * δ * (2 * w + δ) := by ring
      rw [e, norm_mul, norm_mul, hξn, one_mul]
      have h2 : ‖2 * w + δ‖ ≤ 3 * r := by
        have : ‖2 * w + δ‖ ≤ ‖2 * w‖ + ‖δ‖ := norm_add_le _ _
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, ← hr] at this
        have h1 := mul_le_mul_of_nonneg_right hDr (sq_nonneg r)
        have h2 : r ^ 2 ≤ r := pow_le_of_le_one hr0 hr1 two_ne_zero
        have : D * r ^ 3 = D * r * r ^ 2 := by ring
        linarith
      calc ‖δ‖ * ‖2 * w + δ‖ ≤ (D * r ^ 3) * (3 * r) :=
            mul_le_mul hδ h2 (norm_nonneg _) (by positivity)
        _ = 3 * D * r ^ 4 := by ring
    have him := (Complex.abs_im_le_norm _).trans hdz
    rw [Complex.sub_im, ← hy'] at him
    have hsmall : (3 * D * r ^ 4) ^ 2 < y ^ 2 := by
      have h0 := (le_div_iff₀ (by positivity : (0 : ℝ) < 18 * D ^ 2 + 1)).1 hrc
      have h1 : 18 * D ^ 2 * r ≤ c := by linarith
      have h2 : r ^ 4 ≤ r := pow_le_of_le_one hr0 hr1 (by norm_num)
      have h2' : 9 * D ^ 2 * r ^ 4 ≤ 9 * D ^ 2 * r :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h3 : 9 * D ^ 2 * r ^ 4 ≤ c / 2 := by linarith
      have h4 : (3 * D * r ^ 4) ^ 2 ≤ c / 2 * r ^ 4 := by
        have : (3 * D * r ^ 4) ^ 2 = 9 * D ^ 2 * r ^ 4 * r ^ 4 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
      have : 0 < y ^ 2 := by positivity
      linarith
    have : 3 * D * r ^ 4 < y :=
      (pow_lt_pow_iff_left₀ (by positivity) hy.le two_ne_zero).1 hsmall
    linarith [(abs_le.mp him).1]

end Step

/-! ## Points on the neutral ray -/

section Seed

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

@[tmio T, powerlib_foundation] private theorem one_add_I_pow_four (τ : ℝ) :
    (1 + (τ : ℂ) * Complex.I) ^ 4 = ((1 - 6 * τ ^ 2 + τ ^ 4 : ℝ) : ℂ) +
      ((4 * τ - 4 * τ ^ 3 : ℝ) : ℂ) * Complex.I := by
  push_cast
  linear_combination (6 * (τ : ℂ) ^ 2 + 4 * (τ : ℂ) ^ 3 * Complex.I +
    (τ : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- **Points mapped onto the neutral ray.** If `U : ℝ² → ℂ` is continuous with
`‖U x − cplx x‖ ≤ K₀ ‖x‖²` for `‖x‖ ≤ ρ₀` and `|κ| = 1`, there are points `y` arbitrarily close
to `0` with `U y ≠ 0` and `κ U(y)⁴ > 0`, i.e. `quartic κ (U y) = 0` (intermediate values of
`Im(κ U⁴)` along the segment `t ζ (1 + iτ)`, `|τ| ≤ 1/4`, `κ ζ⁴ = 1`). -/
@[tmio T, powerlib_foundation] private theorem exists_ray_point {U : ℝ² → ℂ}
    (hUc : Continuous U) {K₀ ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hU : ∀ x : ℝ², ‖x‖ ≤ ρ₀ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2) {κ : ℂ} (hκ : ‖κ‖ = 1) :
    ∀ δ > 0, ∃ y : ℝ², ‖y‖ < δ ∧ U y ≠ 0 ∧ quartic κ (U y) = 0 := by
  intro δ hδ
  set K := |K₀| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hU' : ∀ x : ℝ², ‖x‖ ≤ ρ₀ → ‖U x - Map.cplx x‖ ≤ K * ‖x‖ ^ 2 := fun x hx =>
    (hU x hx).trans (by nlinarith [le_abs_self K₀, sq_nonneg ‖x‖])
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (conj κ) (by norm_num : 0 < 4)
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ 4 = 1 := by rw [← norm_pow, hζ, Complex.norm_conj, hκ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  have hκζ : κ * ζ ^ 4 = 1 := by
    rw [hζ, Complex.mul_conj, Complex.normSq_eq_norm_sq, hκ]; norm_num
  set t := min (min (δ / 4) (ρ₀ / 2)) (1 / (4320 * K + 1)) with ht
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have htδ : t ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have htρ : t ≤ ρ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have htK : t * (4320 * K + 1) ≤ 1 := by
    have := min_le_right (min (δ / 4) (ρ₀ / 2)) (1 / (4320 * K + 1))
    rw [← ht, le_div_iff₀ (by positivity)] at this; exact this
  set x : ℝ → ℝ² := fun τ => Map.ofCplx ((t : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) with hx
  have hxn : ∀ τ : ℝ, |τ| ≤ 1 / 4 → ‖x τ‖ ≤ 2 * t := fun τ hτ => by
    rw [hx, Map.norm_ofCplx, norm_mul, norm_mul, Complex.norm_real, hζn, mul_one,
      Real.norm_of_nonneg ht0.le]
    have : ‖1 + (τ : ℂ) * Complex.I‖ ≤ 2 := by
      calc ‖1 + (τ : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |τ| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ 2 := by linarith
    nlinarith
  -- `κ U(x τ)⁴` is within `t⁴/10` of `t⁴ (1 + iτ)⁴`
  have hclose : ∀ τ : ℝ, |τ| ≤ 1 / 4 → ‖κ * U (x τ) ^ 4 -
      ((t ^ 4 : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I) ^ 4‖ ≤ t ^ 4 / 10 := fun τ hτ => by
    have h2t := hxn τ hτ
    set c := Map.cplx (x τ) with hc
    have hcx : c = (t : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) := by rw [hc, hx, Map.cplx_ofCplx]
    have hcn : ‖c‖ ≤ 2 * t := by rw [hc, Map.norm_cplx]; exact h2t
    have hUc' : ‖U (x τ) - c‖ ≤ 4 * K * t ^ 2 := by
      have := hU' (x τ) (by linarith)
      have h4 : ‖x τ‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2t 2
      nlinarith
    have hKt : 4 * K * t ≤ 1 := by nlinarith
    have hUn : ‖U (x τ)‖ ≤ 3 * t := by
      have : 4 * K * t ^ 2 ≤ t := by nlinarith
      linarith [norm_sub_norm_le (U (x τ)) c]
    have e1 : κ * c ^ 4 = ((t ^ 4 : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I) ^ 4 := by
      rw [hcx]; push_cast
      linear_combination ((t : ℂ) ^ 4 * (1 + (τ : ℂ) * Complex.I) ^ 4) * hκζ
    rw [← e1, ← mul_sub, norm_mul, hκ, one_mul]
    have e2 : U (x τ) ^ 4 - c ^ 4 = (U (x τ) - c) *
        (U (x τ) ^ 3 + U (x τ) ^ 2 * c + U (x τ) * c ^ 2 + c ^ 3) := by ring
    have h3 : ‖U (x τ) ^ 3 + U (x τ) ^ 2 * c + U (x τ) * c ^ 2 + c ^ 3‖ ≤ 108 * t ^ 3 := by
      have hU3 : ‖U (x τ)‖ ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hUn 3
      have hU2 : ‖U (x τ)‖ ^ 2 ≤ (3 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hUn 2
      have hc2 : ‖c‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcn 2
      have hc3 : ‖c‖ ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hcn 3
      calc ‖U (x τ) ^ 3 + U (x τ) ^ 2 * c + U (x τ) * c ^ 2 + c ^ 3‖ ≤
            ‖U (x τ) ^ 3 + U (x τ) ^ 2 * c + U (x τ) * c ^ 2‖ + ‖c ^ 3‖ := norm_add_le _ _
        _ ≤ ‖U (x τ) ^ 3‖ + ‖U (x τ) ^ 2 * c‖ + ‖U (x τ) * c ^ 2‖ + ‖c ^ 3‖ := by
              gcongr; exact norm_add₃_le
        _ = ‖U (x τ)‖ ^ 3 + ‖U (x τ)‖ ^ 2 * ‖c‖ + ‖U (x τ)‖ * ‖c‖ ^ 2 + ‖c‖ ^ 3 := by
              simp only [norm_mul, norm_pow]
        _ ≤ (3 * t) ^ 3 + (3 * t) ^ 2 * (2 * t) + (3 * t) * (2 * t) ^ 2 + (2 * t) ^ 3 := by
          gcongr
        _ ≤ 108 * t ^ 3 := by nlinarith [pow_pos ht0 3]
    rw [e2, norm_mul]
    calc ‖U (x τ) - c‖ * ‖U (x τ) ^ 3 + U (x τ) ^ 2 * c + U (x τ) * c ^ 2 + c ^ 3‖ ≤
          (4 * K * t ^ 2) * (108 * t ^ 3) := by gcongr
      _ = t ^ 4 * (432 * K * t) := by ring
      _ ≤ t ^ 4 / 10 := by
          have : 432 * K * t ≤ 1 / 10 := by nlinarith
          have h4 : 0 < t ^ 4 := by positivity
          nlinarith
  set f : ℝ → ℝ := fun τ => (κ * U (x τ) ^ 4).im with hf
  have hval : ∀ τ : ℝ, |τ| ≤ 1 / 4 →
      |f τ - t ^ 4 * (4 * τ - 4 * τ ^ 3)| ≤ t ^ 4 / 10 ∧
        |(κ * U (x τ) ^ 4).re - t ^ 4 * (1 - 6 * τ ^ 2 + τ ^ 4)| ≤ t ^ 4 / 10 := by
    intro τ hτ
    have h := hclose τ hτ
    rw [one_add_I_pow_four] at h
    set z := κ * U (x τ) ^ 4
    have hre : (((t ^ 4 : ℝ) : ℂ) * (((1 - 6 * τ ^ 2 + τ ^ 4 : ℝ) : ℂ) +
        ((4 * τ - 4 * τ ^ 3 : ℝ) : ℂ) * Complex.I)).re = t ^ 4 * (1 - 6 * τ ^ 2 + τ ^ 4) := by
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re]; ring
    have him : (((t ^ 4 : ℝ) : ℂ) * (((1 - 6 * τ ^ 2 + τ ^ 4 : ℝ) : ℂ) +
        ((4 * τ - 4 * τ ^ 3 : ℝ) : ℂ) * Complex.I)).im = t ^ 4 * (4 * τ - 4 * τ ^ 3) := by
      rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im]; ring
    constructor
    · have := (Complex.abs_im_le_norm _).trans h
      rwa [Complex.sub_im, him] at this
    · have := (Complex.abs_re_le_norm _).trans h
      rwa [Complex.sub_re, hre] at this
  have hcont : ContinuousOn f (Set.Icc (-(1 / 4)) (1 / 4)) := by
    refine Continuous.continuousOn ?_
    refine Complex.continuous_im.comp (continuous_const.mul ((hUc.comp ?_).pow 4))
    exact Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_const.mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hlo : f (-(1 / 4)) ≤ 0 := by
    have := (hval (-(1 / 4)) (by norm_num [abs_of_pos])).1
    have h4 : 0 < t ^ 4 := by positivity
    rw [abs_le] at this; nlinarith
  have hhi : 0 ≤ f (1 / 4) := by
    have := (hval (1 / 4) (by norm_num [abs_of_pos])).1
    have h4 : 0 < t ^ 4 := by positivity
    rw [abs_le] at this; nlinarith
  obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩
  have hτ' : |τ| ≤ 1 / 4 := abs_le.mpr ⟨hτ.1, hτ.2⟩
  have hre := (hval τ hτ').2
  have hrepos : 0 < (κ * U (x τ) ^ 4).re := by
    have h4 : 0 < t ^ 4 := by positivity
    have : τ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hτ', sq_abs τ]
    rw [abs_le] at hre; nlinarith [pow_nonneg (sq_nonneg τ) 2]
  refine ⟨x τ, by linarith [hxn τ hτ'], fun h0 => ?_, ?_⟩
  · rw [h0] at hrepos; simp at hrepos
  · have hz : κ * U (x τ) ^ 4 = (((κ * U (x τ) ^ 4).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa [hf] using hfτ)
    have hn : ‖κ * U (x τ) ^ 4‖ = ‖U (x τ)‖ ^ 4 := by rw [norm_mul, hκ, one_mul, norm_pow]
    rw [hz, Complex.norm_real, Real.norm_of_nonneg hrepos.le] at hn
    simp only [quartic]; rw [← hn]; ring

end Seed

/-! ## The verdict at `1:4` on the band `|d| = |c₁|` -/

section Verdict

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The `1:4` normal form to fifth order**:
`w ↦ μ w + c w² w̄ + d w̄³ + c₂ w³ w̄² + e₁ w w̄⁴ + e₀ w⁵` (for `μ⁴ = 1` the quartic terms and every
quintic term other than `w³ w̄²`, `w w̄⁴`, `w⁵` are nonresonant). -/
def nf14 (μ c d c₂ e₁ e₀ w : ℂ) : ℂ :=
  μ * w + c * w ^ 2 * conj w + d * conj w ^ 3 + c₂ * w ^ 3 * conj w ^ 2 + e₁ * w * conj w ^ 4 +
    e₀ * w ^ 5

/-- **The decisive fifth-order quantity on the band `|d| = |c₁|`**:
`Λ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄))`. In the rotating frame (`A = μ̄c₁`, `B = μ̄d`) the neutral
ray is `w⁴/|w|⁴ = u₀ = −Ā/B̄`, `ν = μ̄(c₂ + e₁ ū₀ + e₀ u₀)` is the fifth-order rate on it and
`Λ = Re(Ā ν) = Re(A) (Re ν + (Im A/Re A) Im ν)` (radial rate plus the angular rate times the
slope `Im A/Re A` of the centre direction of the blown-up flow). -/
def r14BoundaryCoeff (c d c₂ e₁ e₀ : ℂ) : ℝ :=
  (conj c * (c₂ - e₁ * c / d - e₀ * conj c / conj d)).re

/-- `b ≤ a − (κ/2) a³` from `b² ≤ a² − κ a⁴` (`a, b ≥ 0`). -/
@[tmio T, powerlib_foundation] private theorem sqrt_step4 {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ^ 2 ≤ a ^ 2 - κ * a ^ 4) : b ≤ a - κ / 2 * a ^ 3 := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0] at h ⊢
    have : b ^ 2 ≤ 0 := by simpa using h
    nlinarith
  · have h1 : κ * a ^ 2 ≤ 1 := by
      have : κ * a ^ 4 ≤ a ^ 2 := by nlinarith [sq_nonneg b]
      have h2 : 0 < a ^ 2 := by positivity
      nlinarith
    have h0 : 0 ≤ a - κ / 2 * a ^ 3 := by nlinarith
    refine (pow_le_pow_iff_left₀ hb h0 two_ne_zero).mp ?_
    nlinarith [sq_nonneg (κ * a ^ 3)]

set_option maxHeartbeats 2000000 in
/-- **The lower rate off the fast ray.** In the rotating frame of `resonance14_boundary`
(`U(F x) = μ (U x + δ)`, `δ = cub A κ w + quint p q s w + O(|w|⁶)`, `Re A < 0`, `|γ| < 1`, `0`
Lyapunov stable), for every `λ > 0` the orbits starting in the sector `λ S ≤ 2 V − S`
(`V = quartic γ`, `S = quartic κ`; `2 V − S` vanishes on the fast ray) satisfy
`‖y‖⁴ ≤ B ‖Fᵏ y‖⁴ (1 + B k ‖y‖⁴)`: the sector `θ S ≤ V − S/2` is forward invariant and
`v = V − (1/2 + θ/2) S ≍ |w|⁴` on it with `v ∘ F ≥ v − C v²` (`step_sector`;
`AlgebraicRate.pow_iterate_lower` for `min v (v 0)`). -/
@[tmio T, powerlib_foundation] private theorem rate_off_fast_ray {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ A κ γ p q s : ℂ} {K r₀ : ℝ} (hl : A.re < 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ < 1) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hLS : Map.LyapunovStable F 0)
    (hloc : ∀ x : ℝ², ‖x‖ < r₀ → ‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖)
    (hstep : ∀ x : ℝ², ‖x‖ < r₀ → ∃ δ : ℂ, U (F x) = μ * (U x + δ) ∧
      ‖δ - cub A κ (U x) - quint p q s (U x)‖ ≤ K * ‖U x‖ ^ 6)
    (hVrot : ∀ g z : ℂ, quartic g (μ * z) = quartic g z) {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ' > 0, ∃ B' > 0, ∀ y : ℝ², ‖y‖ < δ' →
      lam * quartic κ (U y) ≤ 2 * quartic γ (U y) - quartic κ (U y) → ∀ k : ℕ,
        ‖y‖ ^ 4 ≤ B' * ‖F^[k] y‖ ^ 4 * (1 + B' * k * ‖y‖ ^ 4) := by
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  set g := ‖γ‖ with hg
  have hS0 : ∀ z : ℂ, 0 ≤ quartic κ z := fun z => by
    have := (quartic_bounds (γ := κ) z).1
    rw [hκn, sub_self, zero_mul] at this; exact this
  set g' := 1 - g with hg'
  have hg'0 : 0 < g' := by rw [hg']; linarith
  set t := -A.re with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  set θ := min (lam / 2) (1 / 4) with hθdef
  have hθ0 : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθl : θ ≤ lam / 2 := min_le_left _ _
  have hθ4 : θ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r₃, hr₃, -, C₃, hC₃, hst₃⟩ := step_sector (p := p) (q := q) (s := s) hl hk hγ
    hγn.le hK hθ0 (by linarith)
  obtain ⟨r₄, hr₄, -, C₄, hC₄, hst₄⟩ := step_sector (p := p) (q := q) (s := s) hl hk hγ
    hγn.le hK (half_pos hθ0) (by linarith)
  set c₂ := θ * g' / (2 * θ + 1) with hc₂
  have hc₂0 : 0 < c₂ := div_pos (mul_pos hθ0 hg'0) (by linarith)
  set Cr := C₄ / c₂ ^ 2 with hCr
  have hCr0 : 0 ≤ Cr := div_nonneg hC₄ (sq_nonneg _)
  set ρw := min (min (min r₃ r₄) 1) (min (min (2 * t * θ * g' / (C₃ + 1))
    (5 / 8 * g' / (C₃ + 1))) (1 / (4 * Cr + 4))) with hρw
  have hρw0 : 0 < ρw := lt_min (lt_min (lt_min hr₃ hr₄) one_pos)
    (lt_min (lt_min (div_pos (mul_pos (mul_pos (mul_pos two_pos ht0) hθ0) hg'0)
      (by linarith)) (div_pos (mul_pos (by norm_num) hg'0) (by linarith)))
      (div_pos one_pos (by linarith)))
  set ρ := min r₀ (ρw / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hr₀ (half_pos hρw0)
  -- the facts at one point of the ball
  have hpt' : ∀ z : ℝ², ‖z‖ < ρ → (‖z‖ / 2 ≤ ‖U z‖ ∧ ‖U z‖ ≤ 2 * ‖z‖) ∧
      (0 ≤ quartic γ (U z) - (1 / 2 + θ) * quartic κ (U z) →
        0 ≤ quartic γ (U (F z)) - (1 / 2 + θ) * quartic κ (U (F z))) ∧
      quartic γ (U z) - (1 / 2 + θ / 2) * quartic κ (U z) - C₄ * ‖U z‖ ^ 8 ≤
        quartic γ (U (F z)) - (1 / 2 + θ / 2) * quartic κ (U (F z)) := by
    intro z hz
    have hz0 : ‖z‖ < r₀ := hz.trans_le (min_le_left _ _)
    have hc := hloc z hz0
    obtain ⟨δ, hδ, hR⟩ := hstep z hz0
    set w := U z with hw
    have hwρ : ‖w‖ ≤ ρw := by
      have := hz.le.trans (min_le_right _ _); linarith [hc.2]
    have hw3 : ‖w‖ ≤ r₃ := hwρ.trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))
    have hw4 : ‖w‖ ≤ r₄ := hwρ.trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
    refine ⟨hc, fun hL => ?_, ?_⟩
    · rw [hδ, hVrot, hVrot]
      have h3 := hst₃ w δ hw3 hR
      rw [← ht] at h3
      set r := ‖w‖ with hr
      have hr0 : 0 ≤ r := norm_nonneg _
      have hr1 : r ≤ 1 := hwρ.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hsq : r ^ 2 ≤ r := by nlinarith
      have hrA : r ≤ 2 * t * θ * g' / (C₃ + 1) := hwρ.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      have hrB : r ≤ 5 / 8 * g' / (C₃ + 1) := hwρ.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      have hC3r : C₃ * r ^ 2 ≤ 2 * t * θ * g' ∧ C₃ * r ^ 2 ≤ 5 / 8 * g' := by
        rw [le_div_iff₀ (by linarith)] at hrA hrB
        have h1 : C₃ * r ^ 2 ≤ C₃ * r := mul_le_mul_of_nonneg_left hsq hC₃
        constructor <;> nlinarith
      have hVlow := (quartic_bounds (γ := γ) w).1
      rw [← hr, ← hg, ← hg'] at hVlow
      have hSw := hS0 w
      have hr4 : 0 ≤ r ^ 4 := by positivity
      have hr6 : 0 ≤ r ^ 6 := by positivity
      by_cases hSc : g' / 2 * r ^ 4 ≤ quartic κ w
      · have e1 : 4 * t * θ * r ^ 2 * (g' / 2 * r ^ 4) ≤ 4 * t * θ * r ^ 2 * quartic κ w :=
          mul_le_mul_of_nonneg_left hSc (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            ht0.le) hθ0.le) (sq_nonneg r))
        have e2 : C₃ * r ^ 8 ≤ 2 * t * θ * g' * r ^ 6 := by
          have := mul_le_mul_of_nonneg_right hC3r.1 hr6
          calc C₃ * r ^ 8 = C₃ * r ^ 2 * r ^ 6 := by ring
            _ ≤ _ := this
        linarith
      · push Not at hSc
        have e2 : C₃ * r ^ 8 ≤ 5 / 8 * g' * r ^ 4 := by
          have h44 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
          have : C₃ * r ^ 4 ≤ 5 / 8 * g' := le_trans
            (mul_le_mul_of_nonneg_left h44 hC₃) hC3r.2
          have := mul_le_mul_of_nonneg_right this hr4
          calc C₃ * r ^ 8 = C₃ * r ^ 4 * r ^ 4 := by ring
            _ ≤ _ := this
        have e3 : 0 ≤ 4 * t * θ * r ^ 2 * quartic κ w :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0.le) hθ0.le)
            (sq_nonneg r)) hSw
        have e4 : (1 / 2 + θ) * quartic κ w ≤ 3 / 4 * (g' / 2 * r ^ 4) := by
          have : (1 / 2 + θ) * quartic κ w ≤ 3 / 4 * quartic κ w :=
            mul_le_mul_of_nonneg_right (by linarith) hSw
          linarith
        linarith
    · rw [hδ, hVrot, hVrot]
      have h4 := hst₄ w δ hw4 hR
      rw [← ht] at h4
      have := mul_nonneg (mul_nonneg ht0.le hθ0.le) (mul_nonneg (sq_nonneg ‖w‖) (hS0 w))
      linarith
  obtain ⟨δL, hδL, hball⟩ := hLS ρ hρ0
  have hB'0 : 0 < 512 / c₂ + 64 * Cr + 1 := by
    have := div_pos (by norm_num : (0 : ℝ) < 512) hc₂0; linarith
  refine ⟨min δL ρ, lt_min hδL hρ0, 512 / c₂ + 64 * Cr + 1, hB'0,
    fun y hy hsec k => ?_⟩
  have hin : ∀ j, ‖F^[j] y‖ < ρ := fun j => by
    simpa using hball y (by simpa using hy.trans_le (min_le_left _ _)) j
  -- the sector along the orbit
  have hsecj : ∀ j, 0 ≤ quartic γ (U (F^[j] y)) - (1 / 2 + θ) * quartic κ (U (F^[j] y)) := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id]
      have h1 := hS0 (U y)
      have h2 : 2 * θ * quartic κ (U y) ≤ lam * quartic κ (U y) :=
        mul_le_mul_of_nonneg_right (by linarith) h1
      linarith
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hpt' _ (hin j)).2.1 ih
  set v : ℕ → ℝ := fun j =>
    quartic γ (U (F^[j] y)) - (1 / 2 + θ / 2) * quartic κ (U (F^[j] y)) with hvdef
  -- `c₂ |w|⁴ ≤ v ≤ 2 |w|⁴` in the sector
  have hvb : ∀ j, c₂ * ‖U (F^[j] y)‖ ^ 4 ≤ v j ∧ v j ≤ 2 * ‖U (F^[j] y)‖ ^ 4 := by
    intro j
    set w := U (F^[j] y)
    have h1 := hsecj j
    have h2 := (quartic_bounds (γ := γ) w).1
    have h3 := (quartic_bounds (γ := γ) w).2
    have h4 := hS0 w
    rw [← hg] at h2 h3
    rw [← hg'] at h2
    simp only [hvdef]
    constructor
    · have e1 := mul_le_mul_of_nonneg_left h2 hθ0.le
      have e2 := mul_nonneg (by linarith : (0 : ℝ) ≤ θ + 1) h1
      calc c₂ * ‖w‖ ^ 4 = θ * (g' * ‖w‖ ^ 4) / (2 * θ + 1) := by rw [hc₂]; ring
        _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; linarith
    · have : 0 ≤ (1 / 2 + θ / 2) * quartic κ w := mul_nonneg (by linarith) h4
      have : (1 + g) * ‖w‖ ^ 4 ≤ 2 * ‖w‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith [hγn]) (by positivity)
      linarith
  have hstepv : ∀ j, v j - Cr * v j ^ 2 ≤ v (j + 1) := by
    intro j
    have h := (hpt' _ (hin j)).2.2
    have hj := (hvb j).1
    have hv0 : 0 ≤ ‖U (F^[j] y)‖ ^ 4 := by positivity
    have e1 : C₄ * ‖U (F^[j] y)‖ ^ 8 ≤ Cr * v j ^ 2 := by
      have hsq : (c₂ * ‖U (F^[j] y)‖ ^ 4) ^ 2 ≤ v j ^ 2 :=
        pow_le_pow_left₀ (by positivity) hj 2
      rw [hCr, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc₂0 2)]
      have := mul_le_mul_of_nonneg_left hsq hC₄
      linarith
    simp only [hvdef, Function.iterate_succ_apply']
    simp only [hvdef] at e1
    linarith
  have hsmall : ∀ j, Cr * v j ≤ 1 / 2 := by
    intro j
    have hj := (hvb j).2
    obtain ⟨⟨-, hc2⟩, -, -⟩ := hpt' _ (hin j)
    have hw1 : ‖U (F^[j] y)‖ < 2 * ρ := by linarith [hin j]
    have h2ρ : 2 * ρ ≤ ρw := by linarith [min_le_right r₀ (ρw / 2)]
    have hρw1 : ρw ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hρwC : ρw ≤ 1 / (4 * Cr + 4) := (min_le_right _ _).trans (min_le_right _ _)
    set r := ‖U (F^[j] y)‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r ≤ 1 := by linarith
    have hr4 : r ^ 4 ≤ r := pow_le_of_le_one hr0 hr1 (by norm_num)
    have hrC : r * (4 * Cr + 4) ≤ 1 := by
      rw [le_div_iff₀ (by linarith)] at hρwC
      nlinarith
    have : Cr * v j ≤ Cr * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hCr0
    nlinarith
  -- the lower bound along the orbit (`pow_iterate_lower` for `min v (v 0)`)
  set u : ℕ → ℝ := fun j => min (v j) (v 0) with hudef
  have hv0 : ∀ j, 0 ≤ v j := fun j =>
    le_trans (mul_nonneg hc₂0.le (by positivity)) (hvb j).1
  have hu := AlgebraicRate.pow_iterate_lower (m := 1) (v := u) (C := Cr) le_rfl
    (fun j => le_min (hv0 j) (hv0 0)) hCr0 (fun j => by simp [hudef])
    (by simpa [hudef] using hsmall 0) (fun j => by
      simp only [hudef]
      rw [show (1 + 1 : ℕ) = 2 from rfl]
      have hf : ∀ a b : ℝ, a ≤ b → Cr * b ≤ 1 / 2 →
          a - Cr * a ^ 2 ≤ b - Cr * b ^ 2 := fun a b hab hb => by
        have h1 : Cr * a ≤ Cr * b := mul_le_mul_of_nonneg_left hab hCr0
        have h2 : 0 ≤ (b - a) * (1 - Cr * a - Cr * b) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hs := hstepv j
      rcases le_total (v j) (v 0) with h | h
      · rw [min_eq_left h]
        refine le_min hs ?_
        have : 0 ≤ Cr * v j ^ 2 := mul_nonneg hCr0 (sq_nonneg _)
        linarith
      · rw [min_eq_right h]
        refine le_min ((hf _ _ h (hsmall j)).trans hs) ?_
        have : 0 ≤ Cr * v 0 ^ 2 := mul_nonneg hCr0 (sq_nonneg _)
        linarith) k
  simp only [pow_one, Nat.cast_one, mul_one, hudef, min_self] at hu
  have huk : min (v k) (v 0) ≤ v k := min_le_left _ _
  have hv0k : v 0 ≤ v k * (1 + 2 * Cr * k * v 0) :=
    hu.trans (mul_le_mul_of_nonneg_right huk (by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCr0)
        (Nat.cast_nonneg k)) (hv0 0)
      linarith))
  -- back to the norm
  obtain ⟨⟨hy1, hy2⟩, -, -⟩ := hpt' y (hin 0)
  obtain ⟨⟨-, hz2⟩, -, -⟩ := hpt' _ (hin k)
  have hyv : c₂ * (‖y‖ ^ 4 / 16) ≤ v 0 := by
    refine le_trans ?_ (hvb 0).1
    simp only [Function.iterate_zero, id]
    have : ‖y‖ ^ 4 / 16 ≤ ‖U y‖ ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hy1 4
      calc ‖y‖ ^ 4 / 16 = (‖y‖ / 2) ^ 4 := by ring
        _ ≤ _ := this
    simpa using mul_le_mul_of_nonneg_left this hc₂0.le
  have hv0y : v 0 ≤ 32 * ‖y‖ ^ 4 := by
    refine (hvb 0).2.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hy2 4
    simp only [Function.iterate_zero, id] at this ⊢
    nlinarith
  have hvkz : v k ≤ 32 * ‖F^[k] y‖ ^ 4 := by
    refine (hvb k).2.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hz2 4
    nlinarith
  set B' := 512 / c₂ + 64 * Cr + 1 with hB'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfac : 1 + 2 * Cr * k * v 0 ≤ 1 + B' * k * ‖y‖ ^ 4 := by
    have h1 : 2 * Cr * v 0 ≤ 64 * Cr * ‖y‖ ^ 4 := by
      have := mul_le_mul_of_nonneg_left hv0y (by linarith : (0 : ℝ) ≤ 2 * Cr)
      linarith
    have h2 : 64 * Cr * ‖y‖ ^ 4 ≤ B' * ‖y‖ ^ 4 := by
      have : 64 * Cr ≤ B' := by
        have : 0 ≤ 512 / c₂ := div_nonneg (by norm_num) hc₂0.le
        linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hk0
    linarith
  have h512 : 512 / c₂ ≤ B' := by linarith
  have hy4 : ‖y‖ ^ 4 ≤ 16 / c₂ * v 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₂0]; linarith
  have h16 : 0 ≤ 16 / c₂ := div_nonneg (by norm_num) hc₂0.le
  have hc0 : 0 ≤ 1 + 2 * Cr * k * v 0 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCr0) hk0)
      (hv0 0)
    linarith
  have hc1 : 0 ≤ 1 + B' * k * ‖y‖ ^ 4 := hc0.trans hfac
  calc ‖y‖ ^ 4 ≤ 16 / c₂ * v 0 := hy4
    _ ≤ 16 / c₂ * (v k * (1 + 2 * Cr * k * v 0)) := mul_le_mul_of_nonneg_left hv0k h16
    _ ≤ 16 / c₂ * (32 * ‖F^[k] y‖ ^ 4 * (1 + B' * k * ‖y‖ ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hvkz hfac hc0 (by positivity)) h16
    _ = 512 / c₂ * ‖F^[k] y‖ ^ 4 * (1 + B' * k * ‖y‖ ^ 4) := by ring
    _ ≤ B' * ‖F^[k] y‖ ^ 4 * (1 + B' * k * ‖y‖ ^ 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h512 (by positivity)) hc1

set_option maxHeartbeats 2000000 in
/-- **The upper rate in the sector around the fast ray.** In the rotating frame of
`resonance14_boundary` (as in `rate_off_fast_ray`), for every `λ > 0` the orbits that stay in the
closed sector `2 V − S ≤ λ S` around the fast ray (`V = quartic γ`, `S = quartic κ`) satisfy
`‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²`: there `V ∘ F ≤ V − c |w|² V` (`step_fast`), so
`v = √V ≍ |w|²` decreases by `(c/4) v²` per step (`AlgebraicRate.pow_iterate_upper`, `m = 1`). -/
@[tmio T, powerlib_foundation] private theorem rate_in_fast_sector {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ A κ γ p q s : ℂ} {K r₀ : ℝ} (hl : A.re < 0) (hk : κ * conj κ = 1)
    (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ < 1) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hLS : Map.LyapunovStable F 0)
    (hloc : ∀ x : ℝ², ‖x‖ < r₀ → ‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖)
    (hstep : ∀ x : ℝ², ‖x‖ < r₀ → ∃ δ : ℂ, U (F x) = μ * (U x + δ) ∧
      ‖δ - cub A κ (U x) - quint p q s (U x)‖ ≤ K * ‖U x‖ ^ 6)
    (hVrot : ∀ g z : ℂ, quartic g (μ * z) = quartic g z) {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ' > 0, ∃ A' > 0, ∃ B' > 0, ∀ y : ℝ², ‖y‖ < δ' →
      (∀ j : ℕ, 2 * quartic γ (U (F^[j] y)) - quartic κ (U (F^[j] y)) ≤
        lam * quartic κ (U (F^[j] y))) → ∀ k : ℕ,
        ‖F^[k] y‖ ^ 2 * (1 + A' * k * ‖y‖ ^ 2) ≤ B' * ‖y‖ ^ 2 := by
  set g := ‖γ‖ with hg
  have hg1 : 0 < 1 - g := by linarith
  have hg0 : 0 ≤ g := norm_nonneg _
  obtain ⟨r₁, hr₁, -, c, hc, hst⟩ := step_fast (p := p) (q := q) (s := s) hl hk hγ hγn hK hlam
  set ρ := min r₀ (r₁ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hr₀ (half_pos hr₁)
  have hV0 : ∀ z : ℂ, 0 ≤ quartic γ z := fun z =>
    le_trans (mul_nonneg hg1.le (by positivity)) (quartic_bounds (γ := γ) z).1
  obtain ⟨δL, hδL, hball⟩ := hLS ρ hρ0
  refine ⟨min δL ρ, lt_min hδL hρ0, c * (1 - g) / 16, by positivity, 32 / (1 - g),
    by positivity, fun y hy hsec k => ?_⟩
  have hin : ∀ j, ‖F^[j] y‖ < ρ := fun j => by
    simpa using hball y (by simpa using hy.trans_le (min_le_left _ _)) j
  set v : ℕ → ℝ := fun j => Real.sqrt (quartic γ (U (F^[j] y))) with hvdef
  have hv0 : ∀ j, 0 ≤ v j := fun j => Real.sqrt_nonneg _
  -- `(1 − g) |w|² ≤ √V ≤ 2 |w|²`
  have hvb : ∀ j, (1 - g) * ‖U (F^[j] y)‖ ^ 2 ≤ v j ∧ v j ≤ 2 * ‖U (F^[j] y)‖ ^ 2 := by
    intro j
    set w := U (F^[j] y)
    have h1 := (quartic_bounds (γ := γ) w).1
    have h2 := (quartic_bounds (γ := γ) w).2
    rw [← hg] at h1 h2
    have hw4 : 0 ≤ ‖w‖ ^ 4 := by positivity
    constructor
    · rw [Real.le_sqrt (by positivity) (hV0 _)]
      have : (1 - g) ^ 2 * ‖w‖ ^ 4 ≤ (1 - g) * ‖w‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hw4
      calc ((1 - g) * ‖w‖ ^ 2) ^ 2 = (1 - g) ^ 2 * ‖w‖ ^ 4 := by ring
        _ ≤ _ := by linarith
    · calc v j ≤ Real.sqrt ((2 * ‖w‖ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = _ := Real.sqrt_sq (by positivity)
  -- the step of `√V` in the sector (`step_fast`)
  have hstepv : ∀ j, v (j + 1) ≤ v j - c / 4 * v j ^ 2 := by
    intro j
    have hz := hin j
    have hz0 : ‖F^[j] y‖ < r₀ := hz.trans_le (min_le_left _ _)
    obtain ⟨δ, hδ, hR⟩ := hstep _ hz0
    have hw : ‖U (F^[j] y)‖ ≤ r₁ := by
      have h1 := (hloc _ hz0).2
      have h2 : ‖F^[j] y‖ < r₁ / 2 := hz.trans_le (min_le_right _ _)
      linarith
    have hdec := hst _ δ hw hR (hsec j)
    have hVn : quartic γ (U (F^[j + 1] y)) ≤ quartic γ (U (F^[j] y)) -
        c * ‖U (F^[j] y)‖ ^ 2 * quartic γ (U (F^[j] y)) := by
      rw [Function.iterate_succ_apply', hδ, hVrot]; exact hdec
    have hwa := (hvb j).2
    set a := v j with ha
    set b := v (j + 1) with hb
    have ha2 : a ^ 2 = quartic γ (U (F^[j] y)) := Real.sq_sqrt (hV0 _)
    have hb2 : b ^ 2 = quartic γ (U (F^[j + 1] y)) := Real.sq_sqrt (hV0 _)
    have ha0 : 0 ≤ a := hv0 j
    have hb0 : 0 ≤ b := hv0 (j + 1)
    have hb3 : b ^ 2 ≤ a ^ 2 - c / 2 * a ^ 3 := by
      have : c / 2 * a ^ 3 ≤ c * ‖U (F^[j] y)‖ ^ 2 * quartic γ (U (F^[j] y)) := by
        rw [← ha2]
        have := mul_le_mul_of_nonneg_left hwa (by positivity : 0 ≤ c * a ^ 2)
        nlinarith
      linarith
    rcases ha0.eq_or_lt with h0 | hpos
    · rw [← h0] at hb3 ⊢
      have : b ^ 2 ≤ 0 := by simpa using hb3
      nlinarith
    · have h1 : c / 2 * a ≤ 1 := by
        have : c / 2 * a ^ 3 ≤ a ^ 2 := by nlinarith [sq_nonneg b]
        have h2 : 0 < a ^ 2 := by positivity
        nlinarith
      have h0 : 0 ≤ a - c / 4 * a ^ 2 := by nlinarith
      refine (pow_le_pow_iff_left₀ hb0 h0 two_ne_zero).mp ?_
      nlinarith [sq_nonneg (c / 4 * a ^ 2)]
  have hu := AlgebraicRate.pow_iterate_upper (m := 1) (v := v) (c := c / 4) hv0 (by positivity)
    (fun j => by rw [show (1 + 1 : ℕ) = 2 from rfl]; exact hstepv j) k
  simp only [pow_one, Nat.cast_one, one_mul] at hu
  -- back to the norm
  have hy0 : ‖y‖ < r₀ := (hin 0).trans_le (min_le_left _ _)
  have hyU := hloc y hy0
  have hkU := hloc _ ((hin k).trans_le (min_le_left _ _))
  have hv0l : (1 - g) * (‖y‖ ^ 2 / 4) ≤ v 0 := by
    refine le_trans ?_ (hvb 0).1
    have : ‖y‖ ^ 2 / 4 ≤ ‖U (F^[0] y)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hyU.1 2
      calc ‖y‖ ^ 2 / 4 = (‖y‖ / 2) ^ 2 := by ring
        _ ≤ _ := this
    exact mul_le_mul_of_nonneg_left this hg1.le
  have hv0u : v 0 ≤ 8 * ‖y‖ ^ 2 := by
    refine (hvb 0).2.trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hyU.2 2
    change 2 * ‖U y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2
    nlinarith
  have hvk : (1 - g) * (‖F^[k] y‖ ^ 2 / 4) ≤ v k := by
    refine le_trans ?_ (hvb k).1
    have : ‖F^[k] y‖ ^ 2 / 4 ≤ ‖U (F^[k] y)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hkU.1 2
      calc ‖F^[k] y‖ ^ 2 / 4 = (‖F^[k] y‖ / 2) ^ 2 := by ring
        _ ≤ _ := this
    exact mul_le_mul_of_nonneg_left this hg1.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hf : 1 + c * (1 - g) / 16 * k * ‖y‖ ^ 2 ≤ 1 + c / 4 * k * v 0 := by
    have := mul_le_mul_of_nonneg_left hv0l (by positivity : (0 : ℝ) ≤ c / 4 * k)
    nlinarith
  have h1 : (1 - g) / 4 * (‖F^[k] y‖ ^ 2 * (1 + c * (1 - g) / 16 * k * ‖y‖ ^ 2)) ≤
      8 * ‖y‖ ^ 2 := by
    calc (1 - g) / 4 * (‖F^[k] y‖ ^ 2 * (1 + c * (1 - g) / 16 * k * ‖y‖ ^ 2))
        = ((1 - g) * (‖F^[k] y‖ ^ 2 / 4)) * (1 + c * (1 - g) / 16 * k * ‖y‖ ^ 2) := by ring
      _ ≤ v k * (1 + c / 4 * k * v 0) := mul_le_mul hvk hf (by positivity) (hv0 k)
      _ ≤ v 0 := hu
      _ ≤ 8 * ‖y‖ ^ 2 := hv0u
  have e : 32 / (1 - g) * ‖y‖ ^ 2 = 32 * ‖y‖ ^ 2 / (1 - g) := by ring
  rw [e, le_div_iff₀ hg1]
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Orbits that stay in a sector around the fast ray exist (Ważewski).** In the rotating frame
of `resonance14_boundary` (as in `rate_off_fast_ray`), with `F` and `U` continuous and
`‖U x − cplx x‖ ≤ K₀ ‖x‖²`: for every `0 < λ ≤ 1/2` there is `r₁ > 0` such that, for every
direction `ζ` of the fast ray (`(2γ − κ) ζ⁴ = 1`; four of them) and every `0 < r < r₁`, some
start `cplx y = r ζ (1 + iτ)`, `|τ| ≤ 1`, has `2 V − S ≤ λ S` along its whole orbit. The segment
`τ ↦ r ζ (1 + iτ)` crosses the sector; with `ξ = ζ̄²` (`ξ² = 2γ − κ`, `ξ ζ² = 1`) its ends are
strictly off it, with `Im (ξ U²)` of opposite signs. Strictly
off the sector the side `sign Im (ξ (μ̄ʲ U(Fʲ y))²)` (rotating frame) is defined, and it is kept
forever once the orbit leaves (`step_side`), so no orbit leaves on both sides;
`Map.Wazewski.exists_stay_of_exits` on `ℕ × ℝ²` (time and point) gives a start that never leaves. -/
@[tmio T, powerlib_foundation] private theorem exists_stay_fast_sector {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ A κ γ p q s : ℂ} {K K₀ r₀ : ℝ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (hl : A.re < 0)
    (hk : κ * conj κ = 1) (hγ : 2 * A * γ = (A - conj A) * κ) (hγn : ‖γ‖ < 1) (hK : 0 ≤ K)
    (hK₀ : 0 ≤ K₀) (hr₀ : 0 < r₀) (hLS : Map.LyapunovStable F 0) (hFc : Continuous F)
    (hUc : Continuous U) (hU : ∀ x : ℝ², ‖x‖ < r₀ → ‖U x - Map.cplx x‖ ≤ K₀ * ‖x‖ ^ 2)
    (hstep : ∀ x : ℝ², ‖x‖ < r₀ → ∃ δ : ℂ, U (F x) = μ * (U x + δ) ∧
      ‖δ - cub A κ (U x) - quint p q s (U x)‖ ≤ K * ‖U x‖ ^ 6)
    {lam : ℝ} (hlam : 0 < lam) (hlam2 : lam ≤ 1 / 2) :
    ∃ r₁ > 0, ∀ ζ : ℂ, (2 * γ - κ) * ζ ^ 4 = 1 → ∀ r : ℝ, 0 < r → r < r₁ →
      ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ j : ℕ,
        2 * quartic γ (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) -
            quartic κ (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic κ (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) := by
  have hA0 : A ≠ 0 := fun h => by rw [h, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hκn : ‖κ‖ = 1 := by
    have h1 : ‖κ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, hk, Complex.ofReal_one]
    nlinarith [norm_nonneg κ]
  have hS0 : ∀ z : ℂ, 0 ≤ quartic κ z := fun z => by
    have := (quartic_bounds (γ := κ) z).1
    rw [hκn, sub_self, zero_mul] at this; exact this
  obtain ⟨r₁, hr₁, hside⟩ := step_side (p := p) (q := q) (s := s) hl hk hγ hγn hK
    (half_pos hlam) (by linarith : lam / 2 ≤ 1 / 4)
  -- the ball in which the steps hold
  set ρ := min r₀ (min (r₁ / 2) (1 / (K₀ + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min hr₀ (lt_min (half_pos hr₁) (by positivity))
  have hUn : ∀ x : ℝ², ‖x‖ < ρ → ‖U x‖ ≤ r₁ := by
    intro x hx
    have h1 := hU x (hx.trans_le (min_le_left _ _))
    have hx1 : ‖x‖ ≤ 1 / (K₀ + 1) := hx.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx2 : ‖x‖ ≤ r₁ / 2 := hx.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hxK : K₀ * ‖x‖ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hx1; nlinarith [norm_nonneg x]
    have h2 := norm_sub_norm_le (U x) (Map.cplx x)
    rw [Map.norm_cplx] at h2
    have h3 : K₀ * ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    linarith
  -- rotations by powers of `μ̄`
  have hμc : conj μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hν4 : ∀ n : ℕ, (conj μ ^ n) ^ 4 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, h4, map_one, one_pow]
  -- one step of an orbit in the closed off-sector region keeps the region and the side
  have horb : ∀ x : ℝ², ‖x‖ < ρ → ∀ n : ℕ, ∀ ξ' : ℂ, ξ' ^ 2 = 2 * γ - κ →
      0 ≤ quartic γ (U x) - (1 / 2 + lam / 2) * quartic κ (U x) →
      0 < (ξ' * (conj μ ^ n * U x) ^ 2).im →
      0 ≤ quartic γ (U (F x)) - (1 / 2 + lam / 2) * quartic κ (U (F x)) ∧
        0 < (ξ' * (conj μ ^ (n + 1) * U (F x)) ^ 2).im := by
    intro x hx n ξ' hξ' hreg hpos
    obtain ⟨δ, hδ, hR⟩ := hstep x (hx.trans_le (min_le_left _ _))
    have hξ'' : (ξ' * (conj μ ^ n) ^ 2) ^ 2 = 2 * γ - κ := by
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hν4 n, mul_one, hξ']
    obtain ⟨h1, h2⟩ := hside (U x) δ (hUn x hx) hR hreg
    refine ⟨?_, ?_⟩
    · rw [hδ, quartic_rot hμ h4, quartic_rot hμ h4]; exact h1
    · have e1 : ξ' * (conj μ ^ (n + 1) * U (F x)) ^ 2 =
          ξ' * (conj μ ^ n) ^ 2 * (U x + δ) ^ 2 := by
        rw [hδ, pow_succ]
        linear_combination ξ' * (conj μ ^ n) ^ 2 * (U x + δ) ^ 2 * (conj μ * μ + 1) * hμc
      have e0 : ξ' * (conj μ ^ n * U x) ^ 2 = ξ' * (conj μ ^ n) ^ 2 * U x ^ 2 := by ring
      rw [e1]; rw [e0] at hpos; exact h2 _ hξ'' hpos
  obtain ⟨δL, hδL, hball⟩ := hLS ρ hρ0
  have hin : ∀ y : ℝ², ‖y‖ < δL → ∀ j : ℕ, ‖F^[j] y‖ < ρ := fun y hy j => by
    simpa using hball y (by simpa using hy) j
  -- once strictly off the sector on one side, an orbit stays on that side
  have hkeep : ∀ y : ℝ², ‖y‖ < δL → ∀ ξ' : ℂ, ξ' ^ 2 = 2 * γ - κ → ∀ i : ℕ,
      lam * quartic κ (U (F^[i] y)) <
        2 * quartic γ (U (F^[i] y)) - quartic κ (U (F^[i] y)) →
      0 < (ξ' * (conj μ ^ i * U (F^[i] y)) ^ 2).im → ∀ m : ℕ, i ≤ m →
      0 < (ξ' * (conj μ ^ m * U (F^[m] y)) ^ 2).im := by
    intro y hy ξ' hξ' i hoff hpos
    have key : ∀ m : ℕ, i ≤ m →
        0 ≤ quartic γ (U (F^[m] y)) - (1 / 2 + lam / 2) * quartic κ (U (F^[m] y)) ∧
          0 < (ξ' * (conj μ ^ m * U (F^[m] y)) ^ 2).im := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨by linarith, hpos⟩
      | succ m hm ih =>
        rw [Function.iterate_succ_apply']
        exact horb _ (hin y hy m) m ξ' hξ' ih.1 ih.2
    exact fun m hm => (key m hm).2
  -- the arc across the sector around the fast half-ray `ℝ₊ ζ`, at distance `r`
  have hη1 : ‖2 * γ - κ‖ = 1 := by
    have hAη : A * (2 * γ - κ) = -(conj A * κ) := by linear_combination hγ
    have h := congrArg norm hAη
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_conj, hκn, mul_one] at h
    have hA : 0 < ‖A‖ := norm_pos_iff.2 hA0
    nlinarith
  refine ⟨min (min (δL / 4) (ρ / 4)) (1 / (40 * K₀ + 1)), lt_min (lt_min (by positivity)
    (by positivity)) (by positivity), fun ζ hζ r hr0 hrr => ?_⟩
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hη1, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hζc : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  -- the coordinate `ξ w²` in which the fast ray `ℝ₊ ζ` is real
  set ξ := conj ζ ^ 2 with hξdef
  have hξ : ξ ^ 2 = 2 * γ - κ := by
    rw [hξdef]
    linear_combination (-(conj ζ) ^ 4) * hζ + (2 * γ - κ) * ((ζ * conj ζ) ^ 3 +
      (ζ * conj ζ) ^ 2 + ζ * conj ζ + 1) * hζc
  have hξn : ‖ξ‖ = 1 := by rw [hξdef, norm_pow, Complex.norm_conj, hζn, one_pow]
  have hnξ : (-ξ) ^ 2 = 2 * γ - κ := by rw [neg_sq, hξ]
  have hξζ : ξ * ζ ^ 2 = 1 := by
    rw [hξdef]; linear_combination (ζ * conj ζ + 1) * hζc
  clear_value ξ
  -- strictly off the sector, the side is defined
  have hside0 : ∀ n : ℕ, ∀ w : ℂ, lam * quartic κ w < 2 * quartic γ w - quartic κ w →
      (ξ * (conj μ ^ n * w) ^ 2).im ≠ 0 := by
    intro n w hoff h0
    have hξ'' : (ξ * (conj μ ^ n) ^ 2) ^ 2 = 2 * γ - κ := by
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hν4 n, mul_one, hξ]
    have h := (fast_coord hA0 hk hγ hξ'' w).2.1
    have e0 : ξ * (conj μ ^ n * w) ^ 2 = ξ * (conj μ ^ n) ^ 2 * w ^ 2 := by ring
    rw [e0] at h0
    rw [h0] at h
    have := hS0 w
    nlinarith
  have hrK : 40 * K₀ * r ≤ 1 := by
    have h' : r ≤ 1 / (40 * K₀ + 1) := hrr.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h'
    nlinarith
  set arc : ℝ → ℝ² := fun τ => Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) with harc
  have harcc : Continuous arc :=
    Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_const.mul
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hcarc : ∀ τ : ℝ, Map.cplx (arc τ) = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) :=
    fun τ => Map.cplx_ofCplx _
  have harcn : ∀ τ : ℝ, ‖arc τ‖ = r * ‖1 + (τ : ℂ) * Complex.I‖ := fun τ => by
    rw [harc, Map.norm_ofCplx, norm_mul, norm_mul, Complex.norm_real, hζn, mul_one,
      Real.norm_of_nonneg hr0.le]
  have harc2 : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ‖arc τ‖ ≤ 2 * r := fun τ hτ => by
    rw [harcn]
    have : ‖1 + (τ : ℂ) * Complex.I‖ ≤ 2 := by
      calc ‖1 + (τ : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |τ| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
        _ ≤ 2 := by linarith [abs_le.mpr ⟨hτ.1, hτ.2⟩]
    nlinarith
  have hrδ : 2 * r < δL := by
    have : r < δL / 4 := hrr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hrρ : 2 * r < ρ := by
    have : r < ρ / 4 := hrr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  -- the two ends of the arc are strictly off the sector, on opposite sides
  have hend : ∀ τ : ℝ, τ ^ 2 = 1 →
      lam * quartic κ (U (arc τ)) < 2 * quartic γ (U (arc τ)) - quartic κ (U (arc τ)) ∧
        0 < τ * (ξ * U (arc τ) ^ 2).im := by
    intro τ hτ
    have hτa : |τ| = 1 :=
      (pow_left_inj₀ (abs_nonneg τ) zero_le_one two_ne_zero).1 (by rw [sq_abs, hτ, one_pow])
    have hτm : τ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hτa.le
    have h2r := harc2 τ hτm
    set w := U (arc τ) with hw
    set c := Map.cplx (arc τ) with hc
    have hcn : ‖c‖ ≤ 2 * r := by rw [hc, Map.norm_cplx]; exact h2r
    have hK4 : 4 * K₀ * r ^ 2 ≤ r / 10 := by
      have : 4 * K₀ * r ^ 2 = (40 * K₀ * r) * r / 10 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hrK hr0.le
      linarith
    have hwc : ‖w - c‖ ≤ 4 * K₀ * r ^ 2 := by
      have h1 := hU (arc τ) (by linarith [hrρ, min_le_left r₀ (min (r₁ / 2) (1 / (K₀ + 1)))])
      have h4 : ‖arc τ‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2r 2
      have h5 := mul_le_mul_of_nonneg_left h4 hK₀
      rw [hw, hc]
      linarith
    have hwn : ‖w + c‖ ≤ 5 * r := by
      have h1 : ‖w + c‖ ≤ ‖w - c‖ + 2 * ‖c‖ := by
        have : w + c = (w - c) + 2 * c := by ring
        rw [this]
        calc ‖(w - c) + 2 * c‖ ≤ ‖w - c‖ + ‖2 * c‖ := norm_add_le _ _
          _ = ‖w - c‖ + 2 * ‖c‖ := by rw [norm_mul]; norm_num
      linarith
    have hz0 : ξ * c ^ 2 = ((2 * τ * r ^ 2 : ℝ) : ℂ) * Complex.I := by
      rw [hc, hcarc]; push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hτc : (τ : ℂ) ^ 2 = 1 := by exact_mod_cast hτ
      linear_combination (r : ℂ) ^ 2 * (1 + (τ : ℂ) * Complex.I) ^ 2 * hξζ +
        (r : ℂ) ^ 2 * (τ : ℂ) ^ 2 * hI - (r : ℂ) ^ 2 * hτc
    have hdz : ‖ξ * w ^ 2 - ξ * c ^ 2‖ ≤ r ^ 2 / 2 := by
      have e : ξ * w ^ 2 - ξ * c ^ 2 = ξ * ((w - c) * (w + c)) := by ring
      rw [e, norm_mul, hξn, one_mul, norm_mul]
      calc ‖w - c‖ * ‖w + c‖ ≤ (r / 10) * (5 * r) :=
            mul_le_mul (hwc.trans hK4) hwn (norm_nonneg _) (by positivity)
        _ = r ^ 2 / 2 := by ring
    rw [hz0] at hdz
    have hre := (Complex.abs_re_le_norm _).trans hdz
    have him := (Complex.abs_im_le_norm _).trans hdz
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero] at hre
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at him
    obtain ⟨hzn, h2VS, hNS, -⟩ := fast_coord hA0 hk hγ hξ w
    set x := (ξ * w ^ 2).re
    set y := (ξ * w ^ 2).im
    have h3 : |τ * (y - 2 * τ * r ^ 2)| ≤ r ^ 2 / 2 := by rw [abs_mul, hτa, one_mul]; exact him
    have e : τ * (y - 2 * τ * r ^ 2) = τ * y - 2 * r ^ 2 := by
      rw [mul_sub, show τ * (2 * τ * r ^ 2) = 2 * τ ^ 2 * r ^ 2 by ring, hτ]; ring
    rw [e] at h3
    have hr2 : 0 < r ^ 2 := pow_pos hr0 2
    have hτy : r ^ 2 ≤ τ * y := by linarith [(abs_le.mp h3).1]
    refine ⟨?_, by linarith⟩
    have hN0 : 0 < A.re ^ 2 + A.im ^ 2 := by
      have : A.re ≠ 0 := hl.ne
      positivity
    have hSle : quartic κ w ≤ 2 * (x ^ 2 + y ^ 2) := by
      have e2 : (A.re ^ 2 + A.im ^ 2) * (2 * (x ^ 2 + y ^ 2)) - 2 * (A.re * x - A.im * y) ^ 2 =
          2 * (A.re * y + A.im * x) ^ 2 := by ring
      have h1 : 2 * (A.re * x - A.im * y) ^ 2 ≤ (A.re ^ 2 + A.im ^ 2) * (2 * (x ^ 2 + y ^ 2)) := by
        have := sq_nonneg (A.re * y + A.im * x)
        linarith
      rw [← hNS] at h1
      exact le_of_mul_le_mul_left h1 hN0
    have hxy : x ^ 2 < y ^ 2 := by
      have h2 : r ^ 2 ≤ |y| := by
        have : |τ * y| = |y| := by rw [abs_mul, hτa, one_mul]
        linarith [le_abs_self (τ * y)]
      have h7 : x ^ 2 ≤ (r ^ 2 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have h8 : (r ^ 2) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ hr2.le h2 2
      have h9 : 0 < (r ^ 2) ^ 2 := pow_pos hr2 2
      linarith
    have hS := hS0 w
    have : lam * quartic κ w ≤ 1 / 2 * quartic κ w := mul_le_mul_of_nonneg_right hlam2 hS
    linarith
  -- the exit argument on `ℕ × ℝ²` (time, point): the side is read in the rotating frame
  set G : ℕ × ℝ² → ℕ × ℝ² := Prod.map Nat.succ F with hGdef
  have hGc : Continuous G := (continuous_of_discreteTopology (f := Nat.succ)).prodMap hFc
  have hGj : ∀ (j : ℕ) (x : ℝ²), G^[j] (0, x) = (j, F^[j] x) := by
    intro j x
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have hq : ∀ g : ℂ, Continuous fun w : ℂ => quartic g w := fun g => by
    unfold quartic; fun_prop
  have hcq : ∀ g : ℂ, Continuous fun z : ℕ × ℝ² => quartic g (U z.2) := fun g =>
    (hq g).comp (hUc.comp continuous_snd)
  have hcS : Continuous fun z : ℕ × ℝ² => (ξ * (conj μ ^ z.1 * U z.2) ^ 2).im :=
    Complex.continuous_im.comp (continuous_const.mul
      ((((continuous_of_discreteTopology (f := fun n : ℕ => conj μ ^ n)).comp
        continuous_fst).mul (hUc.comp continuous_snd)).pow 2))
  have hcoff : Continuous fun z : ℕ × ℝ² =>
      2 * quartic γ (U z.2) - quartic κ (U z.2) := ((hcq γ).const_mul 2).sub (hcq κ)
  have hLo : IsOpen {z : ℕ × ℝ² | lam * quartic κ (U z.2) <
      2 * quartic γ (U z.2) - quartic κ (U z.2) ∧ 0 < (ξ * (conj μ ^ z.1 * U z.2) ^ 2).im} :=
    (isOpen_lt ((hcq κ).const_mul lam) hcoff).inter (isOpen_lt continuous_const hcS)
  have hRo : IsOpen {z : ℕ × ℝ² | lam * quartic κ (U z.2) <
      2 * quartic γ (U z.2) - quartic κ (U z.2) ∧ (ξ * (conj μ ^ z.1 * U z.2) ^ 2).im < 0} :=
    (isOpen_lt ((hcq κ).const_mul lam) hcoff).inter (isOpen_lt hcS continuous_const)
  have hm1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm2 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨t, hts, hstay⟩ := Map.Wazewski.exists_stay_of_exits hGc
    (γ := fun τ : ℝ => ((0 : ℕ), arc τ)) (continuous_const.prodMk harcc) isPreconnected_Icc
    (S := {z : ℕ × ℝ² | 2 * quartic γ (U z.2) - quartic κ (U z.2) ≤
      lam * quartic κ (U z.2)}) hLo hRo (fun τ _ j => by
      rw [hGj]
      by_cases h : 2 * quartic γ (U (F^[j] (arc τ))) - quartic κ (U (F^[j] (arc τ))) ≤
          lam * quartic κ (U (F^[j] (arc τ)))
      · exact Or.inl h
      · push Not at h
        rcases lt_or_gt_of_ne (hside0 j _ h) with h' | h'
        · exact Or.inr (Or.inr ⟨h, h'⟩)
        · exact Or.inr (Or.inl ⟨h, h'⟩))
    (fun τ hτ i j hi hj => by
      rw [hGj] at hi hj
      have hy : ‖arc τ‖ < δL := (harc2 τ hτ).trans_lt hrδ
      rcases le_total i j with hij | hji
      · exact absurd hj.2 (not_lt.2 (hkeep _ hy ξ hξ i hi.1 hi.2 j hij).le)
      · have h := hkeep _ hy (-ξ) hnξ j hj.1 (by rw [neg_mul, Complex.neg_im]; linarith [hj.2])
          i hji
        rw [neg_mul, Complex.neg_im] at h
        linarith [hi.2])
    hm1 hm2 ⟨0, by
      have h := hend 1 (by norm_num)
      rw [hGj]
      refine ⟨h.1, ?_⟩
      simpa using h.2⟩ ⟨0, by
      have h := hend (-1) (by norm_num)
      rw [hGj]
      refine ⟨h.1, ?_⟩
      simp only [Function.iterate_zero, id, pow_zero, one_mul]
      linarith [h.2]⟩
  refine ⟨t, hts, fun j => ?_⟩
  have h := hstay j
  rw [hGj] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **The strong resonance `1:4` on the band `|d| = |c₁|`: the fifth-order verdict.** Let
`F : ℝ² → ℝ²` and a coordinate `U : ℝ² → ℂ` with `U(x) = cplx x + O(‖x‖²)` in which `F` reads, to
fifth order, as the `1:4` normal form (`nf14`):
`U(F x) = μ U + c₁ U² Ū + d Ū³ + c₂ U³ Ū² + e₁ U Ū⁴ + e₀ U⁵ + O(‖x‖⁶)`, `|μ| = 1`, `μ⁴ = 1`,
`F(x) = O(‖x‖)`. On the band left open by the cubic normal form — `ℓ₁ = Re(μ̄ c₁) < 0` and
`|d| = |c₁|` (`Map.resonance14_equal_undecided`) — the decisive quantity is
`Λ = r14BoundaryCoeff c₁ d c₂ e₁ e₀ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄))`:
* `Λ > 0` ⇒ `0` is locally asymptotically stable, with algebraic rates: for `‖y‖ < δ` and every
  `k`, `‖Fᵏ y‖⁴ (1 + A k ‖y‖⁴) ≤ B ‖y‖⁴` (`‖Fᵏ y‖ = O(k^{−1/4})`) and
  `‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)` (`‖Fᵏ y‖ ≳ k^{−1/2}`: the increment of `V` is `O(|w|⁶)`, so
  `√V − D V ≤ √V ∘ F`; `AlgebraicRate.norm_rate_of_lyapunov_pow` with `m = 1`; sharp:
  `r14Example_fast_ray`), and, for every `λ > 0`, off the sector
  `λ S ≥ quartic (μ² c̄₁/d)` around the fast ray (`S = quartic (−c₁/d)`),
  `‖y‖⁴ ≤ B ‖Fᵏ y‖⁴ (1 + B k ‖y‖⁴)` (`‖Fᵏ y‖ ≳ k^{−1/4}`, `rate_off_fast_ray`), while the orbits
  that stay in the sector (`quartic (μ² c̄₁/d) (U (Fʲ y)) ≤ λ S (U (Fʲ y))` for every `j`) satisfy
  `‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²` (`‖Fᵏ y‖ = O(k^{−1/2})`, `rate_in_fast_sector`), and, for
  `F` and `U` continuous, such orbits exist near each of the four fast half-rays at every small
  distance: for every `λ > 0` there is `r₁ > 0` such that for every `ζ` with
  `(μ² c̄₁/d) ζ⁴ = 1` and `0 < r < r₁` some start `cplx y = r ζ (1 + iτ)`, `|τ| ≤ 1`, stays in
  the sector (`exists_stay_fast_sector`, Ważewski);
* `Λ < 0` (and `U` continuous) ⇒ `0` is unstable.
The averaged cubic flow `ẇ = A|w|²w + B w̄³` (`A = μ̄c₁`, `B = μ̄d`) has a neutral invariant ray
`A + B e^{−4iφ} = 0`. The quartic form `V = |w|⁴ − Re(γ w⁴)`, `γ = (A − Ā)κ/(2A)`, `κ = −A/B`,
`|γ| = |Im A|/|A| < 1`, has the cubic increment `4 ℓ₁ |w|² S(w) ≤ 0`, `S = |w|⁴ − Re(κ w⁴)` (`S = 0`
exactly on the ray), and its fifth-order increment on the ray is `4 ℓ₁ Λ |w|⁸/|c₁|²`; off the ray
the defect is absorbed by `S` (`step_stable`). For `Λ < 0` the horn `S ≤ e² |w|⁶` is forward
invariant and `V` grows by `(2 ℓ₁ Λ/|c₁|²) |w|⁸` in it (`step_unstable`); the horn contains points
of `U = ` the ray arbitrarily close to `0` (`exists_ray_point`). -/
@[tmio T, powerlib_foundation] theorem resonance14_boundary {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) :
    (0 < r14BoundaryCoeff c d c₂ e₁ e₀ → Map.LocalAsymptoticStable F 0 ∧
        (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 4 * (1 + A * k * ‖y‖ ^ 4) ≤ B * ‖y‖ ^ 4 ∧
            ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ →
          lam * quartic (-c / d) (U y) ≤ quartic (μ ^ 2 * conj c / d) (U y) → ∀ k : ℕ,
            ‖y‖ ^ 4 ≤ B * ‖F^[k] y‖ ^ 4 * (1 + B * k * ‖y‖ ^ 4)) ∧
        (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ →
          (∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
            lam * quartic (-c / d) (U (F^[j] y))) → ∀ k : ℕ,
            ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2) ∧
        (Continuous F → Continuous U → ∀ lam > 0, ∃ r₁ > 0, ∀ ζ : ℂ,
          μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∀ r : ℝ, 0 < r → r < r₁ →
          ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ j : ℕ,
            quartic (μ ^ 2 * conj c / d)
                (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
              lam * quartic (-c / d)
                (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))))) ∧
      (r14BoundaryCoeff c d c₂ e₁ e₀ < 0 → Continuous U → Map.Unstable F 0) := by
  -- the parameters of the rotating frame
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
  set γ := (A - conj A) * κ / (2 * A) with hγdef
  have hγ : 2 * A * γ = (A - conj A) * κ := by rw [hγdef]; field_simp
  have hγn : ‖γ‖ < 1 := by
    rw [hγdef, norm_div, norm_mul, hκn, mul_one, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, abs_two, div_lt_one (by positivity)]
    have := Complex.abs_im_lt_norm.mpr (ne_of_lt hl)
    linarith
  set p := conj μ * c₂
  set q := conj μ * e₁
  set s := conj μ * e₀
  have hΛ : (conj A * (p + q * κ + s * conj κ)).re = r14BoundaryCoeff c d c₂ e₁ e₀ := by
    rw [r14BoundaryCoeff]; congr 1
    rw [hAdef, hκdef, map_mul, Complex.conj_conj, map_div₀, map_neg]
    field_simp
    linear_combination (conj c * (c₂ * d * conj d - e₁ * c * conj d - e₀ * conj c * d)) * hμc
  have hQ : 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 =
      4 * A.re * r14BoundaryCoeff c d c₂ e₁ e₀ / ‖A‖ ^ 2 := by rw [hΛ]
  have hnf : ∀ w : ℂ, conj μ * nf14 μ c d c₂ e₁ e₀ w - w = cub A κ w + quint p q s w := by
    intro w
    have hB : A * conj κ = -(conj μ * d) := by
      rw [hAdef, hκdef, map_div₀, map_neg]; field_simp; linear_combination (-conj μ) * hcd
    simp only [nf14, cub, quint]
    linear_combination w * hμc + (conj w ^ 3) * hB
  -- local bounds
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  obtain ⟨K₁, hK₁⟩ := hD.bound
  obtain ⟨L, hL⟩ := hFx.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hK₀.and hK₁).and hL)
  set r₀ := min (ε / 2) (1 / (2 * |K₀| + 2)) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  set K := 64 * |K₁| with hK
  have hK0 : 0 ≤ K := by positivity
  have hloc : ∀ x : ℝ², ‖x‖ < r₀ → (‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖) ∧
      ‖U x - Map.cplx x‖ ≤ |K₀| * ‖x‖ ^ 2 ∧
      ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ K * ‖U x‖ ^ 6 ∧ ‖F x‖ ≤ |L| * ‖x‖ := by
    intro x hx
    have hxε : dist x 0 < ε := by
      rw [dist_zero_right]; exact hx.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨⟨h1, h2⟩, h3⟩ := hball hxε
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
    have h1' : ‖U x - Map.cplx x‖ ≤ |K₀| * ‖x‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hxK : |K₀| * ‖x‖ ≤ 1 / 2 := by
      have := hx.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [abs_nonneg K₀, norm_nonneg x]
    have hsm : ‖U x - Map.cplx x‖ ≤ ‖x‖ / 2 := by
      have : |K₀| * ‖x‖ ^ 2 ≤ ‖x‖ / 2 := by nlinarith [norm_nonneg x]
      linarith
    have hn1 := norm_sub_norm_le (U x) (Map.cplx x)
    have hn2 := norm_sub_norm_le (Map.cplx x) (U x)
    rw [Map.norm_cplx] at hn1 hn2
    rw [norm_sub_rev] at hn2
    have hcomp : ‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * ‖x‖ := by
      constructor <;> linarith [norm_nonneg x]
    refine ⟨hcomp, h1', ?_, h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (norm_nonneg _))⟩
    have h6 : ‖x‖ ^ 6 ≤ 64 * ‖U x‖ ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hcomp.1 6
      calc ‖x‖ ^ 6 = 64 * (‖x‖ / 2) ^ 6 := by ring
        _ ≤ 64 * ‖U x‖ ^ 6 := by gcongr
    calc ‖U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)‖ ≤ |K₁| * ‖x‖ ^ 6 :=
          h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ ≤ |K₁| * (64 * ‖U x‖ ^ 6) := by gcongr
      _ = K * ‖U x‖ ^ 6 := by rw [hK]; ring
  -- the step in the rotating frame
  have hstep : ∀ x : ℝ², ‖x‖ < r₀ → ∃ δ : ℂ, U (F x) = μ * (U x + δ) ∧
      ‖δ - cub A κ (U x) - quint p q s (U x)‖ ≤ K * ‖U x‖ ^ 6 := by
    intro x hx
    refine ⟨conj μ * U (F x) - U x, by linear_combination (-(U (F x))) * hμc, ?_⟩
    have e : conj μ * U (F x) - U x - cub A κ (U x) - quint p q s (U x) =
        conj μ * (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) := by
      have := hnf (U x); linear_combination this
    rw [e, norm_mul, Complex.norm_conj, hμ, one_mul]
    exact (hloc x hx).2.2.1
  have hVrot : ∀ g z : ℂ, quartic g (μ * z) = quartic g z := quartic_rot hμ h4
  refine ⟨fun hΛpos => ?_, fun hΛneg hUc => ?_⟩
  · -- stable
    have hQneg : 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 < 0 := by
      rw [hQ]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    obtain ⟨r₁, hr₁, -, hst⟩ := step_stable hl hk hγ hγn.le hK0 hQneg
    set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
    set r := min r₀ (r₁ / 2) with hr
    have hr0 : 0 < r := lt_min hr₀0 (by positivity)
    set g := ‖γ‖ with hg
    have hV0 : ∀ z : ℂ, 0 ≤ quartic γ z := fun z => by
      have := (quartic_bounds (γ := γ) z).1
      have : 0 ≤ (1 - g) * ‖z‖ ^ 4 := mul_nonneg (by linarith) (by positivity)
      linarith
    have hpt : ∀ y : ℝ², ‖y‖ < r → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        quartic γ (U (F y)) ≤ quartic γ (U y) + Q / 2 * ‖U y‖ ^ 8 ∧ ‖F y‖ ≤ |L| * ‖y‖ := by
      intro y hy
      have hy0 : ‖y‖ < r₀ := hy.trans_le (min_le_left _ _)
      obtain ⟨hc, -, -, hF⟩ := hloc y hy0
      obtain ⟨δ, hδ, hR⟩ := hstep y hy0
      refine ⟨hc, ?_, hF⟩
      have hw : ‖U y‖ ≤ r₁ := by
        have := hy.le.trans (min_le_right _ _); linarith [hc.2]
      rw [hδ, hVrot]
      exact hst (U y) δ hw hR
    have hlowV : ∀ y : ℝ², ‖y‖ < r →
        Real.sqrt ((1 - g) / 16) * ‖y‖ ^ 2 ≤ Real.sqrt (quartic γ (U y)) := by
      intro y hy
      obtain ⟨⟨h1, -⟩, -, -⟩ := hpt y hy
      rw [Real.le_sqrt (by positivity) (hV0 _), mul_pow, Real.sq_sqrt (by linarith)]
      have hU4 : ‖y‖ ^ 4 / 16 ≤ ‖U y‖ ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) h1 4
        calc ‖y‖ ^ 4 / 16 = (‖y‖ / 2) ^ 4 := by ring
          _ ≤ ‖U y‖ ^ 4 := this
      have := (quartic_bounds (γ := γ) (U y)).1
      have := mul_le_mul_of_nonneg_left hU4 (by linarith : (0 : ℝ) ≤ 1 - g)
      calc (1 - g) / 16 * (‖y‖ ^ 2) ^ 2 = (1 - g) * (‖y‖ ^ 4 / 16) := by ring
        _ ≤ quartic γ (U y) := by linarith
    have hupV : ∀ y : ℝ², ‖y‖ < r → Real.sqrt (quartic γ (U y)) ≤ Real.sqrt 32 * ‖y‖ ^ 2 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have := (quartic_bounds (γ := γ) (U y)).2
      have := mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + g)
      have : (1 + g) * (16 * ‖y‖ ^ 4) ≤ 32 * (‖y‖ ^ 2) ^ 2 := by
        nlinarith [pow_nonneg (norm_nonneg y) 4]
      linarith
    have hdecV : ∀ y : ℝ², ‖y‖ < r → Real.sqrt (quartic γ (U (F y))) ≤
        Real.sqrt (quartic γ (U y)) - (-Q / 8) / 2 * Real.sqrt (quartic γ (U y)) ^ 3 := by
      intro y hy
      obtain ⟨-, h3, -⟩ := hpt y hy
      set a := Real.sqrt (quartic γ (U y))
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = quartic γ (U y) := Real.sq_sqrt (hV0 _)
      have hb2 : Real.sqrt (quartic γ (U (F y))) ^ 2 = quartic γ (U (F y)) :=
        Real.sq_sqrt (hV0 _)
      have hVu : quartic γ (U y) ≤ 2 * ‖U y‖ ^ 4 := by
        have := (quartic_bounds (γ := γ) (U y)).2
        nlinarith [pow_nonneg (norm_nonneg (U y)) 4]
      have h8 : a ^ 4 ≤ 4 * ‖U y‖ ^ 8 := by
        have : a ^ 4 = (quartic γ (U y)) ^ 2 := by rw [← ha2]; ring
        rw [this]
        have := pow_le_pow_left₀ (hV0 _) hVu 2
        nlinarith
      have hstep' : Real.sqrt (quartic γ (U (F y))) ^ 2 ≤ a ^ 2 - (-Q / 8) * a ^ 4 := by
        rw [hb2, ha2]
        have : (-Q / 8) * a ^ 4 ≤ (-Q / 2) * ‖U y‖ ^ 8 := by nlinarith
        linarith
      have := sqrt_step4 ha0 (Real.sqrt_nonneg _) hstep'
      show Real.sqrt (quartic γ (U (F y))) ≤ a - (-Q / 8) / 2 * a ^ 3
      linarith
    have ha0 : 0 < Real.sqrt ((1 - g) / 16) := Real.sqrt_pos.mpr (by linarith)
    have hc0 : 0 < (-Q / 8) / 2 := by linarith
    have hLAS : Map.LocalAsymptoticStable F 0 :=
      Map.NeimarkSackerHigher.localAsymptoticStable_of_lyapunov_pow
        (V := fun y => Real.sqrt (quartic γ (U y))) (L := |L|) (p := 3) (by norm_num) hr0 ha0
        hc0 hlowV hupV (fun y hy => (hpt y hy).2.2) hdecV
    obtain ⟨δ, hδ, hrate⟩ := AlgebraicRate.norm_rate_of_lyapunov_pow (m := 2) hr0 hLAS.1 ha0
      hc0.le hlowV hupV (fun y hy => by simpa using hdecV y hy)
    set a₀ := Real.sqrt ((1 - g) / 16) with ha₀
    -- the lower step of `√V`: `√V(F z) ≥ √V(z) − D V(z)` (the increment of `V` is `O(|w|⁶)`)
    set G := 2 * ‖A‖ + (‖p‖ + ‖q‖ + ‖s‖) + K with hG
    have hG0 : 0 ≤ G := by positivity
    set H := 8 * G + 22 * G ^ 2 with hH
    have hH0 : 0 ≤ H := by positivity
    set r₂ := min r (1 / (2 * (G + 1))) with hr₂
    have hr₂0 : 0 < r₂ := lt_min hr0 (by positivity)
    have hqlow : ∀ z : ℝ², ‖z‖ < r₂ →
        quartic γ (U z) - H * ‖U z‖ ^ 6 ≤ quartic γ (U (F z)) := by
      intro z hz
      have hzr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
      have hz0 : ‖z‖ < r₀ := hzr.trans_le (min_le_left _ _)
      obtain ⟨⟨-, hc2⟩, -, -, -⟩ := hloc z hz0
      obtain ⟨δ', hδ', hR⟩ := hstep z hz0
      set w := U z with hw
      have hzG : ‖z‖ * (2 * (G + 1)) ≤ 1 := by
        have := hz.le.trans (min_le_right _ _)
        rwa [le_div_iff₀ (by positivity)] at this
      have hwG : ‖w‖ * (G + 1) ≤ 1 := by nlinarith [norm_nonneg w]
      have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
      have hwG2 : G * ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have hδn : ‖δ'‖ ≤ G * ‖w‖ ^ 3 := by
        have h1 := norm_cub_le (A := A) hk w
        have h2 := norm_quint_le (p := p) (q := q) (s := s) w
        have h3 : ‖δ'‖ ≤ ‖δ' - cub A κ w - quint p q s w‖ + ‖cub A κ w‖ +
            ‖quint p q s w‖ := by
          calc ‖δ'‖ = ‖(δ' - cub A κ w - quint p q s w) + cub A κ w + quint p q s w‖ := by
                congr 1; ring
            _ ≤ _ := norm_add₃_le
        have h5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hw1 (by norm_num)
        have h6 : ‖w‖ ^ 6 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hw1 (by norm_num)
        have hK' : K * ‖w‖ ^ 6 ≤ K * ‖w‖ ^ 3 := mul_le_mul_of_nonneg_left h6 hK0
        have hP' : (‖p‖ + ‖q‖ + ‖s‖) * ‖w‖ ^ 5 ≤ (‖p‖ + ‖q‖ + ‖s‖) * ‖w‖ ^ 3 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        rw [hG]; nlinarith
      have hδw : ‖δ'‖ ≤ ‖w‖ := by
        have : G * ‖w‖ ^ 3 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
        linarith
      have hexp := quartic_expand (γ := γ) hγn.le hδw
      have hlin := quarticLin_le (γ := γ) (w := w) (δ := δ') hγn.le
      have h8 : 8 * ‖w‖ ^ 3 * ‖δ'‖ ≤ 8 * G * ‖w‖ ^ 6 := by
        have := mul_le_mul_of_nonneg_left hδn (by positivity : (0 : ℝ) ≤ 8 * ‖w‖ ^ 3)
        nlinarith
      have h22 : 22 * ‖w‖ ^ 2 * ‖δ'‖ ^ 2 ≤ 22 * G ^ 2 * ‖w‖ ^ 6 := by
        have hsq : ‖δ'‖ ^ 2 ≤ (G * ‖w‖ ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδn 2
        have h86 : ‖w‖ ^ 8 ≤ ‖w‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) hw1 (by norm_num)
        have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 22 * ‖w‖ ^ 2)
        have h' : 22 * ‖w‖ ^ 2 * (G * ‖w‖ ^ 3) ^ 2 = 22 * G ^ 2 * ‖w‖ ^ 8 := by ring
        have := mul_le_mul_of_nonneg_left h86 (by positivity : (0 : ℝ) ≤ 22 * G ^ 2)
        linarith
      rw [hδ', hVrot]
      rw [hH]
      have := (abs_le.mp hexp).1
      have := (abs_le.mp hlin).1
      nlinarith
    set D := 64 * H / a₀ ^ 3 with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hincV : ∀ z : ℝ², ‖z‖ < r₂ →
        Real.sqrt (quartic γ (U z)) - D * Real.sqrt (quartic γ (U z)) ^ 2 ≤
          Real.sqrt (quartic γ (U (F z))) := by
      intro z hz
      have hzr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
      obtain ⟨⟨-, hc2⟩, -, -⟩ := hpt z hzr
      have hv0 : 0 ≤ Real.sqrt (quartic γ (U z)) := Real.sqrt_nonneg _
      have hv2 : Real.sqrt (quartic γ (U z)) ^ 2 = quartic γ (U z) := Real.sq_sqrt (hV0 _)
      have hz6 : H * ‖U z‖ ^ 6 ≤ D * Real.sqrt (quartic γ (U z)) ^ 3 := by
        have h3 : (a₀ * ‖z‖ ^ 2) ^ 3 ≤ Real.sqrt (quartic γ (U z)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (hlowV z hzr) 3
        have hU6 : ‖U z‖ ^ 6 ≤ 64 * ‖z‖ ^ 6 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hc2 6
          calc ‖U z‖ ^ 6 ≤ (2 * ‖z‖) ^ 6 := this
            _ = 64 * ‖z‖ ^ 6 := by ring
        rw [hDdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have e : (a₀ * ‖z‖ ^ 2) ^ 3 = a₀ ^ 3 * ‖z‖ ^ 6 := by ring
        rw [e] at h3
        have := mul_le_mul_of_nonneg_left hU6 hH0
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 64 * H)
        nlinarith [pow_pos (show (0 : ℝ) < a₀ by positivity) 3]
      have hF2 : Real.sqrt (quartic γ (U z)) ^ 2 - D * Real.sqrt (quartic γ (U z)) ^ 3 ≤
          quartic γ (U (F z)) := by
        rw [hv2]; linarith [hqlow z hz]
      rcases le_or_gt (Real.sqrt (quartic γ (U z)) - D * Real.sqrt (quartic γ (U z)) ^ 2) 0 with
        hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · rw [Real.le_sqrt hpos.le (hV0 _)]
        have hDv : D * Real.sqrt (quartic γ (U z)) ≤ 1 := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon.le hv0]
        have h6 : 0 ≤ D * Real.sqrt (quartic γ (U z)) ^ 3 *
            (1 - D * Real.sqrt (quartic γ (U z))) := mul_nonneg (by positivity) (by linarith)
        nlinarith [h6]
    obtain ⟨δ₂, hδ₂, hrate₂⟩ := AlgebraicRate.norm_rate_of_lyapunov_pow (m := 1) hr₂0 hLAS.1
      ha0 le_rfl (fun y hy => hlowV y (hy.trans_le (min_le_left _ _)))
      (fun y hy => hupV y (hy.trans_le (min_le_left _ _)))
      (fun y hy => by
        have h := hdecV y (hy.trans_le (min_le_left _ _))
        have : 0 ≤ (-Q / 8) / 2 * Real.sqrt (quartic γ (U y)) ^ 3 := by positivity
        simp only [zero_mul, sub_zero]
        linarith)
    -- the lower rate `k^{−1/4}` off the fast ray (`rate_off_fast_ray`)
    have hηe : μ ^ 2 * conj c / d = 2 * γ - κ := by
      have hAc : conj A = μ * conj c := by rw [hAdef, map_mul, Complex.conj_conj]
      apply mul_left_cancel₀ (mul_ne_zero hA0 hd0)
      have e1 : A * d * (2 * γ - κ) = d * (2 * A * γ) - A * d * κ := by ring
      rw [e1, hγ, hAc, hκdef, hAdef]
      field_simp
      linear_combination (μ * conj c) * hμc
    have hη : ∀ z : ℂ, quartic (μ ^ 2 * conj c / d) z = 2 * quartic γ z - quartic κ z := by
        intro z
        rw [hηe]; simp only [quartic]
        have : ((2 * γ - κ) * z ^ 4).re = 2 * (γ * z ^ 4).re - (κ * z ^ 4).re := by
          rw [sub_mul, Complex.sub_re, mul_assoc]; simp
        linarith
    have hsector : ∀ lam > 0, ∃ δ' > 0, ∃ B' > 0, ∀ y : ℝ², ‖y‖ < δ' →
        lam * quartic κ (U y) ≤ quartic (μ ^ 2 * conj c / d) (U y) → ∀ k : ℕ,
          ‖y‖ ^ 4 ≤ B' * ‖F^[k] y‖ ^ 4 * (1 + B' * k * ‖y‖ ^ 4) := by
      intro lam hlam
      obtain ⟨δ', hδ', B', hB', h⟩ := rate_off_fast_ray (p := p) (q := q) (s := s) hl hk hγ hγn
        hK0 hr₀0 hLAS.1 (fun x hx => (hloc x hx).1) hstep hVrot hlam
      exact ⟨δ', hδ', B', hB', fun y hy hsec => h y hy (by rw [← hη]; exact hsec)⟩
    -- the upper rate `k^{−1/2}` in the sector around the fast ray (`rate_in_fast_sector`)
    have hfast : ∀ lam > 0, ∃ δ' > 0, ∃ A' > 0, ∃ B' > 0, ∀ y : ℝ², ‖y‖ < δ' →
        (∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic κ (U (F^[j] y))) → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A' * k * ‖y‖ ^ 2) ≤ B' * ‖y‖ ^ 2 := by
      intro lam hlam
      obtain ⟨δ', hδ', A', hA', B', hB', h⟩ := rate_in_fast_sector (p := p) (q := q) (s := s)
        hl hk hγ hγn hK0 hr₀0 hLAS.1 (fun x hx => (hloc x hx).1) hstep hVrot hlam
      exact ⟨δ', hδ', A', hA', B', hB', fun y hy hsec => h y hy (fun j => by
        rw [← hη]; exact hsec j)⟩
    set σ := Real.sqrt 32 with hσ
    have hσ0 : 0 < σ := by positivity
    refine ⟨hLAS, ⟨min (min δ δ₂) (min 1 (1 / (2 * (D * σ + 1)))), by positivity,
      2 * ((-Q / 8) / 2) * a₀ ^ 2, by positivity, 32 / a₀ ^ 2 + σ / a₀ + 2 * D * σ,
      by positivity, fun y hy k => ⟨?_, ?_⟩⟩, hsector, hfast, ?_⟩
    rotate_right
    · -- orbits that stay in a sector around the fast ray (`exists_stay_fast_sector`)
      intro hFc hUc lam hlam
      obtain ⟨r₁, hr₁, hr⟩ := exists_stay_fast_sector (p := p) (q := q) (s := s) hμ h4
        hl hk hγ hγn hK0 (abs_nonneg K₀) hr₀0 hLAS.1 hFc hUc (fun x hx => (hloc x hx).2.1)
        hstep (lt_min hlam (by norm_num : (0 : ℝ) < 1 / 2)) (min_le_right _ _)
      refine ⟨r₁, hr₁, fun ζ hζ r hr0 hrr => ?_⟩
      rw [hηe] at hζ
      obtain ⟨τ, hτ, hst⟩ := hr ζ hζ r hr0 hrr
      refine ⟨τ, hτ, fun j => ?_⟩
      rw [hη]
      have hS : 0 ≤ quartic κ
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) := by
        have := (quartic_bounds (γ := κ)
          (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))).1
        rw [hκn, sub_self, zero_mul] at this; exact this
      exact (hst j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS)
    · have hyδ : ‖y‖ < δ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
      have h := (hrate y hyδ k).1
      have hb : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
      rw [hb] at h
      have hold : ‖F^[k] y‖ ^ 4 * (1 + 2 * ((-Q / 8) / 2) * a₀ ^ 2 * k * ‖y‖ ^ 4) ≤
          32 / a₀ ^ 2 * ‖y‖ ^ 4 := by
        rw [show 32 / a₀ ^ 2 * ‖y‖ ^ 4 = 32 * ‖y‖ ^ 4 / a₀ ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        have e : (2 : ℕ) * ((-Q / 8) / 2) * a₀ ^ 2 * (k : ℝ) * ‖y‖ ^ (2 * 2) =
            2 * ((-Q / 8) / 2) * a₀ ^ 2 * k * ‖y‖ ^ 4 := by push_cast; ring
        rw [e] at h
        nlinarith [h]
      have hB1 : 32 / a₀ ^ 2 ≤ 32 / a₀ ^ 2 + σ / a₀ + 2 * D * σ := by
        have : 0 ≤ σ / a₀ := by positivity
        have : 0 ≤ 2 * D * σ := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hB1 (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 4)]
    · have hyδ : ‖y‖ < δ₂ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _))
      have hy1 : ‖y‖ ≤ 1 := hy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hyD : ‖y‖ ≤ 1 / (2 * (D * σ + 1)) :=
        hy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsm : ((1 : ℕ) : ℝ) * D * (σ * ‖y‖ ^ 2) ^ 1 ≤ 1 / 2 := by
        have h1 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
        have h2 : D * σ * ‖y‖ ≤ 1 / 2 := by
          rw [le_div_iff₀ (by positivity)] at hyD
          nlinarith [norm_nonneg y, mul_nonneg hD0 hσ0.le]
        have h3 : D * σ * ‖y‖ ^ 2 ≤ D * σ * ‖y‖ :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0 hσ0.le)
        simp only [Nat.cast_one, one_mul, pow_one]
        linarith [show D * (σ * ‖y‖ ^ 2) = D * σ * ‖y‖ ^ 2 by ring]
      have hL' := (hrate₂ y hyδ k).2 D hD0 le_rfl
        (fun z hz => by simpa using hincV z hz) hsm
      simp only [pow_one, Nat.cast_one, mul_one] at hL'
      have hx0 : 0 ≤ ‖F^[k] y‖ ^ 2 := by positivity
      have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      set B := 32 / a₀ ^ 2 + σ / a₀ + 2 * D * σ with hB
      have hB1 : σ / a₀ ≤ B := by
        have : 0 ≤ 32 / a₀ ^ 2 := by positivity
        have : 0 ≤ 2 * D * σ := by positivity
        linarith
      have hB2 : 2 * D * σ ≤ B := by
        have : 0 ≤ 32 / a₀ ^ 2 := by positivity
        have : 0 ≤ σ / a₀ := by positivity
        linarith
      have h1 : ‖y‖ ^ 2 ≤ σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) := by
        rw [show σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) =
          σ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) / a₀ by ring,
          le_div_iff₀ ha0]
        nlinarith [hL']
      have h2 : σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) ≤
          B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2) := by
        have hfac : 1 + 2 * D * σ * k * ‖y‖ ^ 2 ≤ 1 + B * k * ‖y‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hB2 (mul_nonneg hk0 hy0)
          nlinarith
        have hpos : 0 ≤ 1 + 2 * D * σ * k * ‖y‖ ^ 2 := by positivity
        calc σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2))
            ≤ B * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hB1 (by positivity)
          _ ≤ B * (‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac hx0) (by positivity)
          _ = B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2) := by ring
      linarith
  · -- unstable
    have hQpos : 0 < 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 := by
      rw [hQ]
      exact div_pos (by nlinarith) (by positivity)
    obtain ⟨e, he, r₁, hr₁, -, hst⟩ := step_unstable hl hk hγ hγn.le hK0 hQpos
    set Q := 4 * A.re * (conj A * (p + q * κ + s * conj κ)).re / ‖A‖ ^ 2 with hQdef
    set r := min (min r₀ (r₁ / 2)) 1 with hr
    have hr0 : 0 < r := lt_min (lt_min hr₀0 (by positivity)) one_pos
    set g := ‖γ‖ with hg
    have hV0 : ∀ z : ℂ, 0 ≤ quartic γ z := fun z => by
      have := (quartic_bounds (γ := γ) z).1
      have : 0 ≤ (1 - g) * ‖z‖ ^ 4 := mul_nonneg (by linarith) (by positivity)
      linarith
    classical
    set W : ℝ² → ℝ := fun y =>
      if quartic κ (U y) ≤ e ^ 2 * ‖U y‖ ^ 6 then quartic γ (U y) else 0 with hW
    have hWle : ∀ y, W y ≤ quartic γ (U y) := fun y => by
      simp only [hW]; split_ifs
      · exact le_refl _
      · exact hV0 _
    refine Map.unstable_of_add_pow_le (V := W) (r := r) (B := 32) (c := Q / 8) (m := 2) hr0
      (by positivity) (fun y hy => ?_) (fun y hy hWy => ?_) (fun δ hδ => ?_)
    · rw [sub_zero] at hy
      have hy0 : ‖y‖ < r₀ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hy1 : ‖y‖ ≤ 1 := hy.le.trans (min_le_right _ _)
      obtain ⟨⟨-, h2⟩, -, -, -⟩ := hloc y hy0
      have hU4 : ‖U y‖ ^ 4 ≤ 16 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        have h1 : (2 * ‖y‖) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        linarith
      have := (quartic_bounds (γ := γ) (U y)).2
      have : (1 + g) * ‖U y‖ ^ 4 ≤ 2 * 16 := by
        have := mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + g)
        nlinarith [pow_nonneg (norm_nonneg (U y)) 4]
      linarith [hWle y]
    · rw [sub_zero] at hy
      have hy0 : ‖y‖ < r₀ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨⟨h1, h2⟩, -, -, -⟩ := hloc y hy0
      have hH : quartic κ (U y) ≤ e ^ 2 * ‖U y‖ ^ 6 := by
        by_contra hn
        have : W y = 0 := by simp only [hW, hn, ↓reduceIte]
        linarith
      have hWy' : W y = quartic γ (U y) := by simp only [hW, hH, ↓reduceIte]
      obtain ⟨δ, hδ, hR⟩ := hstep y hy0
      have hw : ‖U y‖ ≤ r₁ := by
        have := hy.le.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
      obtain ⟨hg', hinv⟩ := hst (U y) δ hw hR hH
      have hFH : quartic κ (U (F y)) ≤ e ^ 2 * ‖U (F y)‖ ^ 6 := by
        rw [hδ, hVrot, norm_mul, hμ, one_mul]; exact hinv
      have hWF : W (F y) = quartic γ (U (F y)) := by simp only [hW, hFH, ↓reduceIte]
      rw [hWF, hWy', hδ, hVrot]
      have hVu : quartic γ (U y) ≤ 2 * ‖U y‖ ^ 4 := by
        have := (quartic_bounds (γ := γ) (U y)).2
        nlinarith [pow_nonneg (norm_nonneg (U y)) 4]
      have h8 : quartic γ (U y) ^ 2 ≤ 4 * ‖U y‖ ^ 8 := by
        have := pow_le_pow_left₀ (hV0 _) hVu 2
        nlinarith
      have : Q / 8 * quartic γ (U y) ^ 2 ≤ Q / 2 * ‖U y‖ ^ 8 := by nlinarith
      linarith
    · -- seeds on the neutral ray
      have hρ : (0 : ℝ) < r₀ / 2 := by positivity
      obtain ⟨y, hy, hU0, hS0⟩ := exists_ray_point hUc hρ (K₀ := |K₀|)
        (fun x hx => (hloc x (by linarith)).2.1) hκn (min δ r) (lt_min hδ hr0)
      refine ⟨y, by rw [sub_zero]; exact hy.trans_le (min_le_left _ _), ?_⟩
      have hH : quartic κ (U y) ≤ e ^ 2 * ‖U y‖ ^ 6 := by rw [hS0]; positivity
      have hWy' : W y = quartic γ (U y) := by simp only [hW, hH, ↓reduceIte]
      rw [hWy']
      have := (quartic_bounds (γ := γ) (U y)).1
      have : 0 < (1 - g) * ‖U y‖ ^ 4 :=
        mul_pos (by linarith) (pow_pos (norm_pos_iff.mpr hU0) 4)
      linarith

/-- **Every orbit on the band, `Λ > 0`: it stays in the sector around the fast ray, or it keeps
the rate `k^{−1/4}`.** In the setting of `resonance14_boundary` with `Λ > 0`: for every `λ > 0`
there is `δ > 0` such that every `‖y‖ < δ` either stays in the closed sector around the fast ray,
`quartic (μ² c̄₁/d) (U (Fʲ y)) ≤ λ · quartic (−c₁/d) (U (Fʲ y))` for every `j` (then
`‖Fᵏ y‖ = O(k^{−1/2})` by `resonance14_boundary`), or has `a ≤ k ‖Fᵏ y‖⁴` for all large `k`,
i.e. `liminf k^{1/4} ‖Fᵏ y‖ > 0`, with `a > 0` uniform on the ball (`a = 1/(2B²)`; only the
threshold depends on `y`, and it cannot be uniform:
`AlgebraicRate.tendsto_threshold_of_lower_rate`). The orbit stays in the ball of the off-sector
rate (Lyapunov stability); at the first `j₀` outside the sector `z = F^{j₀} y ≠ 0`
(`U 0 = 0`), and the off-sector lower rate of `resonance14_boundary` from `z` gives
`k ‖Fᵏ y‖⁴ ≥ 1/(2B²)` for `k ≥ j₀ + 1/(B ‖z‖⁴)`.

Second part, **the exact rate of every orbit**: there are `δ, a > 0` and `b` such that for every
`‖y‖ < δ`, with `FAST(y)` = "for every `λ > 0` the orbit is eventually in the closed sector
`quartic (μ² c̄₁/d) ≤ λ · quartic (−c₁/d)`":
* `FAST(y)` ⟺ there is no `a' > 0` with `a' ≤ k ‖Fᵏ y‖⁴` for all large `k`, i.e.
  `liminf k^{1/4} ‖Fᵏ y‖ > 0` exactly for the orbits that are not eventually in every sector;
* `FAST(y)` ⇒ `k ‖Fᵏ y‖² ≤ b` for every `k` (by the third part `FAST(y)` means that the orbit
  stays in the sector of width `1` from time `0`, and the fast-sector rate of
  `resonance14_boundary` with `λ = 1` gives `b = B/A`), and, for `y ≠ 0`, `a ≤ k ‖Fᵏ y‖²` for
  large `k` (the ball-wide lower rate): `‖Fᵏ y‖ ≍ k^{−1/2}`;
* not `FAST(y)` ⇒ `a ≤ k ‖Fᵏ y‖⁴` for large `k` (the orbit leaves the sector of width `1`, and
  the first part applies with its uniform constant).
The constants `a`, `b` do not depend on `y`; the thresholds in `k` do.
An orbit that is not eventually in the sector for some `λ` is outside it at some `j` with
`F^j y` already in the ball of the first part for that `λ` (local asymptotic stability), so the
first part applies to `F^j y`.

Third part, **`𝓕` near `0` is the set of starts that stay in one sector, and it is tangent to the
fast ray**: for every `λ > 0` there is `δ > 0` such that a start `‖y‖ < δ` is in `𝓕` exactly when
its orbit stays in the closed sector of width `λ` for all `j ≥ 0` (`⇒`: by the first part the
alternative is the rate `k^{−1/4}`, excluded by the second part; `⇐`: the fast-sector rate gives
`k ‖Fᵏ y‖² ≤ B/A`, so `k ‖Fᵏ y‖⁴ → 0`). In particular `quartic (μ² c̄₁/d) (U y) ≤ λ S(U y)` on
`𝓕 ∩ B_δ`: `𝓕` is tangent at `0` to the four fast half-rays.

Fourth part, **`𝓕` crosses every transversal at every small distance**: if `F` and `U` are
continuous, there is `r₁ > 0` such that for every direction `ζ` of the fast ray
(`(μ² c̄₁/d) ζ⁴ = 1`) and every `0 < r < r₁` the segment `cplx y = r ζ (1 + iτ)`, `|τ| ≤ 1`,
contains a point of `𝓕` (`resonance14_boundary` with `λ = 1`, Ważewski, and the third part). So
`𝓕 ≠ {0}`; whether it is a single curve (one point per segment) is not decided. -/
@[tmio T, powerlib_foundation] theorem resonance14_boundary_dichotomy {F : ℝ² → ℝ²}
    {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀) :
    (∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ y : ℝ², ‖y‖ < δ →
      (∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))) ∨
      ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 4) ∧
    (∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ y : ℝ², ‖y‖ < δ →
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) ↔
        ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k * ‖F^[k] y‖ ^ 4) ∧
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) →
        ∀ k : ℕ, k * ‖F^[k] y‖ ^ 2 ≤ b) ∧
      (y ≠ 0 → ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 2) ∧
      (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) →
        ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 4)) ∧
    (∀ lam > 0, ∃ δ > 0, ∀ y : ℝ², ‖y‖ < δ →
      ((∀ lam' > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam' * quartic (-c / d) (U (F^[j] y))) ↔
        ∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y)))) ∧
    (Continuous F → Continuous U → ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 →
      ∀ r : ℝ, 0 < r → r < r₁ → ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
        quartic (μ ^ 2 * conj c / d)
            (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic (-c / d)
            (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) := by
  have hdich : ∀ lam > 0, ∃ δ > 0, ∃ a > 0, ∀ y : ℝ², ‖y‖ < δ →
      (∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))) ∨
      ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 4 := by
    intro lam hlam
    obtain ⟨hLAS, -, hsec, -⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
    obtain ⟨δs, hδs, B, hB, hoff⟩ := hsec lam hlam
    obtain ⟨δ, hδ, hstay⟩ := hLAS.1 δs hδs
    have hU0 : U 0 = 0 := by
      obtain ⟨C, hC⟩ := hUx.bound
      have hc0 : Map.cplx 0 = 0 := by rw [← norm_eq_zero, Map.norm_cplx, norm_zero]
      have h0 := hC.self_of_nhds
      rw [hc0, sub_zero, norm_zero, zero_pow (by norm_num), norm_zero, mul_zero] at h0
      exact norm_le_zero_iff.1 h0
    refine ⟨δ, hδ, 1 / (2 * B ^ 2), by positivity, fun y hy => ?_⟩
    by_cases hin : ∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))
    · exact Or.inl hin
    right
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hin
    rw [not_le] at hj₀
    set z := F^[j₀] y with hz
    have hzδ : ‖z‖ < δs := by
      have := hstay y (by rwa [sub_zero]) j₀
      rwa [sub_zero] at this
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, hU0] at hj₀
      simp [quartic] at hj₀
    have hZ : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.2 hz0) 4
    filter_upwards [eventually_ge_atTop (j₀ + ⌈1 / (B * ‖z‖ ^ 4)⌉₊)] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hk)
    have hm : ⌈1 / (B * ‖z‖ ^ 4)⌉₊ ≤ m := by omega
    have hFk : F^[j₀ + m] y = F^[m] z := by
      rw [hz, add_comm, Function.iterate_add_apply]
    rw [hFk]
    have hlow := hoff z hzδ (le_of_lt hj₀) m
    have hBm : 1 ≤ B * m * ‖z‖ ^ 4 := by
      have h1 : 1 / (B * ‖z‖ ^ 4) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      rw [div_le_iff₀ (mul_pos hB hZ)] at h1
      linarith
    have h2 : ‖z‖ ^ 4 ≤ B * ‖F^[m] z‖ ^ 4 * (2 * (B * m * ‖z‖ ^ 4)) :=
      hlow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hmk : (m : ℝ) ≤ ((j₀ + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m j₀
    have h3 : 1 / (2 * B ^ 2) ≤ m * ‖F^[m] z‖ ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : ‖z‖ ^ 4 * 1 ≤ ‖z‖ ^ 4 * (m * ‖F^[m] z‖ ^ 4 * (2 * B ^ 2)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hZ
    exact h3.trans (mul_le_mul_of_nonneg_right hmk (by positivity))
  have hpart2 : ∃ δ > 0, ∃ a > 0, ∀ y : ℝ², ‖y‖ < δ →
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) ↔
        ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k * ‖F^[k] y‖ ^ 4) ∧
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) →
        ∃ b, ∀ᶠ k : ℕ in atTop, k * ‖F^[k] y‖ ^ 2 ≤ b) ∧
      (y ≠ 0 → ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 2) := by
    obtain ⟨hLAS, hrates, -, hfast, -⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
    obtain ⟨δ0, hδ0, A0, hA0, B0, hB0, hr0⟩ := hrates
    obtain ⟨δ1, hδ1, A1, hA1, B1, hB1, hf1⟩ := hfast 1 one_pos
    obtain ⟨c0, hc0, hconv⟩ := hLAS.2
    have hF0 : F 0 = 0 := by
      obtain ⟨C, hC⟩ := hFx.bound
      simpa using hC.self_of_nhds
    refine ⟨min c0 δ0, lt_min hc0 hδ0, 1 / (2 * B0 ^ 2), by positivity, fun y hy => ?_⟩
    have hyc : ‖y‖ < c0 := hy.trans_le (min_le_left _ _)
    have hy0 : ‖y‖ < δ0 := hy.trans_le (min_le_right _ _)
    have hsmall : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ‖F^[k] y‖ < ε := by
      intro ε hε
      have := (hconv y (by rwa [sub_zero])).eventually (Metric.ball_mem_nhds 0 hε)
      filter_upwards [this] with k hk
      rwa [dist_zero_right] at hk
    -- the upper rate for orbits that eventually stay in the sector
    have hup : (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))) →
        ∃ b, ∀ᶠ k : ℕ in atTop, k * ‖F^[k] y‖ ^ 2 ≤ b := by
      intro hev
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hev 1 one_pos).and (hsmall δ1 hδ1))
      set z := F^[N] y with hz
      have hFz : ∀ j, F^[j] z = F^[j + N] y := fun j => by
        rw [hz, ← Function.iterate_add_apply]
      have hzin : ∀ j, quartic (μ ^ 2 * conj c / d) (U (F^[j] z)) ≤
          1 * quartic (-c / d) (U (F^[j] z)) := fun j => by
        rw [hFz]; exact (hN (j + N) (Nat.le_add_left _ _)).1
      have hzr := hf1 z (by simpa [hz] using (hN N le_rfl).2) hzin
      refine ⟨2 * B1 / A1, ?_⟩
      filter_upwards [eventually_ge_atTop (2 * N + 1)] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k by omega)
      have hm1 : 1 ≤ m := by omega
      have hkm : ((N + m : ℕ) : ℝ) ≤ 2 * m := by
        have : N + m ≤ 2 * m := by omega
        exact_mod_cast this
      have hFk : F^[N + m] y = F^[m] z := by rw [hFz, add_comm]
      rw [hFk]
      by_cases hz0 : z = 0
      · have : F^[m] z = 0 := by rw [hz0]; exact Function.iterate_fixed hF0 m
        rw [this, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]; positivity
      have hZ : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz0) 2
      have h1 := hzr m
      have h2 : A1 * (m * ‖F^[m] z‖ ^ 2) ≤ B1 := by
        have : ‖z‖ ^ 2 * (A1 * (m * ‖F^[m] z‖ ^ 2)) ≤ ‖z‖ ^ 2 * B1 := by
          nlinarith [sq_nonneg ‖F^[m] z‖]
        exact le_of_mul_le_mul_left this hZ
      have h3 : m * ‖F^[m] z‖ ^ 2 ≤ B1 / A1 := by rw [le_div_iff₀ hA1]; linarith
      calc ((N + m : ℕ) : ℝ) * ‖F^[m] z‖ ^ 2 ≤ 2 * m * ‖F^[m] z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hkm (by positivity)
        _ ≤ 2 * B1 / A1 := by rw [mul_div_assoc, mul_assoc]; linarith
    refine ⟨⟨fun hev => ?_, fun hno => ?_⟩, hup, fun hy0' => ?_⟩
    · rintro ⟨a', ha', hlow⟩
      obtain ⟨b, hb⟩ := hup hev
      obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hlow.and hb).and
        (eventually_gt_atTop ⌈b ^ 2 / a'⌉₊)).exists
      have hk : b ^ 2 / a' < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk3)
      rw [div_lt_iff₀ ha'] at hk
      have h0 : 0 ≤ (k : ℝ) * ‖F^[k] y‖ ^ 2 := by positivity
      have : (k : ℝ) * (k * ‖F^[k] y‖ ^ 4) ≤ b ^ 2 := by
        have : (k : ℝ) * (k * ‖F^[k] y‖ ^ 4) = (k * ‖F^[k] y‖ ^ 2) ^ 2 := by ring
        rw [this]; exact pow_le_pow_left₀ h0 hk2 2
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · by_contra hev
      push Not at hev
      obtain ⟨lam, hlam, hnot⟩ := hev
      apply hno
      obtain ⟨δl, hδl, a', ha', hd⟩ := hdich lam hlam
      obtain ⟨j, hj1, hj2⟩ := (hnot.and_eventually (hsmall δl hδl)).exists
      rcases hd (F^[j] y) hj2 with h | hlow
      · exact absurd (h 0) (not_le.2 (by simpa using hj1))
      refine ⟨a', ha', ?_⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
      filter_upwards [eventually_ge_atTop (N + j)] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
      have hFk : F^[j + m] y = F^[m] (F^[j] y) := by
        rw [add_comm, Function.iterate_add_apply]
      rw [hFk]
      have hm : (m : ℝ) ≤ ((j + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m j
      exact (hN m (by omega)).trans (mul_le_mul_of_nonneg_right hm (by positivity))
    · have hY : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0') 2
      filter_upwards [eventually_ge_atTop ⌈1 / (B0 * ‖y‖ ^ 2)⌉₊] with k hk
      have hlow := (hr0 y hy0 k).2
      have hBk : 1 ≤ B0 * k * ‖y‖ ^ 2 := by
        have h1 : 1 / (B0 * ‖y‖ ^ 2) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
        rw [div_le_iff₀ (mul_pos hB0 hY)] at h1
        linarith
      have h2 : ‖y‖ ^ 2 ≤ B0 * ‖F^[k] y‖ ^ 2 * (2 * (B0 * k * ‖y‖ ^ 2)) :=
        hlow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rw [div_le_iff₀ (by positivity)]
      have h4 : ‖y‖ ^ 2 * 1 ≤ ‖y‖ ^ 2 * (k * ‖F^[k] y‖ ^ 2 * (2 * B0 ^ 2)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hY
  -- near `0`, `𝓕` is the set of starts whose orbits stay in one sector
  have hlocc : ∀ lam > 0, ∃ δ > 0, ∀ y : ℝ², ‖y‖ < δ →
      ((∀ lam' > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam' * quartic (-c / d) (U (F^[j] y))) ↔
        ∀ j : ℕ, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) := by
    intro lam hlam
    obtain ⟨δc, hδc, _a, _ha, hchar⟩ := hpart2
    obtain ⟨δd, hδd, ad, had, hd⟩ := hdich lam hlam
    obtain ⟨-, -, -, hfast, -⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
    obtain ⟨δ1, hδ1, A1, hA1, B1, hB1, hf1⟩ := hfast lam hlam
    have hF0 : F 0 = 0 := by
      obtain ⟨C, hC⟩ := hFx.bound
      simpa using hC.self_of_nhds
    refine ⟨min δc (min δd δ1), lt_min hδc (lt_min hδd hδ1), fun y hy =>
      ⟨fun hev => ?_, fun hyin => ?_⟩⟩
    · have hyc : ‖y‖ < δc := hy.trans_le (min_le_left _ _)
      rcases hd y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))) with h | h
      · exact h
      · exact absurd ⟨ad, had, h⟩ ((hchar y hyc).1.1 hev)
    have hyc : ‖y‖ < δc := hy.trans_le (min_le_left _ _)
    have hy1 : ‖y‖ < δ1 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine (hchar y hyc).1.2 ?_
    rintro ⟨a', ha', hlow⟩
    by_cases hy0 : y = 0
    · obtain ⟨k, hk⟩ := hlow.exists
      rw [hy0, Function.iterate_fixed hF0 k, norm_zero] at hk
      norm_num at hk
      linarith
    have hY : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0) 2
    have hb : ∀ k : ℕ, (k : ℝ) * ‖F^[k] y‖ ^ 2 ≤ B1 / A1 := fun k => by
      have h1 := hf1 y hy1 hyin k
      have h2 : ‖y‖ ^ 2 * (A1 * (k * ‖F^[k] y‖ ^ 2)) ≤ ‖y‖ ^ 2 * B1 := by
        nlinarith [sq_nonneg ‖F^[k] y‖]
      rw [le_div_iff₀ hA1]
      linarith [le_of_mul_le_mul_left h2 hY]
    set b := B1 / A1 with hbdef
    obtain ⟨k, hk1, hk3⟩ := (hlow.and (eventually_gt_atTop ⌈b ^ 2 / a'⌉₊)).exists
    have hk : b ^ 2 / a' < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk3)
    rw [div_lt_iff₀ ha'] at hk
    have h0 : 0 ≤ (k : ℝ) * ‖F^[k] y‖ ^ 2 := by positivity
    have : (k : ℝ) * (k * ‖F^[k] y‖ ^ 4) ≤ b ^ 2 := by
      have : (k : ℝ) * (k * ‖F^[k] y‖ ^ 4) = (k * ‖F^[k] y‖ ^ 2) ^ 2 := by ring
      rw [this]; exact pow_le_pow_left₀ h0 (hb k) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  -- the second part with constants uniform on the ball
  have hpart2' : ∃ δ > 0, ∃ a > 0, ∃ b : ℝ, ∀ y : ℝ², ‖y‖ < δ →
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) ↔
        ¬ ∃ a' > 0, ∀ᶠ k : ℕ in atTop, a' ≤ k * ‖F^[k] y‖ ^ 4) ∧
      ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) →
        ∀ k : ℕ, k * ‖F^[k] y‖ ^ 2 ≤ b) ∧
      (y ≠ 0 → ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 2) ∧
      (¬ (∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
          lam * quartic (-c / d) (U (F^[j] y))) →
        ∀ᶠ k : ℕ in atTop, a ≤ k * ‖F^[k] y‖ ^ 4) := by
    obtain ⟨δc, hδc, ac, hac, hchar⟩ := hpart2
    obtain ⟨δ₁, hδ₁, hl1⟩ := hlocc 1 one_pos
    obtain ⟨δd, hδd, ad, had, hd⟩ := hdich 1 one_pos
    obtain ⟨-, -, -, hfast, -⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
    obtain ⟨δf, hδf, Af, hAf, Bf, hBf, hf⟩ := hfast 1 one_pos
    have hF0 : F 0 = 0 := by
      obtain ⟨C, hC⟩ := hFx.bound
      simpa using hC.self_of_nhds
    refine ⟨min (min δc δ₁) (min δd δf), lt_min (lt_min hδc hδ₁) (lt_min hδd hδf),
      min ac ad, lt_min hac had, Bf / Af, fun y hy => ?_⟩
    have hyc : ‖y‖ < δc := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy1 : ‖y‖ < δ₁ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hyd : ‖y‖ < δd := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hyf : ‖y‖ < δf := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hiff, -, hlow2⟩ := hchar y hyc
    refine ⟨hiff, fun hev k => ?_, fun hy0 => (hlow2 hy0).mono fun k hk =>
      (min_le_left _ _).trans hk, fun hno => ?_⟩
    · have hin := (hl1 y hy1).1 hev
      by_cases hy0 : y = 0
      · have h0 : 0 ≤ Bf / Af := by positivity
        rw [hy0, Function.iterate_fixed hF0 k, norm_zero]
        simpa using h0
      have hY : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0) 2
      have h1 := hf y hyf hin k
      have h2 : ‖y‖ ^ 2 * (Af * (k * ‖F^[k] y‖ ^ 2)) ≤ ‖y‖ ^ 2 * Bf := by
        nlinarith [sq_nonneg ‖F^[k] y‖]
      rw [le_div_iff₀ hAf]
      linarith [le_of_mul_le_mul_left h2 hY]
    · rcases hd y hyd with h | h
      · exact absurd ((hl1 y hy1).2 h) hno
      · exact h.mono fun k hk => (min_le_right _ _).trans hk
  refine ⟨hdich, hpart2', hlocc, fun hFc hUc => ?_⟩
  -- the starts of `exists_stay_fast_sector` for `λ = 1` are in `𝓕`
  obtain ⟨-, -, -, -, hex⟩ := (resonance14_boundary hμ h4 hUx hD hFx hl hdc).1 hΛ
  obtain ⟨r₁, hr₁, hr⟩ := hex hFc hUc 1 one_pos
  obtain ⟨δ₁, hδ₁, hl1⟩ := hlocc 1 one_pos
  refine ⟨min r₁ (δ₁ / 2), lt_min hr₁ (half_pos hδ₁), fun ζ hζ r hr0 hrr => ?_⟩
  obtain ⟨τ, hτ, hst⟩ := hr ζ hζ r hr0 (hrr.trans_le (min_le_left _ _))
  refine ⟨τ, hτ, (hl1 _ ?_).2 hst⟩
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hη1 : ‖μ ^ 2 * conj c / d‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hμ, one_pow, one_mul, Complex.norm_conj, hdc,
      div_self (norm_ne_zero_iff.2 hc0)]
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hη1, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  rw [Map.norm_ofCplx, norm_mul, norm_mul, Complex.norm_real, hζn, mul_one,
    Real.norm_of_nonneg hr0.le]
  have h2 : ‖1 + (τ : ℂ) * Complex.I‖ ≤ 2 := by
    calc ‖1 + (τ : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + |τ| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ 2 := by linarith [abs_le.mpr ⟨hτ.1, hτ.2⟩]
  have h3 : r < δ₁ / 2 := hrr.trans_le (min_le_right _ _)
  nlinarith

/-- **The family `r14Example` on the whole band.** For `μ = ±i` and every real `σ ≠ 0` the maps
`z ↦ μ (z − z² z̄ + z̄³ + σ z |z|⁴)` (`Map.r14Example`) are exactly the normal form `nf14` with
`c₁ = −μ`, `d = μ`, `c₂ = σμ`, `e₁ = e₀ = 0` (`ℓ₁ = −1`, `|d| = |c₁|`), their decisive quantity is
`Λ = −σ`, and `resonance14_boundary` decides them: locally asymptotically stable for `σ < 0`,
unstable for `σ > 0` (the members `σ = ∓1` are `Map.resonance14_equal_undecided`). -/
@[tmio T, powerlib_foundation] theorem r14Example_boundary {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) (σ : ℝ) :
    r14BoundaryCoeff (-μ) μ (σ * μ) 0 0 = -σ ∧
      (σ < 0 → Map.LocalAsymptoticStable (Map.r14Example μ σ) 0) ∧
      (0 < σ → Map.Unstable (Map.r14Example μ σ) 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hΛ : r14BoundaryCoeff (-μ) μ (σ * μ) 0 0 = -σ := by
    have : conj (-μ) * (σ * μ - 0 * -μ / μ - 0 * conj (-μ) / conj μ) = ((-σ : ℝ) : ℂ) := by
      simp only [zero_mul, zero_div, sub_zero, map_neg]
      push_cast; linear_combination (-(σ : ℂ)) * hμc
    rw [r14BoundaryCoeff, this, Complex.ofReal_re]
  have hnf : ∀ x : ℝ², Map.cplx (Map.r14Example μ σ x) =
      nf14 μ (-μ) μ (σ * μ) 0 0 (Map.cplx x) := fun x => by
    rw [Map.r14Example, Map.cplx_ofCplx, nf14]
    have h : ((‖x‖ ^ 4 : ℝ) : ℂ) = (Map.cplx x * conj (Map.cplx x)) ^ 2 := by
      rw [← cplx_normSq, Map.norm_cplx]; push_cast; ring
    rw [h]; ring
  have hU : (fun x : ℝ² => Map.cplx x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (isBigO_zero _ _).congr_left fun x => (sub_self _).symm
  have hD : (fun x => Map.cplx (Map.r14Example μ σ x) -
      nf14 μ (-μ) μ (σ * μ) 0 0 (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6 :=
    (isBigO_zero _ _).congr_left fun x => by rw [hnf, sub_self]
  have hF : Map.r14Example μ σ =O[𝓝 0] fun x => ‖x‖ := by
    refine IsBigO.of_bound (3 + |σ|) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) one_pos] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Real.norm_eq_abs, abs_norm, Map.r14Example, Map.norm_ofCplx, norm_mul, hμ, one_mul]
    set z := Map.cplx x
    have hz : ‖z‖ = ‖x‖ := Map.norm_cplx x
    have h3 : ‖x‖ ^ 3 ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg _) hx (by norm_num)
    have h5 : ‖x‖ ^ 5 ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg _) hx (by norm_num)
    calc ‖z - z ^ 2 * conj z + conj z ^ 3 + (σ : ℂ) * z * ((‖x‖ ^ 4 : ℝ) : ℂ)‖ ≤
          ‖z - z ^ 2 * conj z + conj z ^ 3‖ + ‖(σ : ℂ) * z * ((‖x‖ ^ 4 : ℝ) : ℂ)‖ :=
            norm_add_le _ _
      _ ≤ ‖z - z ^ 2 * conj z‖ + ‖conj z ^ 3‖ + ‖(σ : ℂ) * z * ((‖x‖ ^ 4 : ℝ) : ℂ)‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ ‖z‖ + ‖z ^ 2 * conj z‖ + ‖conj z ^ 3‖ + ‖(σ : ℂ) * z * ((‖x‖ ^ 4 : ℝ) : ℂ)‖ := by
            gcongr; exact norm_sub_le _ _
      _ = ‖x‖ + ‖x‖ ^ 3 + ‖x‖ ^ 3 + |σ| * ‖x‖ ^ 5 := by
            simp only [norm_mul, norm_pow, Complex.norm_conj, hz, Complex.norm_real,
              Real.norm_eq_abs, abs_norm]; ring
      _ ≤ (3 + |σ|) * ‖x‖ := by nlinarith [abs_nonneg σ]
  have hl : (conj μ * -μ).re < 0 := by
    rw [mul_neg, mul_comm, hμc]; norm_num
  have hdc : ‖μ‖ = ‖-μ‖ := by rw [norm_neg]
  obtain ⟨hs, hu⟩ := resonance14_boundary hμ h4 hU hD hF hl hdc
  refine ⟨hΛ, fun h => (hs (by rw [hΛ]; linarith)).1, fun h => hu (by rw [hΛ]; linarith) ?_⟩
  unfold Map.cplx; fun_prop

/-- The diagonal `u ℝ (1 + i)` (`u⁴ = 1`) of `Map.r14Example μ σ` is invariant:
`a ↦ a − 4a³ + 4σa⁵` along it (the fast ray of the cubic flow, `w⁴ ∈ −ℝ₊`). -/
@[tmio T, powerlib_foundation] private theorem r14Example_diag (μ : ℂ) (σ : ℝ) {u : ℂ}
    (hu : u * conj u = 1) (hu4 : u ^ 4 = 1) (a : ℝ) :
    Map.r14Example μ σ (Map.ofCplx (u * ((a : ℂ) * (1 + Complex.I)))) =
      Map.ofCplx (μ * u * (((a - 4 * a ^ 3 + 4 * σ * a ^ 5 : ℝ) : ℂ) * (1 + Complex.I))) := by
  have hcu : conj u = u ^ 3 := by
    calc conj u = u ^ 4 * conj u := by rw [hu4, one_mul]
      _ = u ^ 3 * (u * conj u) := by ring
      _ = u ^ 3 := by rw [hu, mul_one]
  rw [Map.r14Example, Map.cplx_ofCplx, Map.norm_ofCplx]
  congr 1
  have hzz : ((‖u * ((a : ℂ) * (1 + Complex.I))‖ ^ 4 : ℝ) : ℂ) =
      (u * ((a : ℂ) * (1 + Complex.I)) * conj (u * ((a : ℂ) * (1 + Complex.I)))) ^ 2 := by
    rw [← cplx_normSq]; push_cast; ring
  rw [hzz]
  simp only [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I, hcu]
  push_cast
  set I := Complex.I
  linear_combination ((a : ℂ) ^ 3 * μ * u * (I - 1) * (I ^ 4 * a ^ 2 * σ * u ^ 4 +
    I ^ 4 * a ^ 2 * σ + 2 * I ^ 3 * a ^ 2 * σ * u ^ 4 + 2 * I ^ 3 * a ^ 2 * σ - I ^ 2 * u ^ 4 -
    2 * I * a ^ 2 * σ * u ^ 4 - 2 * I * a ^ 2 * σ + 2 * I * u ^ 4 + 4 * I - a ^ 2 * σ * u ^ 4 -
    a ^ 2 * σ - u ^ 4)) * hu4 + ((a : ℂ) ^ 3 * μ * u * (I ^ 3 * a ^ 2 * σ + I ^ 2 * a ^ 2 * σ -
    3 * I * a ^ 2 * σ - 3 * a ^ 2 * σ + 4)) * Complex.I_sq

set_option maxHeartbeats 1000000 in
/-- **The lower rate `k^{−1/4}` is not uniform: the fast ray.** For `μ = ±i` (`|μ| = 1`,
`μ⁴ = 1`) and `σ ≤ 0` (`Λ = −σ ≥ 0`, `r14Example_boundary`), the diagonal `y = t (1 + i)` of
`Map.r14Example μ σ` is invariant up to the rotation `μ` and `t ↦ t − 4t³ + 4σt⁵` along it, so
`‖Fᵏ y‖² (1 + 4 k ‖y‖²) ≤ ‖y‖²` for `0 ≤ t`, `t (4 − 4σ) ≤ 1`: `‖Fᵏ y‖ = O(k^{−1/2})`, the order of
the lower bound of `resonance14_boundary`. Hence no bound `‖y‖⁴ ≤ B ‖Fᵏ y‖⁴ (1 + B k ‖y‖⁴)` holds
uniformly on a ball (the diagonal is the contracting ray `A + B e^{−4iφ} = 2 Re A` of the cubic
flow, where the form `V − S/2` vanishes; off a sector around it the bound holds,
`resonance14_boundary`). -/
@[tmio T, powerlib_foundation] theorem r14Example_fast_ray {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) {σ : ℝ} (hσ : σ ≤ 0) :
    (∀ t : ℝ, 0 ≤ t → t * (4 - 4 * σ) ≤ 1 → ∀ k : ℕ,
      ‖(Map.r14Example μ σ)^[k] (Map.ofCplx ((t : ℂ) * (1 + Complex.I)))‖ ^ 2 *
          (1 + 4 * k * ‖Map.ofCplx ((t : ℂ) * (1 + Complex.I))‖ ^ 2) ≤
        ‖Map.ofCplx ((t : ℂ) * (1 + Complex.I))‖ ^ 2) ∧
      ¬ ∃ δ > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
        ‖y‖ ^ 4 ≤ B * ‖(Map.r14Example μ σ)^[k] y‖ ^ 4 * (1 + B * k * ‖y‖ ^ 4) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hn2 : ∀ (w : ℂ) (a : ℝ), w * conj w = 1 →
      ‖Map.ofCplx (w * ((a : ℂ) * (1 + Complex.I)))‖ ^ 2 = 2 * a ^ 2 := by
    intro w a hw
    rw [Map.norm_ofCplx]
    apply Complex.ofReal_injective
    rw [cplx_normSq]
    simp only [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
    push_cast
    linear_combination ((a : ℂ) ^ 2 * (1 - Complex.I ^ 2)) * hw - (a : ℂ) ^ 2 * Complex.I_sq
  have hdiag : ∀ t : ℝ, 0 ≤ t → t * (4 - 4 * σ) ≤ 1 → ∀ k : ℕ,
      ‖(Map.r14Example μ σ)^[k] (Map.ofCplx ((t : ℂ) * (1 + Complex.I)))‖ ^ 2 *
          (1 + 4 * k * ‖Map.ofCplx ((t : ℂ) * (1 + Complex.I))‖ ^ 2) ≤
        ‖Map.ofCplx ((t : ℂ) * (1 + Complex.I))‖ ^ 2 := by
    intro t ht0 ht1 k
    obtain ⟨τ, hτ0, hτs⟩ : ∃ τ : ℕ → ℝ, τ 0 = t ∧
        ∀ j, τ (j + 1) = τ j - 4 * τ j ^ 3 + 4 * σ * τ j ^ 5 :=
      ⟨fun j => Nat.rec (motive := fun _ => ℝ) t (fun _ a => a - 4 * a ^ 3 + 4 * σ * a ^ 5) j,
        rfl, fun _ => rfl⟩
    have ht4 : t ≤ 1 / 4 := by nlinarith
    have hτb : ∀ j, 0 ≤ τ j ∧ τ j ≤ t := by
      intro j
      induction j with
      | zero => exact ⟨hτ0 ▸ ht0, hτ0.le⟩
      | succ j ih =>
        obtain ⟨h0, h1⟩ := ih
        rw [hτs]
        set a := τ j
        have ha4 : a * (4 - 4 * σ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right h1
          (by linarith)) ht1
        have ha2 : a ^ 2 ≤ a := by nlinarith
        have ha42 : a ^ 4 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
        have hs5 : 4 * σ * a ^ 5 ≤ 0 := by
          have : 0 ≤ a ^ 5 := by positivity
          nlinarith
        have hlow : 4 * a ^ 3 - 4 * σ * a ^ 5 ≤ a := by
          have e1 : -σ * a ^ 4 ≤ -σ * a ^ 2 := mul_le_mul_of_nonneg_left ha42 (by linarith)
          have e2 : a ^ 2 * (4 - 4 * σ) ≤ a := by nlinarith
          nlinarith
        constructor
        · linarith
        · nlinarith [pow_nonneg h0 3]
    have hiter : ∀ j, (Map.r14Example μ σ)^[j] (Map.ofCplx ((t : ℂ) * (1 + Complex.I))) =
        Map.ofCplx (μ ^ j * ((τ j : ℂ) * (1 + Complex.I))) := by
      intro j
      induction j with
      | zero => simp [hτ0]
      | succ j ih =>
        have hu : μ ^ j * conj (μ ^ j) = 1 := by rw [map_pow, ← mul_pow, hμc, one_pow]
        have hu4 : (μ ^ j) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
        rw [Function.iterate_succ_apply', ih, r14Example_diag μ σ hu hu4, hτs, pow_succ]
        congr 1; ring
    have hup := AlgebraicRate.pow_iterate_upper (m := 2) (c := 4) (v := τ)
      (fun j => (hτb j).1) (by norm_num) (fun j => by
        rw [hτs, show (2 + 1 : ℕ) = 3 from rfl]
        have : 4 * σ * τ j ^ 5 ≤ 0 := by
          have : 0 ≤ τ j ^ 5 := pow_nonneg (hτb j).1 5
          nlinarith
        linarith) k
    have hy : ‖Map.ofCplx ((t : ℂ) * (1 + Complex.I))‖ ^ 2 = 2 * t ^ 2 := by
      simpa using hn2 1 t (by simp)
    have hk : ‖Map.ofCplx (μ ^ k * ((τ k : ℂ) * (1 + Complex.I)))‖ ^ 2 = 2 * τ k ^ 2 :=
      hn2 _ _ (by rw [map_pow, ← mul_pow, hμc, one_pow])
    rw [hiter, hk, hy]
    rw [hτ0] at hup
    push_cast at hup
    nlinarith [hup]
  refine ⟨hdiag, ?_⟩
  rintro ⟨δ, hδ, B, hB, hb⟩
  set M := 2 * B with hM
  set t := min (min (δ / 4) 1) (min (1 / (4 - 4 * σ)) (1 / (B * M / 2 + 4 * B + 1)))
    with htdef
  have ht0 : 0 < t := lt_min (lt_min (by positivity) one_pos)
    (lt_min (div_pos one_pos (by linarith)) (by positivity))
  have htδ : t ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have htσ : t * (4 - 4 * σ) ≤ 1 := by
    have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' htdef.symm
    rw [le_div_iff₀ (by linarith)] at this; exact this
  have htB : t * (B * M / 2 + 4 * B + 1) ≤ 1 := by
    have := (min_le_right _ _).trans (min_le_right _ _) |>.trans_eq' htdef.symm
    rw [le_div_iff₀ (by positivity)] at this; exact this
  set k := ⌈M / (8 * t ^ 2)⌉₊ with hkdef
  have hk1 : M / (8 * t ^ 2) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < M / (8 * t ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  set y := Map.ofCplx ((t : ℂ) * (1 + Complex.I)) with hydef
  have hy2 : ‖y‖ ^ 2 = 2 * t ^ 2 := by simpa using hn2 1 t (by simp)
  have hyδ : ‖y‖ < δ := by
    have : ‖y‖ ≤ 2 * t := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [hy2]; nlinarith
    linarith
  have h1 := hdiag t ht0.le htσ k
  have h2 := hb y hyδ k
  rw [← hydef] at h1
  set x := ‖(Map.r14Example μ σ)^[k] y‖ with hx
  -- `8 k t² ≥ M` and `4 B k t⁴ ≤ 1`
  have hkM : M ≤ 8 * k * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hk1; linarith
  have hkB : 4 * B * k * t ^ 4 ≤ 1 := by
    have e1 : 4 * B * k * t ^ 4 ≤ 4 * B * (M / (8 * t ^ 2) + 1) * t ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2.le (by positivity))
        (by positivity)
    have e2 : 4 * B * (M / (8 * t ^ 2) + 1) * t ^ 4 = B * M / 2 * t ^ 2 + 4 * B * t ^ 4 := by
      field_simp; ring
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht4 : t ^ 4 ≤ t := by nlinarith [pow_le_pow_of_le_one ht0.le ht1 (by norm_num : 1 ≤ 4)]
    have e3 : B * M / 2 * t ^ 2 + 4 * B * t ^ 4 ≤ t * (B * M / 2 + 4 * B + 1) := by
      have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ B * M / 2)
      have := mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℝ) ≤ 4 * B)
      nlinarith
    linarith
  -- square the diagonal bound and compare
  rw [hy2] at h1
  have hx0 : 0 ≤ x ^ 2 := by positivity
  have hy4 : ‖y‖ ^ 4 = 4 * t ^ 4 := by rw [show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring, hy2]; ring
  rw [hy4] at h2
  have hsq : x ^ 4 * (1 + 8 * k * t ^ 2) ^ 2 ≤ 4 * t ^ 4 := by
    have h1' : x ^ 2 * (1 + 4 * k * (2 * t ^ 2)) ≤ 2 * t ^ 2 := h1
    have := pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 2 * (1 + 4 * k * (2 * t ^ 2))) h1' 2
    linarith
  have hbig : 2 * B < (1 + 8 * k * t ^ 2) ^ 2 := by nlinarith
  have hfac : 1 + B * k * (4 * t ^ 4) ≤ 2 := by nlinarith
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have ht4 : 0 < t ^ 4 := by positivity
  -- `4 t⁴ ≤ B x⁴ (1 + 4 B k t⁴) ≤ 2 B x⁴ < x⁴ (1 + 8 k t²)² ≤ 4 t⁴`
  have e1 : 4 * t ^ 4 ≤ 2 * B * x ^ 4 := by
    have := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ B * x ^ 4)
    nlinarith
  have e2 : 2 * B * x ^ 4 ≤ x ^ 4 * (1 + 8 * k * t ^ 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbig.le hx4]
  have hxpos : 0 < x ^ 4 := by
    rcases hx4.eq_or_lt with h | h
    · rw [← h] at e1; linarith
    · exact h
  have := mul_lt_mul_of_pos_left hbig hxpos
  linarith

end Verdict

end powerlib.Map.StrongResonanceBoundary
