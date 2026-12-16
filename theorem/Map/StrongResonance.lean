import theorem.Map.NeimarkSacker
import theorem.Map.AlgebraicRate

/-! # Strong resonances `1:3` and `1:4` of a planar map

`theorem/Map/NeimarkSacker.lean` decides a fixed point of a planar map whose multipliers are a
pair `μ, μ̄` on the unit circle by the first Lyapunov coefficient `ℓ₁ = Re(μ̄ c₁)`,
`c₁ = nsCoeff μ g`, when `μᵏ ≠ 1` for `k = 1, …, 4`. This file decides the strong resonances
`k = 3, 4` (`μ = e^{±2πi/3}`, `μ = ±i`), in the complex coordinate `z = x₀ + i x₁` (`cplx`) with
the Taylor polynomial `F(z) = μ z + ∑_{2 ≤ j + k ≤ 3} g_{jk} zʲ z̄ᵏ` (`nsJet μ g`).

* **`1:3`, `g₀₂ ≠ 0`** (`resonance13_unstable`). The term `z̄²` is resonant (`μ̄² = μ`); the
  change `w = z − h₂₀ z² − h₁₁ z z̄` leaves `w ↦ μ w + b w̄² + O(|w|³)` with `b = g₀₂` exactly (no
  other coefficient enters). For `b ≠ 0` the fixed point is unstable, from the quadratic jet
  alone: `w³ ↦ w³ + 3μ²b|w|⁴ + O(|w|⁵)` (`μ³ = 1`), so `V = Re(conj(μ²b) w³)` grows by
  `3|b|²|w|⁴ + O(|w|⁵)` per step and is positive on three sectors arbitrarily close to `0`
  (`F³(w) = w + 3μ̄ b w̄² + O(|w|³)` pushes outward along them).
* **`1:3`, `g₀₂ = 0`** (`resonance13_cubic`). Every quadratic term is removable and, among the
  cubic ones, only `w² w̄` is resonant at `1:3` (`μ^{a−b} = μ` with `a + b = 3` only for
  `(a, b) = (2, 1)`): the normal form is `w ↦ μ w + c₁ w² w̄ + O(|w|⁴)` with `c₁ = nsCoeff μ g`
  (its term `2μ̄|g₀₂|²/(μ − μ̄²)` vanishes), and `ℓ₁ < 0` gives local asymptotic stability with
  the two-sided rate `‖Fᵏ y‖ ≍ k^{−1/2}` (as at `1:4` below, with `d = 0`), `ℓ₁ > 0`
  instability.
* **`1:4`** (`resonance14`). Every quadratic term is removable; among the cubic terms `w² w̄` and
  `w̄³` are resonant (`μ̄³ = μ`): `w ↦ μ w + c₁ w² w̄ + d w̄³ + O(|w|⁴)`, `c₁ = nsCoeff μ g`,
  `d = r14Coeff μ g = g₀₃ − μ̄ g₁₁ g₀₂/(μμ̄ − μ) − 2μ̄ g₀₂ ḡ₂₀/(μ̄² − μ)`. Arnold's conditions:
  `|d| < |c₁|` and `ℓ₁ < 0` ⇒ locally asymptotically stable; `|d| < |c₁|` and `ℓ₁ > 0` ⇒ unstable;
  `|c₁| < |d|` ⇒ unstable. The Lyapunov function is the quartic form `|w|⁴ − Re(γ w⁴)`,
  `γ = conj(μ̄d)/(μ̄c₁)` (`|γ| = |d|/|c₁| < 1`), whose increment is
  `4|w|⁶ ℓ₁ (1 − |d|²/|c₁|²) + O(|w|⁷)`; the Chetaev function for `|c₁| < |d|` is
  `Re(conj(μ̄d) w⁴)`, increment `≥ 4|w|⁶|d|(|d| − |c₁|) + O(|w|⁷)`. The weaker conditions
  `ℓ₁ + |d| < 0` (stable, with the same rate) and `ℓ₁ − |d| > 0` (unstable) follow
  (`resonance14_of_lyapunovCoeff`).
  In the stable case the decay is algebraic and two-sided, `‖Fᵏ y‖² ≍ ‖y‖²/(1 + k‖y‖²)` (so
  `‖Fᵏ y‖ ≍ k^{−1/2}` for each `y ≠ 0`): the square root `V` of the quartic form obeys
  `V − D V² ≤ V ∘ F ≤ V − c V²`, compared with `t ↦ t − c t²` by
  `AlgebraicRate.norm_rate_of_lyapunov_pow`.
* **`1:4`, `ℓ₁ > 0`, every `d`** (`resonance14_unstable_of_pos`): unstable, also on the band
  `|d| = |c₁|`. For `|c₁| ≤ |d|` the Chetaev function `Re(conj(μ̄d) w⁴) + (ℓ₁/2)|w|⁴` grows by at
  least `ℓ₁²|w|⁶ + O(|w|⁷)` where it is positive (the growing invariant ray of the averaged flow
  `ẇ = A|w|²w + B w̄³`, `A = μ̄c₁`, `B = μ̄d`, is `B e^{−4iφ} = Ā`, radial rate `2 Re A`).
* **The cases the cubic normal form does not decide** at `1:4`:
  `ℓ₁ < 0` with `|d| = |c₁| > 0` (`resonance14_equal_undecided`: `z ↦ μ(z − z²z̄ + z̄³ ∓ z|z|⁴)`,
  `c₁ = −μ`, `d = μ`, the neutral ray `B e^{−4iφ} = −A` decided at fifth order, stable for `−`,
  unstable for `+`; every `σ ≠ 0` in `StrongResonanceBoundary.r14Example_boundary`);
  `ℓ₁ = 0` with `|d| < |c₁|` (`ns_lyapunov_zero_undecided`:
  `z ↦ μ z(1 + j|z|² ∓ |z|⁴)`, `c₁ = jμ`, `d = 0`, for every `|μ| = 1`); `c₁ = d = 0`
  (`Map.ns_coeff_zero_undecided`). With `ℓ₁ = 0` and `|c₁| < |d|`, `resonance14` gives
  instability. Not decided here: `ℓ₁ = 0`, `|d| = |c₁| > 0` (a stable and an unstable family
  with the same normal form of order five:
  `StrongResonanceDegenerate.resonance14_lyapunov_zero_examples`). The band
  `ℓ₁ < 0`, `|d| = |c₁|` is decided at fifth order by `Re(c̄₁(c₂ − e₁c₁/d − e₀c̄₁/d̄))`
  (`theorem/Map/StrongResonanceBoundary.lean`, `StrongResonanceBoundary.resonance14_boundary`).

Scope.
* Maps `F : ℝ² → ℝ²` read in the complex coordinate `cplx` (an isometry), the expansion an
  explicit hypothesis on a ball (`K ‖x‖³` for `resonance13_unstable`, `K ‖x‖⁴` otherwise), the
  map semantics of `theorem/Map/Defs.lean`; the verdicts are proved, and the two-sided rate
  `‖Fᵏ y‖ ≍ k^{−1/2}` in every stable case (`resonance14`, `resonance14_of_lyapunovCoeff`,
  `resonance13_cubic`); no invariant sets, no bifurcation under a parameter.
* The reduction of a fixed point of a map on `ℝⁿ` to this planar map is
  `theorem/Periodic/StrongResonanceReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35
(the strong resonances `1:3` and `1:4`, their normal forms and the stability conditions
`|A| ≷ |B|` at `1:4`); Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5
(resonances `1:3`, `1:4`; `B₁ = g₀₂` in the normalization `g'₀₂ = 2 g₀₂` of
`theorem/Map/NeimarkSacker.lean`); the open item of `theorem/Map/NeimarkSacker.lean` (Scope:
"`k = 3` keeps the term `z̄²`, `k = 4` keeps `z̄³` … all four are excluded here");
`Map.unstable_of_add_pow_le`, `Map.localAsymptoticStable_of_sq_lyapunov`; the near-identity
change `Map.nfChange` with its bounds `Map.isBigO_nfChange_sub_self`, `Map.isBigO_nfChange_sub`.

Results.
* `resonance13_unstable` — `1:3` with `g₀₂ ≠ 0`: unstable.
* `resonance13_cubic` — `1:3` with `g₀₂ = 0`: the first Lyapunov coefficient decides (with
  the rate in the stable case).
* `r14Coeff`, `resonance14` — `1:4`: the coefficient `d` and Arnold's conditions.
* `resonance14_unstable_of_pos` — `1:4`: `ℓ₁ > 0` ⇒ unstable, for every `d`.
* `resonance14_of_lyapunovCoeff` — `1:4`: the conditions `ℓ₁ ± |d| ≷ 0`.
* `r14Example`, `r14ExampleJet`, `resonance14_equal_undecided`, `nsZeroExample`,
  `nsZeroExampleJet`, `ns_lyapunov_zero_undecided` — the undecided cases.

Corrections.
None: an extension (the strong resonances `1:3`, `1:4` excluded by
`theorem/Map/NeimarkSacker.lean`).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map

open Filter Topology Asymptotics ComplexConjugate

/-! ## Small complex functions -/

section Small

variable {Z : Type*} {l : Filter Z}

/-- `g^j = O(g)` for `j ≥ 1` when `g = O(1)`. -/
@[tmio T, powerlib_foundation] private theorem sr_pow_le {g : Z → ℝ}
    (hg : g =O[l] fun _ => (1 : ℝ)) {i j : ℕ} (hij : i ≤ j) :
    (fun z => g z ^ j) =O[l] fun z => g z ^ i := by
  have := (isBigO_refl (fun z => g z ^ i) l).mul (hg.pow (j - i))
  refine this.congr' (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · show g z ^ i * g z ^ (j - i) = g z ^ j
    rw [← pow_add, Nat.add_sub_cancel' hij]
  · show g z ^ i * 1 ^ (j - i) = g z ^ i
    simp

@[tmio T, powerlib_foundation] private theorem sr_jet (μ : ℂ) (g' : ℕ → ℕ → ℂ)
    {u : Z → ℂ} {g : Z → ℝ} (hu : u =O[l] g) (hg : g =O[l] fun _ => (1 : ℝ)) :
    (fun z => nsJet μ g' (u z) - μ * u z) =O[l] fun z => g z ^ 2 := by
  have h3 : ∀ a b, a + b = 3 → (fun z => g' a b * u z ^ a * conj (u z) ^ b) =O[l]
      fun z => g z ^ 2 := fun a b hab =>
    ((isBigO_monomial_conj hu a b (g' a b)).trans (by rw [hab]; exact sr_pow_le hg (by norm_num)))
  have e := ((((((isBigO_monomial_conj hu 2 0 (g' 2 0)).add
    (isBigO_monomial_conj hu 1 1 (g' 1 1))).add (isBigO_monomial_conj hu 0 2 (g' 0 2))).add
    (h3 3 0 rfl)).add (h3 2 1 rfl)).add (h3 1 2 rfl)).add (h3 0 3 rfl)
  refine e.congr_left fun z => ?_
  simp only [nsJet]; ring

end Small

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Chetaev seeds -/

section Seed

/-- **Points where `Re(β Uᵏ) > 0` near `0`.** If `U(x) = cplx x + O(‖x‖²)` near `0`, `β ≠ 0` and
`k ≠ 0`, there are points arbitrarily close to `0` with `Re(β U(x)ᵏ) > 0`: along the ray
`x = t ζ`, `ζᵏ = β̄/|β|`, `β Uᵏ = tᵏ (|β| + o(1))`. -/
@[tmio T, powerlib_foundation] private theorem sr_seed {U : ℝ² → ℂ} {K₀ : ℝ}
    (hU : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖U x - cplx x‖ ≤ K₀ * ‖x‖ ^ 2) {β : ℂ} (hβ : β ≠ 0) {k : ℕ}
    (hk : k ≠ 0) : ∀ δ > 0, ∃ y : ℝ², ‖y - 0‖ < δ ∧ 0 < (β * U y ^ k).re := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (conj β / (‖β‖ : ℂ)) (Nat.pos_of_ne_zero hk)
  have hβn : (0 : ℝ) < ‖β‖ := norm_pos_iff.mpr hβ
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ k = 1 := by
      rw [← norm_pow, hζ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβn, div_self hβn.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp h1
  have hβζ : β * ζ ^ k = (‖β‖ : ℂ) := by
    rw [hζ, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast hβn.ne'
    field_simp
    push_cast; ring
  set y : ℝ → ℝ² := fun t => ofCplx ((t : ℂ) * ζ) with hy
  have hyn : ∀ t : ℝ, ‖y t‖ = |t| := fun t => by
    rw [hy, norm_ofCplx, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous y := by
      have : Continuous fun t : ℝ => ((t : ℂ) * ζ) := by fun_prop
      exact Complex.orthonormalBasisOneI.repr.continuous.comp this
    have h0 : y 0 = 0 := by simp [hy, ofCplx]
    simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  -- `U(y t)/t → ζ`
  have hlim : Tendsto (fun t : ℝ => U (y t) / (t : ℂ)) (𝓝[>] 0) (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun t => |K₀| * t) ?_
    · filter_upwards [hy0.eventually hU, self_mem_nhdsWithin] with t ht ht0
      have ht0' : (0 : ℝ) < t := ht0
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0'.ne'
      have e : U (y t) / (t : ℂ) - ζ = (U (y t) - cplx (y t)) / (t : ℂ) := by
        rw [hy, cplx_ofCplx]; field_simp
      rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0', div_le_iff₀ ht0']
      rw [hyn, abs_of_pos ht0'] at ht
      calc ‖U (y t) - cplx (y t)‖ ≤ K₀ * t ^ 2 := ht
        _ ≤ |K₀| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = |K₀| * t * t := by ring
    · have hc : Continuous fun t : ℝ => |K₀| * t := by fun_prop
      have : Tendsto (fun t : ℝ => |K₀| * t) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim2 : Tendsto (fun t : ℝ => (β * (U (y t) / (t : ℂ)) ^ k).re) (𝓝[>] 0)
      (𝓝 ‖β‖) := by
    have hc : Continuous fun z : ℂ => (β * z ^ k).re := by fun_prop
    have := (hc.tendsto ζ).comp hlim
    rwa [Function.comp_def, hβζ, Complex.ofReal_re] at this
  intro δ hδ
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ := h1.and h2
  obtain ⟨t, ⟨htpos, htδ⟩, ht⟩ := (hsmall.and (hlim2.eventually (lt_mem_nhds hβn))).exists
  refine ⟨y t, by rw [sub_zero, hyn, abs_of_pos htpos]; exact htδ, ?_⟩
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have e : β * U (y t) ^ k = ((t ^ k : ℝ) : ℂ) * (β * (U (y t) / (t : ℂ)) ^ k) := by
    rw [div_pow]; push_cast; field_simp
  rw [e, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) (by linarith)

end Seed

/-! ## The resonance `1:3` -/

section Resonance13

/-- The quadratic near-identity change `u ↦ u − a u² − b u ū`. -/
private def qch (a b u : ℂ) : ℂ := u - a * u ^ 2 - b * u * conj u

/-- **The key identity at `1:3`.** If `a (μ² − μ) = g₂₀` and `b (μ μ̄ − μ) = g₁₁`, then
`Φ(J(u)) − (μ Φ(u) + g₀₂ conj(Φ(u))²)`, `Φ = qch a b`, `J = nsJet μ g`, consists of terms of order
at least three only. -/
@[tmio T, powerlib_foundation] private theorem qch_identity {μ a b : ℂ} {g : ℕ → ℕ → ℂ}
    (E20 : a * (μ ^ 2 - μ) = g 2 0) (E11 : b * (μ * conj μ - μ) = g 1 1) (u : ℂ) :
    qch a b (nsJet μ g u) - (μ * qch a b u + g 0 2 * conj (qch a b u) ^ 2) =
      (g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u + g 1 2 * u * conj u ^ 2 + g 0 3 * conj u ^ 3) -
        a * (nsJet μ g u * nsJet μ g u - μ * u * (μ * u)) -
        b * (nsJet μ g u * conj (nsJet μ g u) - μ * u * conj (μ * u)) -
        g 0 2 * (conj (qch a b u) * conj (qch a b u) - conj u * conj u) := by
  simp only [qch, nsJet, map_add, map_sub, map_mul, map_pow, Complex.conj_conj]
  linear_combination (-u ^ 2) * E20 + (-(u * conj u)) * E11

set_option maxHeartbeats 2000000 in
/-- **The strong resonance `1:3`: a nonzero `z̄²` coefficient makes the fixed point unstable.**
Let `F : ℝ² → ℝ²` have, in the complex coordinate `z = x₀ + i x₁` (`cplx`), the expansion
`F(z) = μ z + g₂₀ z² + g₁₁ z z̄ + g₀₂ z̄² + O(|z|³)` (`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖³`
on `‖x‖ ≤ ρ`; the cubic terms of `nsJet` are irrelevant) with `|μ| = 1`, `μ³ = 1`, `μ ≠ 1`. The
change `w = z − h₂₀ z² − h₁₁ z z̄` removes the nonresonant quadratic terms and leaves
`w ↦ μ w + b w̄² + O(|w|³)` with `b = g₀₂` (the term `z̄²` is resonant: `μ̄² = μ`). If
`g₀₂ ≠ 0`, `0` is unstable: `V = Re(β w³)`, `β = conj(μ² g₀₂)`, grows by
`3 |g₀₂|² |w|⁴ + O(|w|⁵)` per step (`w³ ↦ w³ + 3 μ² g₀₂ |w|⁴ + O(|w|⁵)`, since `μ³ = 1`), and is
positive on three sectors arbitrarily close to `0` (a discrete Chetaev function,
`unstable_of_add_pow_le`). -/
@[tmio T, powerlib_foundation] theorem resonance13_unstable {F : ℝ² → ℝ²} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 3)
    (hb : g 0 2 ≠ 0) : Unstable F 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have d20 : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 (sub_ne_zero.mpr h1)
  have d11 : μ * conj μ - μ ≠ 0 := by
    rw [hμc, show (1 : ℂ) - μ = -(μ - 1) by ring]; exact neg_ne_zero.mpr (sub_ne_zero.mpr h1)
  set a := g 2 0 / (μ ^ 2 - μ) with ha
  set b' := g 1 1 / (μ * conj μ - μ) with hb'
  have E20 : a * (μ ^ 2 - μ) = g 2 0 := div_mul_cancel₀ _ d20
  have E11 : b' * (μ * conj μ - μ) = g 1 1 := div_mul_cancel₀ _ d11
  set b := g 0 2 with hbdef
  -- the coordinate and the norm
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hcx0 : Tendsto cplx (𝓝 0) (𝓝 0) := hcx.trans_tendsto hN0
  have hpow : ∀ i j : ℕ, i ≤ j → (fun x => N x ^ j) =O[𝓝 0] fun x => N x ^ i :=
    fun i j hij => sr_pow_le hN1 hij
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  -- the map in the coordinate
  have hab : (fun x : ℝ² => cplx (F x) - nsJet μ g (cplx x)) =O[𝓝 0] fun x => N x ^ 3 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) hρ] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [hN] using hF x hx
  have hJ2 : (fun x : ℝ² => nsJet μ g (cplx x) - μ * cplx x) =O[𝓝 0] fun x => N x ^ 2 :=
    sr_jet μ g hcx hN1
  have hJ : (fun x : ℝ² => nsJet μ g (cplx x)) =O[𝓝 0] N :=
    ((hJ2.trans (hp1 2 (by norm_num))).add (hcx.const_mul_left μ)).congr_left
      fun x => sub_add_cancel _ _
  have hFx : (fun x : ℝ² => cplx (F x)) =O[𝓝 0] N :=
    ((hab.trans (hp1 3 (by norm_num))).add hJ).congr_left fun x => sub_add_cancel _ _
  -- the coordinate `w = Φ(z)`
  set U : ℝ² → ℂ := fun x => qch a b' (cplx x) with hU
  have hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => N x ^ 2 := by
    have e := ((isBigO_monomial_conj hcx 2 0 a).add (isBigO_monomial_conj hcx 1 1 b')).neg_left
    refine e.congr_left fun x => ?_
    simp only [hU, qch]; ring
  have hUO : U =O[𝓝 0] N :=
    ((hUx.trans (hp1 2 (by norm_num))).add hcx).congr_left fun x => sub_add_cancel _ _
  -- `qch` is Lipschitz to the order needed
  have hlip : (fun x => U (F x) - qch a b' (nsJet μ g (cplx x))) =O[𝓝 0]
      fun x => N x ^ 3 := by
    have h2 := isBigO_mul_sub_mul hFx hJ hab hab
    have h2' := isBigO_mul_sub_mul (isBigO_conj hFx) hJ hab
      ((isBigO_conj hab).congr_left fun x => by rw [map_sub])
    have e := (hab.sub (((h2.trans ((isBigO_refl _ _).mul hN1)).congr_right
      fun x => by ring).const_mul_left a)).sub
      (((h2'.trans ((isBigO_refl _ _).mul hN1)).congr_right fun x => by ring).const_mul_left b')
    refine e.congr_left fun x => ?_
    simp only [hU, qch]; ring
  have hkey : (fun x => qch a b' (nsJet μ g (cplx x)) - (μ * U x + b * conj (U x) ^ 2))
      =O[𝓝 0] fun x => N x ^ 3 := by
    have t0 : (fun x : ℝ² => g 3 0 * cplx x ^ 3 + g 2 1 * cplx x ^ 2 * conj (cplx x) +
        g 1 2 * cplx x * conj (cplx x) ^ 2 + g 0 3 * conj (cplx x) ^ 3) =O[𝓝 0]
        fun x => N x ^ 3 := by
      have := (((isBigO_monomial_conj hcx 3 0 (g 3 0)).add
        (isBigO_monomial_conj hcx 2 1 (g 2 1))).add (isBigO_monomial_conj hcx 1 2 (g 1 2))).add
        (isBigO_monomial_conj hcx 0 3 (g 0 3))
      refine this.congr_left fun x => ?_
      ring
    have hμx : (fun x : ℝ² => μ * cplx x) =O[𝓝 0] N := hcx.const_mul_left μ
    have t1 := ((isBigO_mul_sub_mul hJ hμx hJ2 hJ2).congr_right fun x => by ring :
      (fun x => nsJet μ g (cplx x) * nsJet μ g (cplx x) - μ * cplx x * (μ * cplx x)) =O[𝓝 0]
        fun x => N x ^ 3)
    have hJ2b : (fun x : ℝ² => conj (nsJet μ g (cplx x)) - conj (μ * cplx x)) =O[𝓝 0]
        fun x => N x ^ 2 := (isBigO_conj hJ2).congr_left fun x => by rw [map_sub]
    have t2 := ((isBigO_mul_sub_mul (isBigO_conj hJ) hμx hJ2 hJ2b).congr_right fun x => by ring :
      (fun x => nsJet μ g (cplx x) * conj (nsJet μ g (cplx x)) - μ * cplx x * conj (μ * cplx x))
        =O[𝓝 0] fun x => N x ^ 3)
    have hUxb : (fun x => conj (U x) - conj (cplx x)) =O[𝓝 0] fun x => N x ^ 2 :=
      (isBigO_conj hUx).congr_left fun x => by rw [map_sub]
    have t3 := ((isBigO_mul_sub_mul (isBigO_conj hUO) (isBigO_conj hcx) hUxb hUxb).congr_right
      fun x => by ring : (fun x => conj (U x) * conj (U x) - conj (cplx x) * conj (cplx x))
        =O[𝓝 0] fun x => N x ^ 3)
    refine (((t0.sub (t1.const_mul_left a)).sub (t2.const_mul_left b')).sub
      (t3.const_mul_left b)).congr_left fun x => ?_
    rw [qch_identity E20 E11 (cplx x)]
  have hD : (fun x => U (F x) - (μ * U x + b * conj (U x) ^ 2)) =O[𝓝 0] fun x => N x ^ 3 :=
    (hlip.add hkey).congr_left fun x => by ring
  -- the cube
  have hSO : (fun x => μ * U x + b * conj (U x) ^ 2) =O[𝓝 0] N :=
    (hUO.const_mul_left μ).add ((((isBigO_conj hUO).pow 2).const_mul_left b).trans
      ((hp1 2 (by norm_num)).congr_left fun x => by ring))
  have hUF : (fun x => U (F x)) =O[𝓝 0] N :=
    ((hD.trans (hp1 3 (by norm_num))).add hSO).congr_left fun x => sub_add_cancel _ _
  have hcube : (fun x => U (F x) ^ 3 - (U x ^ 3 + 3 * μ ^ 2 * b * (U x * conj (U x)) ^ 2))
      =O[𝓝 0] fun x => N x ^ 5 := by
    have c1 := ((isBigO_mul_mul_sub_mul_mul hUF hUF hSO hSO hD hD hD).congr_right fun x => by ring :
      (fun x => U (F x) * U (F x) * U (F x) - (μ * U x + b * conj (U x) ^ 2) *
        (μ * U x + b * conj (U x) ^ 2) * (μ * U x + b * conj (U x) ^ 2)) =O[𝓝 0]
        fun x => N x ^ 5)
    have c2a : (fun x => 3 * μ * b ^ 2 * U x ^ 1 * conj (U x) ^ 4) =O[𝓝 0]
        fun x => N x ^ 5 := isBigO_monomial_conj hUO 1 4 _
    have c2b : (fun x => b ^ 3 * U x ^ 0 * conj (U x) ^ 6) =O[𝓝 0] fun x => N x ^ 5 :=
      (isBigO_monomial_conj hUO 0 6 _).trans (hpow 5 6 (by norm_num))
    refine (c1.add (c2a.add c2b)).congr_left fun x => ?_
    linear_combination (-(U x ^ 3)) * h3
  -- the Chetaev function `V = Re(β w³)`
  set β := conj (μ ^ 2 * b) with hβ
  have hβn : ‖β‖ = ‖b‖ := by rw [hβ, Complex.norm_conj, norm_mul, norm_pow, hμ, one_pow, one_mul]
  have hβ0 : β ≠ 0 := by
    rw [hβ, map_ne_zero]; exact mul_ne_zero (pow_ne_zero 2 hμ0) hb
  set V : ℝ² → ℝ := fun x => (β * U x ^ 3).re with hV
  have hbr : ∀ x, (β * (3 * μ ^ 2 * b * (U x * conj (U x)) ^ 2)).re = 3 * ‖b‖ ^ 2 * ‖U x‖ ^ 4 := by
    intro x
    have e1 : β * (3 * μ ^ 2 * b * (U x * conj (U x)) ^ 2) =
        3 * (μ ^ 2 * b * conj (μ ^ 2 * b)) * (U x * conj (U x)) ^ 2 := by rw [hβ]; ring
    rw [e1, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, norm_pow, hμ, one_pow, one_mul]
    norm_cast
    ring
  have hVstep : (fun x => V (F x) - V x - 3 * ‖b‖ ^ 2 * ‖U x‖ ^ 4) =O[𝓝 0]
      fun x => N x ^ 5 := by
    have hre : (fun x => (β * (U (F x) ^ 3 - (U x ^ 3 + 3 * μ ^ 2 * b *
        (U x * conj (U x)) ^ 2))).re) =O[𝓝 0] fun x => N x ^ 5 := by
      refine (IsBigO.of_bound ‖β‖ (Eventually.of_forall fun x => ?_)).trans hcube
      rw [Real.norm_eq_abs, ← norm_mul]
      exact Complex.abs_re_le_norm _
    refine hre.congr_left fun x => ?_
    simp only [hV]
    rw [← hbr x, ← Complex.sub_re, ← Complex.sub_re, ← mul_sub, ← mul_sub]
    congr 2
    ring
  have hVo : (fun x => V (F x) - V x - 3 * ‖b‖ ^ 2 * ‖U x‖ ^ 4) =o[𝓝 0] fun x => N x ^ 4 :=
    hVstep.trans_isLittleO (Dynamics.isLittleO_pow_of_tendsto hN0 (by norm_num : 4 < 5))
  have hUxo : (fun x => U x - cplx x) =o[𝓝 0] N :=
    hUx.trans_isLittleO ((Dynamics.isLittleO_pow_of_tendsto hN0
      (by norm_num : 1 < 2)).congr_right fun x => pow_one _)
  have hcomp : ∀ᶠ x in 𝓝 (0 : ℝ²), N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x := by
    filter_upwards [hUxo.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simp only [hN, Real.norm_eq_abs, abs_norm] at hx ⊢
    have h1 := norm_sub_norm_le (U x) (cplx x)
    have h2 := norm_sub_norm_le (cplx x) (U x)
    rw [norm_cplx] at h1 h2
    rw [norm_sub_rev] at h2
    constructor <;> linarith [norm_nonneg x]
  have hbpos : 0 < ‖b‖ ^ 2 := by have := norm_pos_iff.mpr hb; positivity
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
      ‖V (F x) - V x - 3 * ‖b‖ ^ 2 * ‖U x‖ ^ 4‖ ≤ (‖b‖ ^ 2 / 16) * ‖N x ^ 4‖ :=
    hcomp.and (hVo.def (by positivity))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r' := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
      |V (F y) - V y - 3 * ‖b‖ ^ 2 * ‖U y‖ ^ 4| ≤ (‖b‖ ^ 2 / 16) * ‖y‖ ^ 4 ∧ ‖y‖ ≤ 1 := by
    intro y hy
    rw [sub_zero] at hy
    obtain ⟨h1, h2⟩ := hball (show dist y 0 < r by
      rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
    simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2
    exact ⟨h1, h2, (hy.trans_le (min_le_right _ _)).le⟩
  have hVle : ∀ y : ℝ², ‖y - 0‖ < r' → |V y| ≤ 8 * ‖b‖ * ‖y‖ ^ 3 := by
    intro y hy
    obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
    calc |V y| ≤ ‖β * U y ^ 3‖ := Complex.abs_re_le_norm _
      _ = ‖b‖ * ‖U y‖ ^ 3 := by rw [norm_mul, norm_pow, hβn]
      _ ≤ ‖b‖ * (2 * ‖y‖) ^ 3 := by gcongr
      _ = 8 * ‖b‖ * ‖y‖ ^ 3 := by ring
  refine unstable_of_add_pow_le (V := V) (B := 8 * ‖b‖) (c := 1 / 512) (m := 2) hr'0
    (by norm_num) (fun y hy => ?_) (fun y hy _ => ?_) ?_
  · obtain ⟨-, -, h3⟩ := hpt y hy
    have := hVle y hy
    have : ‖y‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
    calc V y ≤ |V y| := le_abs_self _
      _ ≤ 8 * ‖b‖ * ‖y‖ ^ 3 := hVle y hy
      _ ≤ 8 * ‖b‖ * 1 := by gcongr
      _ = 8 * ‖b‖ := mul_one _
  · obtain ⟨⟨h1, -⟩, h2, h3⟩ := hpt y hy
    have hV2 : V y ^ 2 ≤ 64 * ‖b‖ ^ 2 * ‖y‖ ^ 6 := by
      have := hVle y hy
      have h0 : 0 ≤ |V y| := abs_nonneg _
      calc V y ^ 2 = |V y| ^ 2 := (sq_abs _).symm
        _ ≤ (8 * ‖b‖ * ‖y‖ ^ 3) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 64 * ‖b‖ ^ 2 * ‖y‖ ^ 6 := by ring
    have h64 : ‖y‖ ^ 6 ≤ ‖y‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
    have hU4 : ‖y‖ ^ 4 / 16 ≤ ‖U y‖ ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h1 4
      calc ‖y‖ ^ 4 / 16 = (‖y‖ / 2) ^ 4 := by ring
        _ ≤ ‖U y‖ ^ 4 := this
    have h2' := (abs_le.mp h2).1
    nlinarith [mul_le_mul_of_nonneg_left h64 hbpos.le,
      mul_le_mul_of_nonneg_left hU4 hbpos.le]
  · obtain ⟨K₀, hK₀⟩ := hUx.bound
    refine sr_seed (U := U) (K₀ := K₀) ?_ hβ0 (by norm_num)
    filter_upwards [hK₀] with x hx
    simpa [hN] using hx

end Resonance13

/-! ## The cubic normal form with a resonant `z̄³` -/

section Cubic

/-- **The coefficient `d` of the resonant term `w̄³` at `1:4`.** For `μ⁴ = 1`, `μ² ≠ 1` the change
that removes the quadratic terms leaves the coefficient
`d = g₀₃ − μ̄ g₁₁ g₀₂/(μ μ̄ − μ) − 2 μ̄ g₀₂ ḡ₂₀/(μ̄² − μ)` of `w̄³`. -/
def r14Coeff (μ : ℂ) (g : ℕ → ℕ → ℂ) : ℂ :=
  g 0 3 - conj μ * (g 1 1 / (μ * conj μ - μ)) * g 0 2 -
    2 * conj μ * (g 0 2 / (conj μ ^ 2 - μ)) * conj (g 2 0)

/-- **The key identity with a resonant `ū³`.** Under the homological equations, with the equation
of `ū³` replaced by `h₀₃ (μ̄³ − μ) = R₀₃ − d`, `Φ(J(u)) − (μ Φ + c Φ² Φ̄ + d Φ̄³)` consists of terms
of order at least four. -/
@[tmio T, powerlib_foundation] private theorem srnf_identity {μ c d : ℂ} {g h : ℕ → ℕ → ℂ}
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) (u : ℂ) :
    nfChange h (nsJet μ g u) - (μ * nfChange h u + c * nfChange h u ^ 2 * conj (nfChange h u) +
        d * conj (nfChange h u) ^ 3) =
      -nfPol h (μ * u) (g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u + g 1 2 * u * conj u ^ 2 +
          g 0 3 * conj u ^ 3) -
        nfQuad h (nsJet μ g u - μ * u) -
        (nfCubic h (nsJet μ g u) - nfCubic h (μ * u)) -
        c * (nfChange h u ^ 2 * conj (nfChange h u) - u ^ 2 * conj u) -
        d * (conj (nfChange h u) ^ 3 - conj u ^ 3) := by
  simp only [nfChange, nfQuad, nfCubic, nfPol, nsJet, map_add, map_sub, map_mul, map_pow,
    Complex.conj_conj]
  linear_combination (-u ^ 2) * E20 + (-(u * conj u)) * E11 + (-conj u ^ 2) * E02 +
    (-u ^ 3) * E30 + (-(u * conj u ^ 2)) * E12 + (-conj u ^ 3) * E03 + (u ^ 2 * conj u) * Ec

/-- **The residual of the resonant normal form is of order four** (under the equations of
`srnf_identity`). -/
@[tmio T, powerlib_foundation] private theorem srnf_residual {μ c d : ℂ} {g h : ℕ → ℕ → ℂ}
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) :
    (fun u : ℂ => nfChange h (nsJet μ g u) - (μ * nfChange h u +
      c * nfChange h u ^ 2 * conj (nfChange h u) + d * conj (nfChange h u) ^ 3)) =O[𝓝 0]
      fun u => ‖u‖ ^ 4 := by
  set N : ℂ → ℝ := fun u => ‖u‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℂ)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hu : (fun u : ℂ => u) =O[𝓝 0] N := (isBigO_refl (fun u : ℂ => u) _).norm_right
  have hpow : ∀ i j : ℕ, i ≤ j → (fun u => N u ^ j) =O[𝓝 0] fun u => N u ^ i :=
    fun i j hij => sr_pow_le hN1 hij
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun u => N u ^ j) =O[𝓝 0] N := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  have hg₃ : (fun u : ℂ => g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u + g 1 2 * u * conj u ^ 2 +
      g 0 3 * conj u ^ 3) =O[𝓝 0] fun u => N u ^ 3 := by
    refine ((((isBigO_monomial_conj hu 3 0 (g 3 0)).add
      (isBigO_monomial_conj hu 2 1 (g 2 1))).add (isBigO_monomial_conj hu 1 2 (g 1 2))).add
      (isBigO_monomial_conj hu 0 3 (g 0 3))).congr_left fun u => ?_
    ring
  have hδ : (fun u : ℂ => nsJet μ g u - μ * u) =O[𝓝 0] fun u => N u ^ 2 := sr_jet μ g hu hN1
  have hJ : (fun u : ℂ => nsJet μ g u) =O[𝓝 0] N :=
    ((hδ.trans (hp1 2 (by norm_num))).add (hu.const_mul_left μ)).congr_left
      fun u => sub_add_cancel _ _
  have hμu : (fun u : ℂ => μ * u) =O[𝓝 0] N := hu.const_mul_left μ
  have hψ : (fun u : ℂ => nfQuad h u + nfCubic h u) =O[𝓝 0] fun u => N u ^ 2 := by
    have h4 := (isBigO_monomial_conj hu 3 0 (h 3 0)).trans (hpow 2 3 (by norm_num))
    have h5 := (isBigO_monomial_conj hu 1 2 (h 1 2)).trans (hpow 2 3 (by norm_num))
    have h6 := (isBigO_monomial_conj hu 0 3 (h 0 3)).trans (hpow 2 3 (by norm_num))
    refine (((((isBigO_monomial_conj hu 2 0 (h 2 0)).add (isBigO_monomial_conj hu 1 1 (h 1 1))).add
      (isBigO_monomial_conj hu 0 2 (h 0 2))).add h4).add h5).add h6 |>.congr_left fun u => ?_
    simp only [nfQuad, nfCubic]; ring
  have hΦu : (fun u : ℂ => nfChange h u - u) =O[𝓝 0] fun u => N u ^ 2 :=
    hψ.neg_left.congr_left fun u => by simp only [nfChange]; ring
  have hΦ : (fun u : ℂ => nfChange h u) =O[𝓝 0] N :=
    ((hΦu.trans (hp1 2 (by norm_num))).add hu).congr_left fun u => sub_add_cancel _ _
  have t1 : (fun u : ℂ => nfPol h (μ * u) (g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u +
      g 1 2 * u * conj u ^ 2 + g 0 3 * conj u ^ 3)) =O[𝓝 0] fun u => N u ^ 4 := by
    have a1 := ((hμu.mul hg₃).const_mul_left (2 * h 2 0))
    have a2 := ((hμu.mul (isBigO_conj hg₃)).add ((isBigO_conj hμu).mul hg₃)).const_mul_left (h 1 1)
    have a3 := (((isBigO_conj hμu).mul (isBigO_conj hg₃)).const_mul_left (2 * h 0 2))
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfPol]; ring
    · ring
  have t2 : (fun u : ℂ => nfQuad h (nsJet μ g u - μ * u)) =O[𝓝 0] fun u => N u ^ 4 := by
    have a1 := (hδ.mul hδ).const_mul_left (h 2 0)
    have a2 := (hδ.mul (isBigO_conj hδ)).const_mul_left (h 1 1)
    have a3 := ((isBigO_conj hδ).mul (isBigO_conj hδ)).const_mul_left (h 0 2)
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfQuad]; ring
    · ring
  have t3 : (fun u : ℂ => nfCubic h (nsJet μ g u) - nfCubic h (μ * u)) =O[𝓝 0]
      fun u => N u ^ 4 := by
    have hJb := isBigO_conj hJ
    have hμb := isBigO_conj hμu
    have hδb : (fun u : ℂ => conj (nsJet μ g u) - conj (μ * u)) =O[𝓝 0] fun u => N u ^ 2 :=
      (isBigO_conj hδ).congr_left fun u => by rw [map_sub]
    have a1 := (isBigO_mul_mul_sub_mul_mul hJ hJ hμu hμu hδ hδ hδ).const_mul_left (h 3 0)
    have a2 := (isBigO_mul_mul_sub_mul_mul hJb hJb hμu hμb hδ hδb hδb).const_mul_left (h 1 2)
    have a3 := (isBigO_mul_mul_sub_mul_mul hJb hJb hμb hμb hδb hδb hδb).const_mul_left (h 0 3)
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfCubic]; ring
    · ring
  have hΦub : (fun u : ℂ => conj (nfChange h u) - conj u) =O[𝓝 0] fun u => N u ^ 2 :=
    (isBigO_conj hΦu).congr_left fun u => by rw [map_sub]
  have t4 : (fun u : ℂ => nfChange h u ^ 2 * conj (nfChange h u) - u ^ 2 * conj u) =O[𝓝 0]
      fun u => N u ^ 4 := by
    refine ((isBigO_mul_mul_sub_mul_mul hΦ (isBigO_conj hΦ) hu hu hΦu hΦu hΦub).congr_left
      fun u => ?_).congr_right fun u => ?_
    · ring
    · ring
  have t5 : (fun u : ℂ => conj (nfChange h u) ^ 3 - conj u ^ 3) =O[𝓝 0] fun u => N u ^ 4 := by
    refine ((isBigO_mul_mul_sub_mul_mul (isBigO_conj hΦ) (isBigO_conj hΦ) (isBigO_conj hu)
      (isBigO_conj hu) hΦub hΦub hΦub).congr_left fun u => ?_).congr_right fun u => ?_
    · ring
    · ring
  refine (((((t1.neg_left.sub t2).sub t3).sub (t4.const_mul_left c)).sub
    (t5.const_mul_left d)).congr_left fun u => ?_)
  rw [srnf_identity E20 E11 E02 E30 E12 E03 Ec u]

variable {Z : Type*} {l : Filter Z}

/-- **The principal part of the quartic Lyapunov function.** With `ρ = w w̄`,
`X = (μc̄ + μ̄c) ρ² + μ d̄ w⁴ + μ̄ d w̄⁴` and `γ = conj(μ̄d)/(μ̄c)`:
`Re(2ρX − γ · 4μ³(c ρ w⁴ + d ρ³)) = 4|w|⁶ Re(μ̄c)(1 − |d|²/|c|²)` when `d = 0` or `μ⁴ = 1`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_principal (μ c d w : ℂ)
    (hμc : μ * conj μ = 1) (hc : c ≠ 0)
    (hd : d = 0 ∨ μ ^ 4 = 1) :
    (2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 + μ * conj d * w ^ 4 +
        conj μ * d * conj w ^ 4) -
      conj (conj μ * d) / (conj μ * c) *
        (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3))).re =
    4 * ‖w‖ ^ 6 * (conj μ * c).re * (1 - ‖d‖ ^ 2 / ‖c‖ ^ 2) := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμ0 : conj μ ≠ 0 := by
    intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc
  have hq : conj μ * c ≠ 0 := mul_ne_zero hμ0 hc
  have hcn : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hre1 : (μ * conj c + conj μ * c).re = 2 * (conj μ * c).re := by
    have : μ * conj c = conj (conj μ * c) := by simp [map_mul]
    rw [this, Complex.add_re, Complex.conj_re]; ring
  have hnq : Complex.normSq (conj μ * c) = ‖c‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj]
    have : ‖μ‖ = 1 := by
      have h1 : Complex.normSq μ = 1 := by
        have := congrArg Complex.re hμc
        rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg μ]
    rw [this, one_mul]
  rcases hd with hd | h4
  · subst hd
    simp only [map_zero, mul_zero, zero_div, zero_mul, add_zero, sub_zero, norm_zero]
    rw [hρ]
    have e : (2 * ((‖w‖ ^ 2 : ℝ) : ℂ) * ((μ * conj c + conj μ * c) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)) =
        ((2 * ‖w‖ ^ 6 : ℝ) : ℂ) * (μ * conj c + conj μ * c) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, hre1]
    ring
  · have hμ3 : μ ^ 3 = conj μ := by
      calc μ ^ 3 = μ ^ 3 * (μ * conj μ) := by rw [hμc, mul_one]
        _ = μ ^ 4 * conj μ := by ring
        _ = conj μ := by rw [h4, one_mul]
    set γ := conj (conj μ * d) / (conj μ * c) with hγ
    have h1 : γ * (conj μ * c) = μ * conj d := by
      rw [hγ, div_mul_cancel₀ _ hq]; simp [map_mul]
    have h2 : γ * (conj μ * d) = ((‖d‖ ^ 2 : ℝ) : ℂ) / (conj μ * c) := by
      rw [hγ, div_mul_eq_mul_div, mul_comm (conj (conj μ * d)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj]
      congr 2
      have : ‖μ‖ = 1 := by
        have h1 : Complex.normSq μ = 1 := by
          have := congrArg Complex.re hμc
          rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
        rw [Complex.normSq_eq_norm_sq] at h1
        nlinarith [norm_nonneg μ]
      rw [this, one_mul]
    set r := ‖w‖ ^ 2 with hr
    have key : 2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 +
        μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) - γ *
          (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3)) =
        ((2 * r ^ 3 : ℝ) : ℂ) * (μ * conj c + conj μ * c) +
          ((2 * r : ℝ) : ℂ) * (conj μ * d * conj w ^ 4 - μ * conj d * w ^ 4) -
          ((4 * r ^ 3 : ℝ) : ℂ) * (γ * (conj μ * d)) := by
      rw [hρ, hμ3, ← h1]; push_cast; ring
    rw [key, h2]
    have hre2 : (conj μ * d * conj w ^ 4 - μ * conj d * w ^ 4).re = 0 := by
      have : μ * conj d * w ^ 4 = conj (conj μ * d * conj w ^ 4) := by simp [map_mul, map_pow]
      rw [this, Complex.sub_re, Complex.conj_re, sub_self]
    have hre3 : (((‖d‖ ^ 2 : ℝ) : ℂ) / (conj μ * c)).re =
        ‖d‖ ^ 2 * (conj μ * c).re / ‖c‖ ^ 2 := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hnq]; ring
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hre1, hre2, hre3, hr]
    field_simp
    ring

/-- **The principal part of the Chetaev function `Re(conj(μ̄d) w⁴)`.** For `μ⁴ = 1`:
`Re(conj(μ̄d) · 4μ³(c ρ w⁴ + d ρ³)) ≥ 4 |w|⁶ |d| (|d| − |c|)`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_chetaev (μ c d w : ℂ)
    (hμc : μ * conj μ = 1) (h4 : μ ^ 4 = 1) :
    4 * ‖w‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) ≤
      (conj (conj μ * d) * (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3))).re := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμ3 : μ ^ 3 = conj μ := by
    calc μ ^ 3 = μ ^ 3 * (μ * conj μ) := by rw [hμc, mul_one]
      _ = μ ^ 4 * conj μ := by ring
      _ = conj μ := by rw [h4, one_mul]
  have hμn : ‖μ‖ = 1 := by
    have h1 : Complex.normSq μ = 1 := by
      have := congrArg Complex.re hμc
      rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg μ]
  have e : conj (conj μ * d) * (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3)) =
      ((4 * ‖w‖ ^ 2 : ℝ) : ℂ) * (conj (conj μ * d) * (conj μ * c) * w ^ 4) +
        ((4 * (‖w‖ ^ 2) ^ 3 : ℝ) : ℂ) * (conj (conj μ * d) * (conj μ * d)) := by
    rw [hρ, hμ3]; push_cast; ring
  have h2 : conj (conj μ * d) * (conj μ * d) = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hμn,
      one_mul]
  rw [e, h2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hb : -(‖d‖ * ‖c‖ * ‖w‖ ^ 4) ≤ (conj (conj μ * d) * (conj μ * c) * w ^ 4).re := by
    have := Complex.abs_re_le_norm (conj (conj μ * d) * (conj μ * c) * w ^ 4)
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hμn,
      norm_pow] at this
    have := (abs_le.mp this).1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 4 * ‖w‖ ^ 2)]

/-- **The quartic increment of `|w|⁴`.** With `ρ = w w̄` and
`X = (μc̄ + μ̄c) ρ² + μ d̄ w⁴ + μ̄ d w̄⁴`: `Re(2ρX) = 4|w|⁶ Re(μ̄c) + 4|w|² Re(conj(μ̄d) w⁴)`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_rhoX (μ c d w : ℂ) :
    (2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 + μ * conj d * w ^ 4 +
      conj μ * d * conj w ^ 4)).re =
      4 * ‖w‖ ^ 6 * (conj μ * c).re + 4 * ‖w‖ ^ 2 * (conj (conj μ * d) * w ^ 4).re := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre1 : (μ * conj c + conj μ * c).re = 2 * (conj μ * c).re := by
    have : μ * conj c = conj (conj μ * c) := by simp [map_mul]
    rw [this, Complex.add_re, Complex.conj_re]; ring
  have hre2 : (μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4).re =
      2 * (conj (conj μ * d) * w ^ 4).re := by
    have h1 : μ * conj d * w ^ 4 = conj (conj μ * d) * w ^ 4 := by simp [map_mul]
    have h2 : conj μ * d * conj w ^ 4 = conj (conj (conj μ * d) * w ^ 4) := by
      simp [map_mul, map_pow]
    rw [h1, h2, Complex.add_re, Complex.conj_re]; ring
  have e : 2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 +
      μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) =
      ((2 * (‖w‖ ^ 2) ^ 3 : ℝ) : ℂ) * (μ * conj c + conj μ * c) +
        ((2 * ‖w‖ ^ 2 : ℝ) : ℂ) * (μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) := by
    rw [hρ]; push_cast; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre1, hre2]
  ring

/-- `b ≤ a − (κ/2) a²` from `b² ≤ a² − κ a³` (`a, b ≥ 0`, `κ a ≤ 2`). -/
@[tmio T, powerlib_foundation] private theorem sr_sqrt_step {a b κ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hκa : κ * a ≤ 2) (h : b ^ 2 ≤ a ^ 2 - κ * a ^ 3) :
    b ≤ a - κ / 2 * a ^ 2 := by
  have h0 : 0 ≤ a - κ / 2 * a ^ 2 := by nlinarith
  have h1 : b ^ 2 ≤ (a - κ / 2 * a ^ 2) ^ 2 := by nlinarith [sq_nonneg (κ * a ^ 2)]
  exact (pow_le_pow_iff_left₀ hb h0 two_ne_zero).mp h1

set_option maxHeartbeats 4000000 in
/-- **The verdicts of the resonant cubic normal form.** Let `U(x) = cplx x + O(‖x‖²)` be a
coordinate in which the planar map `F` reads `U(F x) = μ U + c U² Ū + d Ū³ + O(‖x‖⁴)`
(`|μ| = 1`, `d = 0` or `μ⁴ = 1`). Then `|d| < |c|` and `Re(μ̄c) < 0` give local asymptotic
stability with the two-sided rate `‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²`,
`‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)`, `|d| < |c|` and `Re(μ̄c) > 0` instability, and `|c| < |d|`
instability. -/
@[tmio T, powerlib_foundation] private theorem cubic_core {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d : ℂ} (hμc : μ * conj μ = 1) (hd : d = 0 ∨ μ ^ 4 = 1)
    (hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - (μ * U x + c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3))
      =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hFx : (fun x => cplx (F x)) =O[𝓝 0] fun x => ‖x‖) :
    (‖d‖ < ‖c‖ → (conj μ * c).re < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
          ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (‖d‖ < ‖c‖ → 0 < (conj μ * c).re → Unstable F 0) ∧
      (‖c‖ < ‖d‖ → Unstable F 0) ∧
      (0 < (conj μ * c).re → ‖c‖ ≤ ‖d‖ → Unstable F 0) := by
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hpow : ∀ i j : ℕ, i ≤ j → (fun x => N x ^ j) =O[𝓝 0] fun x => N x ^ i :=
    fun i j hij => sr_pow_le hN1 hij
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  have hUO : U =O[𝓝 0] N :=
    ((hUx.trans (hp1 2 (by norm_num))).add hcx).congr_left fun x => sub_add_cancel _ _
  have hUxo : (fun x => U x - cplx x) =o[𝓝 0] N :=
    hUx.trans_isLittleO ((Dynamics.isLittleO_pow_of_tendsto hN0
      (by norm_num : 1 < 2)).congr_right fun x => pow_one _)
  have hcomp : ∀ᶠ x in 𝓝 (0 : ℝ²), N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x := by
    filter_upwards [hUxo.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simp only [hN, Real.norm_eq_abs, abs_norm] at hx ⊢
    have h1 := norm_sub_norm_le (U x) (cplx x)
    have h2 := norm_sub_norm_le (cplx x) (U x)
    rw [norm_cplx] at h1 h2
    rw [norm_sub_rev] at h2
    constructor <;> linarith [norm_nonneg x]
  -- the normal form and its powers
  set e : ℝ² → ℂ := fun x => c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3 with he
  have heO : e =O[𝓝 0] fun x => N x ^ 3 :=
    (isBigO_monomial_conj hUO 2 1 c).add (isBigO_monomial_conj hUO 0 3 d) |>.congr_left fun x => by
      simp only [he]; ring
  set sf : ℝ² → ℂ := fun x => μ * U x + e x with hsf
  have hsO : sf =O[𝓝 0] N := (hUO.const_mul_left μ).add (heO.trans (hp1 3 (by norm_num)))
  have hD' : (fun x => U (F x) - sf x) =O[𝓝 0] fun x => N x ^ 4 :=
    hD.congr_left fun x => by simp only [hsf, he]; ring
  have hUF : (fun x => U (F x)) =O[𝓝 0] N :=
    ((hD'.trans (hp1 4 (by norm_num))).add hsO).congr_left fun x => sub_add_cancel _ _
  have hD'b : (fun x => conj (U (F x)) - conj (sf x)) =O[𝓝 0] fun x => N x ^ 4 :=
    (isBigO_conj hD').congr_left fun x => by rw [map_sub]
  set ρ : ℝ² → ℂ := fun x => U x * conj (U x) with hρ
  set ρ' : ℝ² → ℂ := fun x => U (F x) * conj (U (F x)) with hρ'
  set X : ℝ² → ℂ := fun x => (μ * conj c + conj μ * c) * ρ x ^ 2 + μ * conj d * U x ^ 4 +
    conj μ * d * conj (U x) ^ 4 with hX
  have hρO : ρ =O[𝓝 0] fun x => N x ^ 2 :=
    (isBigO_monomial_conj hUO 1 1 1).congr_left fun x => by simp only [hρ]; ring
  have hXO : X =O[𝓝 0] fun x => N x ^ 4 := by
    have a1 := (hρO.pow 2).const_mul_left (μ * conj c + conj μ * c)
    refine ((a1.congr_right fun x => by ring).add (isBigO_monomial_conj hUO 4 0 (μ * conj d))).add
      (isBigO_monomial_conj hUO 0 4 (conj μ * d)) |>.congr_left fun x => ?_
    simp only [hX]; ring
  -- `|w'|² = |w|² + X + O(‖x‖⁵)`
  have E2 : (fun x => ρ' x - sf x * conj (sf x)) =O[𝓝 0] fun x => N x ^ 5 :=
    (isBigO_mul_sub_mul (isBigO_conj hUF) hsO hD' hD'b).congr_right fun x => by ring
  have E3 : (fun x => sf x * conj (sf x) - (ρ x + X x)) =O[𝓝 0] fun x => N x ^ 6 := by
    have := (heO.mul (isBigO_conj heO)).congr_right (fun x => by ring :
      ∀ x, N x ^ 3 * N x ^ 3 = N x ^ 6)
    refine this.congr_left fun x => ?_
    simp only [hsf, he, hρ, hX, map_add, map_mul, map_pow, Complex.conj_conj]
    linear_combination (-(U x * conj (U x))) * hμc
  have Eρ : (fun x => ρ' x - (ρ x + X x)) =O[𝓝 0] fun x => N x ^ 5 :=
    (E2.add (E3.trans (hpow 5 6 (by norm_num)))).congr_left fun x => by ring
  have hρ'O : ρ' =O[𝓝 0] fun x => N x ^ 2 :=
    ((Eρ.trans (hpow 2 5 (by norm_num))).add (hρO.add (hXO.trans (hpow 2 4 (by norm_num)))))
      |>.congr_left fun x => by ring
  have hρXO : (fun x => ρ x + X x) =O[𝓝 0] fun x => N x ^ 2 :=
    hρO.add (hXO.trans (hpow 2 4 (by norm_num)))
  have E4 : (fun x => ρ' x ^ 2 - (ρ x ^ 2 + 2 * ρ x * X x)) =O[𝓝 0] fun x => N x ^ 7 := by
    have a1 := (isBigO_mul_sub_mul hρ'O hρXO Eρ Eρ).congr_right (fun x => by ring :
      ∀ x, N x ^ 5 * N x ^ 2 = N x ^ 7)
    have a2 := ((hXO.mul hXO).trans ((hpow 7 8 (by norm_num)).congr_left fun x => by ring))
    refine (a1.add a2).congr_left fun x => ?_
    ring
  -- `w'⁴ = w⁴ + 4μ³(c ρ w⁴ + d ρ³) + O(‖x‖⁷)` when `μ⁴ = 1`
  have E5 : μ ^ 4 = 1 → (fun x => U (F x) ^ 4 - (U x ^ 4 + 4 * μ ^ 3 *
      (c * ρ x * U x ^ 4 + d * ρ x ^ 3))) =O[𝓝 0] fun x => N x ^ 7 := by
    intro h4
    have hsq : (fun x => U (F x) * U (F x) - sf x * sf x) =O[𝓝 0] fun x => N x ^ 4 * N x :=
      isBigO_mul_sub_mul hUF hsO hD' hD'
    have hUF2 : (fun x => U (F x) * U (F x)) =O[𝓝 0] fun x => N x ^ 2 :=
      (hUF.mul hUF).congr_right fun x => by ring
    have hs2 : (fun x => sf x * sf x) =O[𝓝 0] fun x => N x ^ 2 :=
      (hsO.mul hsO).congr_right fun x => by ring
    have hsq' : (fun x => U (F x) * U (F x) - sf x * sf x) =O[𝓝 0] fun x => N x ^ 5 :=
      hsq.congr_right fun x => by ring
    have a1 := (isBigO_mul_sub_mul hUF2 hs2 hsq' hsq').congr_right (fun x => by ring :
      ∀ x, N x ^ 5 * N x ^ 2 = N x ^ 7)
    have hμwO : (fun x => μ * U x) =O[𝓝 0] N := hUO.const_mul_left μ
    have b1 := (((hμwO.pow 2).mul (heO.pow 2)).const_mul_left 6).trans
      ((hpow 7 8 (by norm_num)).congr_left fun x => by ring)
    have b2 := ((hμwO.mul (heO.pow 3)).const_mul_left 4).trans
      ((hpow 7 10 (by norm_num)).congr_left fun x => by ring)
    have b3 := (heO.pow 4).trans ((hpow 7 12 (by norm_num)).congr_left fun x => by ring)
    refine (((a1.add b1).add b2).add b3).congr_left fun x => ?_
    simp only [hsf, he, hρ]
    linear_combination (-(U x ^ 4)) * h4
  -- the real parts
  have hρre : ∀ x, ρ x = ((‖U x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [hρ]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hρ're : ∀ x, ρ' x = ((‖U (F x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [hρ']; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreO : ∀ {f : ℝ² → ℂ} {k : ℕ}, f =O[𝓝 0] (fun x => N x ^ k) →
      (fun x => (f x).re) =O[𝓝 0] fun x => N x ^ k := fun hf =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)).trans hf
  have hμn : ‖μ‖ = 1 := by
    have h1 : Complex.normSq μ = 1 := by
      have := congrArg Complex.re hμc
      rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg μ]
  have hFn : ∃ C₃ : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ²), ‖F x‖ ≤ C₃ * ‖x‖ := by
    obtain ⟨C₃, hC₃⟩ := hFx.bound
    exact ⟨C₃, hC₃.mono fun x hx => by simpa [hN, norm_cplx] using hx⟩
  obtain ⟨C₃, hC₃⟩ := hFn
  have h67 : (fun x => N x ^ 7) =o[𝓝 0] fun x => N x ^ 6 :=
    Dynamics.isLittleO_pow_of_tendsto hN0 (by norm_num : 6 < 7)
  -- the quartic Lyapunov function
  set γ := conj (conj μ * d) / (conj μ * c) with hγ
  set V₄ : ℝ² → ℝ := fun x => ‖U x‖ ^ 4 - (γ * U x ^ 4).re with hV₄
  set ℓ := (conj μ * c).re with hℓ
  set κ := 4 * ℓ * (1 - ‖d‖ ^ 2 / ‖c‖ ^ 2) with hκ
  have hγterm : (fun x => (γ * (U (F x) ^ 4 - (U x ^ 4 + 4 * μ ^ 3 *
      (c * ρ x * U x ^ 4 + d * ρ x ^ 3)))).re) =O[𝓝 0] fun x => N x ^ 7 := by
    rcases hd with hd0 | h4
    · have : γ = 0 := by rw [hγ, hd0, mul_zero, map_zero, zero_div]
      simp only [this, zero_mul, Complex.zero_re]
      exact isBigO_zero _ _
    · exact hreO ((E5 h4).const_mul_left γ)
  have hΔ : ‖d‖ < ‖c‖ → (fun x => V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6) =O[𝓝 0]
      fun x => N x ^ 7 := by
    intro hdc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg d) hdc)
    refine ((hreO E4).sub hγterm).congr_left fun x => ?_
    have hp := sr_quartic_principal μ c d (U x) hμc hc0 hd
    have h1 : (ρ' x ^ 2).re = ‖U (F x)‖ ^ 4 := by
      rw [hρ're x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    have h2 : (ρ x ^ 2).re = ‖U x‖ ^ 4 := by
      rw [hρre x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    have h3 : (2 * ρ x * X x - γ * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re =
        κ * ‖U x‖ ^ 6 := by
      simp only [hρ, hX]; rw [hp, hκ]; ring
    simp only [hV₄, Complex.sub_re, Complex.add_re, mul_sub, mul_add] at h3 ⊢
    linarith [h1, h2, h3]
  have hVlow : ∀ x, (1 - ‖γ‖) * ‖U x‖ ^ 4 ≤ V₄ x := fun x => by
    have := Complex.abs_re_le_norm (γ * U x ^ 4)
    rw [norm_mul, norm_pow] at this
    simp only [hV₄]
    nlinarith [(abs_le.mp this).2]
  have hVup : ∀ x, V₄ x ≤ (1 + ‖γ‖) * ‖U x‖ ^ 4 := fun x => by
    have := Complex.abs_re_le_norm (γ * U x ^ 4)
    rw [norm_mul, norm_pow] at this
    simp only [hV₄]
    nlinarith [(abs_le.mp this).1]
  have hγn : 0 < ‖c‖ → ‖γ‖ = ‖d‖ / ‖c‖ := fun _ => by
    rw [hγ, norm_div, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hμn, one_mul,
      one_mul]
  refine ⟨fun hdc hl => ?_, fun hdc hl => ?_, fun hcd => ?_, fun hl hcd => ?_⟩
  · -- stable: `√V₄` decreases like `−c (√V₄)²`
    have hcpos : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg d) hdc
    have hγ1 : ‖γ‖ < 1 := by rw [hγn hcpos, div_lt_one hcpos]; exact hdc
    have hq : 0 < 1 - ‖d‖ ^ 2 / ‖c‖ ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hdc (norm_nonneg _) two_ne_zero
    have hκ0 : κ < 0 := by rw [hκ]; nlinarith
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6‖ ≤ (-κ / 128) * ‖N x ^ 6‖ ∧ ‖F x‖ ≤ C₃ * ‖x‖ :=
      hcomp.and ((((hΔ hdc).trans_isLittleO h67).def (by linarith)).and hC₃)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set σ := Real.sqrt (16 * (1 + ‖γ‖)) with hσ
    have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    set κ' := (-κ / 128) / σ ^ 3 with hκ'
    have hκ'0 : 0 < κ' := div_pos (by linarith) (pow_pos hσ0 3)
    have hV0 : ∀ z, 0 ≤ V₄ z := fun z => le_trans (by
      have : 0 ≤ 1 - ‖γ‖ := by linarith
      positivity) (hVlow z)
    have hpt : ∀ y : ℝ², ‖y‖ < r → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V₄ (F y) ≤ V₄ y - (-κ / 128) * ‖y‖ ^ 6 ∧ ‖F y‖ ≤ C₃ * ‖y‖ ∧
        V₄ y - 65 * (-κ) * ‖y‖ ^ 6 ≤ V₄ (F y) := by
      intro y hy
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball (show dist y 0 < r by rwa [dist_zero_right])
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, h4, ?_⟩
      · have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
          have := pow_le_pow_left₀ (by positivity) h1 6
          calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
            _ ≤ ‖U y‖ ^ 6 := this
        have := (abs_le.mp h3).2
        nlinarith [mul_le_mul_of_nonneg_left hU6 (by linarith : (0 : ℝ) ≤ -κ)]
      · have hU6 : ‖U y‖ ^ 6 ≤ 64 * ‖y‖ ^ 6 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 6
          calc ‖U y‖ ^ 6 ≤ (2 * ‖y‖) ^ 6 := this
            _ = 64 * ‖y‖ ^ 6 := by ring
        have := (abs_le.mp h3).1
        nlinarith [mul_le_mul_of_nonneg_left hU6 (by linarith : (0 : ℝ) ≤ -κ),
          pow_nonneg (norm_nonneg y) 6]
    have hlowV : ∀ y : ℝ², ‖y‖ < r →
        Real.sqrt ((1 - ‖γ‖) / 16) * ‖y‖ ^ 2 ≤ Real.sqrt (V₄ y) := by
      intro y hy
      obtain ⟨⟨h1, -⟩, -, -⟩ := hpt y hy
      rw [Real.le_sqrt (by positivity) (hV0 y), mul_pow, Real.sq_sqrt (by linarith)]
      have hU4 : ‖y‖ ^ 4 / 16 ≤ ‖U y‖ ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) h1 4
        calc ‖y‖ ^ 4 / 16 = (‖y‖ / 2) ^ 4 := by ring
          _ ≤ ‖U y‖ ^ 4 := this
      have := hVlow y
      nlinarith [mul_le_mul_of_nonneg_left hU4 (by linarith : (0 : ℝ) ≤ 1 - ‖γ‖)]
    have hupV : ∀ y : ℝ², ‖y‖ < r → Real.sqrt (V₄ y) ≤ σ * ‖y‖ ^ 2 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, hσ, Real.sq_sqrt (by positivity)]
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have := hVup y
      nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + ‖γ‖),
        (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2)]
    have hdecV : ∀ y : ℝ², ‖y‖ < r →
        Real.sqrt (V₄ (F y)) ≤ Real.sqrt (V₄ y) - κ' / 2 * Real.sqrt (V₄ y) ^ 2 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, h3, -⟩ := hpt y hy
      set a := Real.sqrt (V₄ y) with ha
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = V₄ y := Real.sq_sqrt (hV0 y)
      have hb2 : Real.sqrt (V₄ (F y)) ^ 2 = V₄ (F y) := Real.sq_sqrt (hV0 (F y))
      have haσ : a ≤ σ * ‖y‖ ^ 2 := by
        rw [ha, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, hσ, Real.sq_sqrt (by positivity)]
        have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 4
          calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
            _ = 16 * ‖y‖ ^ 4 := by ring
        have := hVup y
        nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + ‖γ‖),
          (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2)]
      have ha3 : κ' * a ^ 3 ≤ (-κ / 128) * ‖y‖ ^ 6 := by
        have h1 : a ^ 3 ≤ σ ^ 3 * ‖y‖ ^ 6 := by
          have := pow_le_pow_left₀ ha0 haσ 3
          calc a ^ 3 ≤ (σ * ‖y‖ ^ 2) ^ 3 := this
            _ = σ ^ 3 * ‖y‖ ^ 6 := by ring
        rw [hκ']
        calc (-κ / 128) / σ ^ 3 * a ^ 3 ≤ (-κ / 128) / σ ^ 3 * (σ ^ 3 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (-κ / 128) * ‖y‖ ^ 6 := by field_simp
      have hstep : Real.sqrt (V₄ (F y)) ^ 2 ≤ a ^ 2 - κ' * a ^ 3 := by
        rw [hb2, ha2]; linarith
      have hκa : κ' * a ≤ 2 := by
        have h0 : 0 ≤ a ^ 2 - κ' * a ^ 3 := le_trans (sq_nonneg _) hstep
        by_contra hcon
        push Not at hcon
        have : 2 * a ^ 2 < κ' * a ^ 3 := by
          have hapos : 0 < a := by
            rcases ha0.lt_or_eq with h | h
            · exact h
            · rw [← h, mul_zero] at hcon; linarith
          nlinarith [pow_pos hapos 2]
        nlinarith [sq_nonneg a]
      exact sr_sqrt_step ha0 (Real.sqrt_nonneg _) hκa hstep
    have ha₀0 : 0 < Real.sqrt ((1 - ‖γ‖) / 16) := Real.sqrt_pos.mpr (by linarith)
    have hLAS : LocalAsymptoticStable F 0 := localAsymptoticStable_of_sq_lyapunov
      (V := fun x => Real.sqrt (V₄ x)) (r := r) (a := Real.sqrt ((1 - ‖γ‖) / 16)) (b := σ)
      (c := κ' / 2) (L := C₃) hr ha₀0 (by positivity) hlowV hupV (fun y hy => (hpt y hy).2.2.1)
      hdecV
    -- the lower step of `√V₄`: `√V₄(F z) ≥ √V₄(z) − D V₄(z)`
    set a₀ := Real.sqrt ((1 - ‖γ‖) / 16) with ha₀
    set D := 65 * (-κ) / a₀ ^ 3 with hD
    have hD0 : 0 ≤ D := div_nonneg (by linarith) (by positivity)
    have hincV : ∀ z : ℝ², ‖z‖ < r →
        Real.sqrt (V₄ z) - D * Real.sqrt (V₄ z) ^ 2 ≤ Real.sqrt (V₄ (F z)) := by
      intro z hz
      obtain ⟨-, -, -, h5⟩ := hpt z hz
      have hv0 : 0 ≤ Real.sqrt (V₄ z) := Real.sqrt_nonneg _
      have hv2 : Real.sqrt (V₄ z) ^ 2 = V₄ z := Real.sq_sqrt (hV0 z)
      have hz6 : 65 * (-κ) * ‖z‖ ^ 6 ≤ D * Real.sqrt (V₄ z) ^ 3 := by
        have h3 : (a₀ * ‖z‖ ^ 2) ^ 3 ≤ Real.sqrt (V₄ z) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (hlowV z hz) 3
        rw [hD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have e : (a₀ * ‖z‖ ^ 2) ^ 3 = a₀ ^ 3 * ‖z‖ ^ 6 := by ring
        rw [e] at h3
        nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 65 * (-κ))]
      have hF2 : Real.sqrt (V₄ z) ^ 2 - D * Real.sqrt (V₄ z) ^ 3 ≤ V₄ (F z) := by
        rw [hv2]; linarith
      rcases le_or_gt (Real.sqrt (V₄ z) - D * Real.sqrt (V₄ z) ^ 2) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · rw [Real.le_sqrt hpos.le (hV0 (F z))]
        have hDv : D * Real.sqrt (V₄ z) ≤ 1 := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon.le hv0]
        have h6 : 0 ≤ D * Real.sqrt (V₄ z) ^ 3 * (1 - D * Real.sqrt (V₄ z)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [h6]
    obtain ⟨δ, hδ, hrate⟩ := AlgebraicRate.norm_rate_of_lyapunov_pow (m := 1) hr hLAS.1 ha₀0
      (by positivity : (0 : ℝ) ≤ κ' / 2) hlowV hupV (fun y hy => by simpa using hdecV y hy)
    refine ⟨hLAS, min (min δ 1) (1 / (2 * (D * σ + 1))), by positivity, κ' / 2 * a₀,
      by positivity, σ / a₀ + 2 * D * σ + 1, by positivity, fun y hy k => ?_⟩
    have hyδ : ‖y‖ < δ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
    have hy1 : ‖y‖ ≤ 1 := hy.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hyD : ‖y‖ ≤ 1 / (2 * (D * σ + 1)) := hy.le.trans (min_le_right _ _)
    obtain ⟨hU, hL⟩ := hrate y hyδ k
    have hsm : ((1 : ℕ) : ℝ) * D * (σ * ‖y‖ ^ 2) ^ 1 ≤ 1 / 2 := by
      have h1 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
      have h2 : D * σ * ‖y‖ ≤ 1 / 2 := by
        rw [le_div_iff₀ (by positivity)] at hyD
        nlinarith [norm_nonneg y, mul_nonneg hD0 hσ0.le]
      have h3 : D * σ * ‖y‖ ^ 2 ≤ D * σ * ‖y‖ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0 hσ0.le)
      simp only [Nat.cast_one, one_mul, pow_one]
      linarith [show D * (σ * ‖y‖ ^ 2) = D * σ * ‖y‖ ^ 2 by ring]
    have hL' := hL D hD0 le_rfl (fun z hz => by simpa using hincV z hz) hsm
    simp only [pow_one, Nat.cast_one, one_mul, mul_one] at hU hL'
    have hx0 : 0 ≤ ‖F^[k] y‖ ^ 2 := by positivity
    have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hB1 : σ / a₀ ≤ σ / a₀ + 2 * D * σ + 1 := by nlinarith [mul_nonneg hD0 hσ0.le]
    have hσa : 0 ≤ σ / a₀ := by positivity
    constructor
    · have h1 : ‖F^[k] y‖ ^ 2 * (1 + κ' / 2 * a₀ * k * ‖y‖ ^ 2) ≤ σ / a₀ * ‖y‖ ^ 2 := by
        rw [show σ / a₀ * ‖y‖ ^ 2 = σ * ‖y‖ ^ 2 / a₀ by ring, le_div_iff₀ ha₀0]
        nlinarith [hU]
      nlinarith [mul_le_mul_of_nonneg_right hB1 hy0]
    · have h1 : ‖y‖ ^ 2 ≤ σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) := by
        rw [show σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) =
          σ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) / a₀ by ring,
          le_div_iff₀ ha₀0]
        nlinarith [hL']
      have h2 : 1 + 2 * D * σ * k * ‖y‖ ^ 2 ≤ 1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2 := by
        have : 2 * D * σ ≤ σ / a₀ + 2 * D * σ + 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hk0 hy0)]
      have h3 : σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) ≤
          (σ / a₀ + 2 * D * σ + 1) * ‖F^[k] y‖ ^ 2 *
            (1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2) := by
        have hp : 0 ≤ ‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2) := by positivity
        calc σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2))
            ≤ (σ / a₀ + 2 * D * σ + 1) * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hB1 hp
          _ ≤ (σ / a₀ + 2 * D * σ + 1) * (‖F^[k] y‖ ^ 2 *
              (1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2)) := by gcongr
          _ = _ := by ring
      linarith
  · -- unstable: `V₄` grows like `+c V₄²`
    have hcpos : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg d) hdc
    have hγ1 : ‖γ‖ < 1 := by rw [hγn hcpos, div_lt_one hcpos]; exact hdc
    have hq : 0 < 1 - ‖d‖ ^ 2 / ‖c‖ ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hdc (norm_nonneg _) two_ne_zero
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6‖ ≤ (κ / 128) * ‖N x ^ 6‖ :=
      hcomp.and (((hΔ hdc).trans_isLittleO h67).def (by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V₄ y + (κ / 128) * ‖y‖ ^ 6 ≤ V₄ (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have := (abs_le.mp h3).1
      nlinarith [mul_le_mul_of_nonneg_left hU6 hκ0.le]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V₄ y| ≤ 16 * (1 + ‖γ‖) * ‖y‖ ^ 4 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have h1 := hVup y
      have h2' := hVlow y
      have : 0 ≤ 1 - ‖γ‖ := by linarith
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity :
        (0 : ℝ) ≤ 1 + ‖γ‖), (by positivity : (0 : ℝ) ≤ (1 - ‖γ‖) * ‖U y‖ ^ 4)]
    refine unstable_of_add_pow_le (V := V₄) (B := 16 * (1 + ‖γ‖))
      (c := κ / (128 * (256 * (1 + ‖γ‖) ^ 2))) (m := 2) hr'0 (by positivity)
      (fun y hy => ?_) (fun y hy _ => ?_) (fun δ hδ => ?_)
    · obtain ⟨-, -, h3⟩ := hpt y hy
      have := hVb y hy
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V₄ y ≤ |V₄ y| := le_abs_self _
        _ ≤ 16 * (1 + ‖γ‖) * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * (1 + ‖γ‖) * 1 := by gcongr
        _ = 16 * (1 + ‖γ‖) := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy
      have hV2 : V₄ y ^ 2 ≤ 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V₄ y ^ 2 = |V₄ y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * (1 + ‖γ‖) * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * V₄ y ^ 2 ≤ (κ / 128) * ‖y‖ ^ 6 := by
        calc κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * V₄ y ^ 2 ≤
            κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * (256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
          _ = (κ / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · set t := min δ r' / 2 with ht
      have ht0 : 0 < t := by positivity
      have hnt : ‖EuclideanSpace.single (0 : Fin 2) t‖ = t := by simp [abs_of_pos ht0]
      refine ⟨EuclideanSpace.single 0 t, ?_, ?_⟩
      · rw [sub_zero, hnt]
        linarith [min_le_left δ r', half_lt_self (lt_min hδ hr'0)]
      · have hy : ‖EuclideanSpace.single (0 : Fin 2) t - 0‖ < r' := by
          rw [sub_zero, hnt]
          linarith [min_le_right δ r', half_lt_self (lt_min hδ hr'0)]
        obtain ⟨⟨h1, -⟩, -, -⟩ := hpt _ hy
        rw [hnt] at h1
        have hU : 0 < ‖U (EuclideanSpace.single 0 t)‖ := by linarith
        have := hVlow (EuclideanSpace.single 0 t)
        have : 0 < 1 - ‖γ‖ := by linarith
        have : 0 < (1 - ‖γ‖) * ‖U (EuclideanSpace.single 0 t)‖ ^ 4 := by positivity
        linarith
  · -- `|c| < |d|`: the Chetaev function `Re(conj(μ̄d) w⁴)`
    have hd0 : d ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) hcd)
    have h4 : μ ^ 4 = 1 := hd.resolve_left hd0
    set β := conj (conj μ * d) with hβ
    have hβn : ‖β‖ = ‖d‖ := by
      rw [hβ, Complex.norm_conj, norm_mul, Complex.norm_conj, hμn, one_mul]
    have hβ0 : β ≠ 0 := by rw [hβ, map_ne_zero]; exact mul_ne_zero (by
      intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc) hd0
    set V : ℝ² → ℝ := fun x => (β * U x ^ 4).re with hV
    set κ₃ := 4 * ‖d‖ * (‖d‖ - ‖c‖) with hκ₃
    have hκ₃0 : 0 < κ₃ := by
      have : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      rw [hκ₃]; have : 0 < ‖d‖ - ‖c‖ := by linarith
      positivity
    have hΔ3 : (fun x => V (F x) - V x - (β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 +
        d * ρ x ^ 3))).re) =O[𝓝 0] fun x => N x ^ 7 := by
      refine (hreO ((E5 h4).const_mul_left β)).congr_left fun x => ?_
      simp only [hV, ← Complex.sub_re, ← mul_sub]
      congr 2
      ring
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V (F x) - V x - (β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re‖ ≤
          (κ₃ / 128) * ‖N x ^ 6‖ :=
      hcomp.and ((hΔ3.trans_isLittleO h67).def (by positivity))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V y + (κ₃ / 128) * ‖y‖ ^ 6 ≤ V (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have hch := sr_quartic_chetaev μ c d (U y) hμc h4
      have hρy : ρ y = U y * conj (U y) := rfl
      have hκe : 4 * ‖U y‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) = κ₃ * ‖U y‖ ^ 6 := by rw [hκ₃]; ring
      rw [← hρy, ← hβ, hκe] at hch
      have := (abs_le.mp h3).1
      nlinarith [mul_le_mul_of_nonneg_left hU6 hκ₃0.le]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V y| ≤ 16 * ‖d‖ * ‖y‖ ^ 4 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      calc |V y| ≤ ‖β * U y ^ 4‖ := Complex.abs_re_le_norm _
        _ = ‖d‖ * ‖U y‖ ^ 4 := by rw [norm_mul, norm_pow, hβn]
        _ ≤ ‖d‖ * (16 * ‖y‖ ^ 4) := by gcongr
        _ = 16 * ‖d‖ * ‖y‖ ^ 4 := by ring
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    refine unstable_of_add_pow_le (V := V) (B := 16 * ‖d‖)
      (c := κ₃ / (128 * (256 * ‖d‖ ^ 2))) (m := 2) hr'0 (by positivity)
      (fun y hy => ?_) (fun y hy _ => ?_) ?_
    · obtain ⟨-, -, h3⟩ := hpt y hy
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V y ≤ |V y| := le_abs_self _
        _ ≤ 16 * ‖d‖ * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * ‖d‖ * 1 := by gcongr
        _ = 16 * ‖d‖ := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy
      have hV2 : V y ^ 2 ≤ 256 * ‖d‖ ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V y ^ 2 = |V y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * ‖d‖ * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * ‖d‖ ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * ‖d‖ ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : κ₃ / (128 * (256 * ‖d‖ ^ 2)) * V y ^ 2 ≤ (κ₃ / 128) * ‖y‖ ^ 6 := by
        calc κ₃ / (128 * (256 * ‖d‖ ^ 2)) * V y ^ 2 ≤
            κ₃ / (128 * (256 * ‖d‖ ^ 2)) * (256 * ‖d‖ ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
          _ = (κ₃ / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · obtain ⟨K₀, hK₀⟩ := hUx.bound
      refine sr_seed (U := U) (K₀ := K₀) ?_ hβ0 (by norm_num)
      filter_upwards [hK₀] with x hx
      simpa [hN] using hx
  · -- `0 < ℓ₁`, `|c| ≤ |d|`: the Chetaev function `Re(conj(μ̄d) w⁴) + (ℓ₁/2) |w|⁴`
    have hd0 : d ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcd
      have hc0 : c = 0 := norm_le_zero_iff.mp hcd
      have : ℓ = 0 := by rw [hℓ, hc0, mul_zero, Complex.zero_re]
      linarith
    have h4 : μ ^ 4 = 1 := hd.resolve_left hd0
    set β := conj (conj μ * d) with hβ
    have hβn : ‖β‖ = ‖d‖ := by
      rw [hβ, Complex.norm_conj, norm_mul, Complex.norm_conj, hμn, one_mul]
    have hβ0 : β ≠ 0 := by rw [hβ, map_ne_zero]; exact mul_ne_zero (by
      intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc) hd0
    set κ₂ := ℓ / 2 with hκ₂
    have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; linarith
    set V : ℝ² → ℝ := fun x => (β * U x ^ 4).re + κ₂ * ‖U x‖ ^ 4 with hV
    have hΔ4 : (fun x => V (F x) - V x - ((β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 +
        d * ρ x ^ 3))).re + κ₂ * (2 * ρ x * X x).re)) =O[𝓝 0] fun x => N x ^ 7 := by
      refine ((hreO ((E5 h4).const_mul_left β)).add
        ((hreO E4).const_mul_left κ₂)).congr_left fun x => ?_
      have h1 : (ρ' x ^ 2).re = ‖U (F x)‖ ^ 4 := by
        rw [hρ're x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
      have h2 : (ρ x ^ 2).re = ‖U x‖ ^ 4 := by
        rw [hρre x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
      simp only [hV, Complex.sub_re, Complex.add_re, mul_sub, mul_add, h1, h2]
      ring
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V (F x) - V x - ((β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re +
          κ₂ * (2 * ρ x * X x).re)‖ ≤ (ℓ ^ 2 / 128) * ‖N x ^ 6‖ :=
      hcomp.and ((hΔ4.trans_isLittleO h67).def (by positivity))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → 0 < V y → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V y + (ℓ ^ 2 / 128) * ‖y‖ ^ 6 ≤ V (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy hVy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have hch := sr_quartic_chetaev μ c d (U y) hμc h4
      have hρX := sr_quartic_rhoX μ c d (U y)
      have hρy : ρ y = U y * conj (U y) := rfl
      have hXy : X y = (μ * conj c + conj μ * c) * (U y * conj (U y)) ^ 2 +
          μ * conj d * U y ^ 4 + conj μ * d * conj (U y) ^ 4 := rfl
      rw [← hρy, ← hβ] at hch
      rw [← hρy, ← hXy, ← hβ, ← hℓ] at hρX
      have hVy' : -(κ₂ * ‖U y‖ ^ 4) < (β * U y ^ 4).re := by
        simp only [hV] at hVy; linarith
      have hd1 : 0 ≤ ‖d‖ - ‖c‖ := by linarith
      have hw2 : 0 ≤ ‖U y‖ ^ 2 := by positivity
      have key : ℓ ^ 2 * ‖U y‖ ^ 6 ≤ (β * (4 * μ ^ 3 * (c * ρ y * U y ^ 4 +
          d * ρ y ^ 3))).re + κ₂ * (2 * ρ y * X y).re := by
        have e1 : 0 ≤ 4 * ‖U y‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) := by positivity
        have e2 : κ₂ * (4 * ‖U y‖ ^ 2) * (-(κ₂ * ‖U y‖ ^ 4)) ≤
            κ₂ * (4 * ‖U y‖ ^ 2) * (β * U y ^ 4).re :=
          mul_le_mul_of_nonneg_left hVy'.le (by positivity)
        have e3 : ℓ ^ 2 * ‖U y‖ ^ 6 = 4 * κ₂ * ℓ * ‖U y‖ ^ 6 -
            κ₂ * (4 * ‖U y‖ ^ 2) * (κ₂ * ‖U y‖ ^ 4) := by rw [hκ₂]; ring
        rw [hρX]
        nlinarith [hch, e1, e2, e3]
      have := (abs_le.mp h3).1
      have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hU6 hl2]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V y| ≤ 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨-, h2⟩, -⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN] at h2
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have hre : |(β * U y ^ 4).re| ≤ ‖d‖ * ‖U y‖ ^ 4 := by
        calc |(β * U y ^ 4).re| ≤ ‖β * U y ^ 4‖ := Complex.abs_re_le_norm _
          _ = ‖d‖ * ‖U y‖ ^ 4 := by rw [norm_mul, norm_pow, hβn]
      calc |V y| ≤ |(β * U y ^ 4).re| + |κ₂ * ‖U y‖ ^ 4| := abs_add_le _ _
        _ ≤ ‖d‖ * ‖U y‖ ^ 4 + κ₂ * ‖U y‖ ^ 4 := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ κ₂ * ‖U y‖ ^ 4)]; linarith
        _ = (‖d‖ + κ₂) * ‖U y‖ ^ 4 := by ring
        _ ≤ (‖d‖ + κ₂) * (16 * ‖y‖ ^ 4) := by gcongr
        _ = 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := by ring
    refine unstable_of_add_pow_le (V := V) (B := 16 * (‖d‖ + κ₂))
      (c := (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2)) (m := 2) hr'0
      (div_pos (by positivity) (by positivity)) (fun y hy => ?_) (fun y hy hVy => ?_) ?_
    · have hy' := hy
      rw [sub_zero] at hy'
      have h3 : ‖y‖ ≤ 1 := (hy'.trans_le (min_le_right _ _)).le
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V y ≤ |V y| := le_abs_self _
        _ ≤ 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * (‖d‖ + κ₂) * 1 := by gcongr
        _ = 16 * (‖d‖ + κ₂) := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy hVy
      have hV2 : V y ^ 2 ≤ 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V y ^ 2 = |V y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * (‖d‖ + κ₂) * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * V y ^ 2 ≤ (ℓ ^ 2 / 128) * ‖y‖ ^ 6 := by
        calc (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * V y ^ 2 ≤
            (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * (256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (div_nonneg (by positivity) (by positivity))
          _ = (ℓ ^ 2 / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · obtain ⟨K₀, hK₀⟩ := hUx.bound
      intro δ hδ
      obtain ⟨y, hy, hpos⟩ := sr_seed (U := U) (K₀ := K₀) (by
        filter_upwards [hK₀] with x hx
        simpa [hN] using hx) hβ0 (k := 4) (by norm_num) δ hδ
      refine ⟨y, hy, ?_⟩
      simp only [hV]
      have : 0 ≤ κ₂ * ‖U y‖ ^ 4 := by positivity
      linarith

/-- The coefficients of the near-identity change solving the homological equations, the `ū³`
equation left with its residual `d` when it is resonant (`μ̄³ = μ`). -/
private def srCoeffs (μ : ℂ) (g : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 2, 0 => g 2 0 / (μ ^ 2 - μ)
  | 1, 1 => g 1 1 / (μ * conj μ - μ)
  | 0, 2 => g 0 2 / (conj μ ^ 2 - μ)
  | 3, 0 => (g 3 0 - 2 * μ * (g 2 0 / (μ ^ 2 - μ)) * g 2 0 -
      μ * (g 1 1 / (μ * conj μ - μ)) * conj (g 0 2)) / (μ ^ 3 - μ)
  | 1, 2 => (g 1 2 - 2 * μ * (g 2 0 / (μ ^ 2 - μ)) * g 0 2 -
      μ * (g 1 1 / (μ * conj μ - μ)) * conj (g 2 0) -
      conj μ * (g 1 1 / (μ * conj μ - μ)) * g 1 1 -
      2 * conj μ * (g 0 2 / (conj μ ^ 2 - μ)) * conj (g 1 1)) / (μ * conj μ ^ 2 - μ)
  | 0, 3 => r14Coeff μ g / (conj μ ^ 3 - μ)
  | _, _ => 0

set_option maxHeartbeats 1000000 in
/-- **The homological equations at the strong resonances.** For `μ μ̄ = 1`, `μ² ≠ 1` and
`g₀₂ = 0` if `μ³ = 1`, there are coefficients `h` and a residual `d` of `ū³` solving the
equations of `srnf_identity` with `c = nsCoeff μ g`; `d = r14Coeff μ g` if `μ⁴ = 1` and `d = 0`
otherwise. -/
@[tmio T, powerlib_foundation] private theorem exists_srnf (μ : ℂ) (g : ℕ → ℕ → ℂ)
    (hμ : μ * conj μ = 1) (h2 : μ ^ 2 ≠ 1) (h3 : μ ^ 3 = 1 → g 0 2 = 0) :
    ∃ (h : ℕ → ℕ → ℂ) (d : ℂ), h 2 0 * (μ ^ 2 - μ) = g 2 0 ∧
      h 1 1 * (μ * conj μ - μ) = g 1 1 ∧ h 0 2 * (conj μ ^ 2 - μ) = g 0 2 ∧
      h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2) ∧
      h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 - μ * h 1 1 * conj (g 2 0) -
        conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1) ∧
      h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
        2 * conj μ * h 0 2 * conj (g 2 0) - d ∧
      g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
        2 * conj μ * h 0 2 * conj (g 0 2) = nsCoeff μ g ∧
      (μ ^ 4 = 1 → d = r14Coeff μ g) ∧ (μ ^ 4 ≠ 1 → d = 0) := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hμ1 : μ - 1 ≠ 0 := fun h => h2 (by rw [sub_eq_zero.mp h, one_pow])
  have d20 : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 hμ1
  have d11 : μ * conj μ - μ ≠ 0 := by
    rw [hμ, show (1 : ℂ) - μ = -(μ - 1) by ring]; exact neg_ne_zero.mpr hμ1
  have d30 : μ ^ 3 - μ ≠ 0 := by
    rw [show μ ^ 3 - μ = μ * (μ ^ 2 - 1) by ring]
    exact mul_ne_zero hμ0 (sub_ne_zero.mpr h2)
  have d12 : μ * conj μ ^ 2 - μ ≠ 0 := by
    intro h
    have : μ ^ 2 * (μ * conj μ ^ 2 - μ) = μ * (1 - μ ^ 2) := by
      linear_combination (μ ^ 2 * conj μ + μ) * hμ
    rw [h, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact hμ0 h'
    · exact h2 (by linear_combination -h')
  have e02 : μ ^ 2 * (conj μ ^ 2 - μ) = 1 - μ ^ 3 := by
    linear_combination (μ * conj μ + 1) * hμ
  have e03 : μ ^ 3 * (conj μ ^ 3 - μ) = 1 - μ ^ 4 := by
    linear_combination (μ ^ 2 * conj μ ^ 2 + μ * conj μ + 1) * hμ
  have hb1 : conj μ - 1 ≠ 0 := fun h => d11 (by
    rw [show μ * conj μ - μ = μ * (conj μ - 1) by ring, h, mul_zero])
  have hb2 : conj μ ^ 2 - 1 ≠ 0 := fun h => d12 (by
    rw [show μ * conj μ ^ 2 - μ = μ * (conj μ ^ 2 - 1) by ring, h, mul_zero])
  set h := srCoeffs μ g with hh
  refine ⟨h, r14Coeff μ g - h 0 3 * (conj μ ^ 3 - μ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hh, srCoeffs]; field_simp
  · simp only [hh, srCoeffs]; field_simp
  · by_cases hd : conj μ ^ 2 - μ = 0
    · have hg : g 0 2 = 0 := h3 (by rw [hd, mul_zero] at e02; linear_combination e02)
      simp only [hh, srCoeffs, hd, hg, div_zero, zero_mul]
    · simp only [hh, srCoeffs]; field_simp
  · simp only [hh, srCoeffs]; field_simp
  · simp only [hh, srCoeffs]; field_simp
  · simp only [hh, srCoeffs, r14Coeff]; ring
  · by_cases hd : conj μ ^ 2 - μ = 0
    · have hg : g 0 2 = 0 := h3 (by rw [hd, mul_zero] at e02; linear_combination e02)
      have dd : μ - conj μ ^ 2 = 0 := by linear_combination -hd
      simp only [nsCoeff, hh, srCoeffs, hg, hd, dd, div_zero, mul_zero, map_zero,
        sub_zero, add_zero]
      have e11 : μ * conj μ - μ = -(μ - 1) := by rw [hμ]; ring
      rw [e11]
      field_simp
      linear_combination (0 : ℂ) * hμ
    · have dd : μ - conj μ ^ 2 ≠ 0 := fun h => hd (by linear_combination -h)
      simp only [nsCoeff, hh, srCoeffs]
      have e11 : μ * conj μ - μ = -(μ - 1) := by rw [hμ]; ring
      rw [e11]
      field_simp
      linear_combination (0 : ℂ) * hμ
  · intro h4
    have : conj μ ^ 3 - μ = 0 := by
      have := e03; rw [h4, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hμ0)
    rw [this, mul_zero, sub_zero]
  · intro h4
    have hne : conj μ ^ 3 - μ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e03; exact h4 (by linear_combination e03)
    simp only [hh, srCoeffs]
    field_simp
    ring

set_option maxHeartbeats 2000000 in
/-- **A planar map in the resonant normal form decides by `c` and `d`.** Under the expansion
`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖⁴` and the equations of `srnf_identity` (with `d = 0` or
`μ⁴ = 1`), the verdicts of `cubic_core` hold for `F`. -/
@[tmio T, powerlib_foundation] private theorem resonant_planar {F : ℝ² → ℝ²} {μ c d : ℂ}
    (hμ : ‖μ‖ = 1) {g h : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4)
    (hd : d = 0 ∨ μ ^ 4 = 1)
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) :
    (‖d‖ < ‖c‖ → (conj μ * c).re < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
          ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (‖d‖ < ‖c‖ → 0 < (conj μ * c).re → Unstable F 0) ∧
      (‖c‖ < ‖d‖ → Unstable F 0) ∧
      (0 < (conj μ * c).re → ‖c‖ ≤ ‖d‖ → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have key := srnf_residual E20 E11 E02 E30 E12 E03 Ec
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hcx0 : Tendsto cplx (𝓝 0) (𝓝 0) := hcx.trans_tendsto hN0
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (sr_pow_le hN1 hj).congr_right fun x => pow_one _
  have hab : (fun x : ℝ² => cplx (F x) - nsJet μ g (cplx x)) =O[𝓝 0] fun x => N x ^ 4 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) hρ] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [hN] using hF x hx
  have hJ : (fun x : ℝ² => nsJet μ g (cplx x)) =O[𝓝 0] N :=
    (((sr_jet μ g hcx hN1).trans (hp1 2 (by norm_num))).add (hcx.const_mul_left μ)).congr_left
      fun x => sub_add_cancel _ _
  have hFx : (fun x : ℝ² => cplx (F x)) =O[𝓝 0] N :=
    ((hab.trans (hp1 4 (by norm_num))).add hJ).congr_left fun x => sub_add_cancel _ _
  set U : ℝ² → ℂ := fun x => nfChange h (cplx x) with hU
  have hD : (fun x => U (F x) - (μ * U x + c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3))
      =O[𝓝 0] fun x => N x ^ 4 := by
    have h1 := isBigO_nfChange_sub h hFx hJ hN1 hab
    have h2 : (fun x => nfChange h (nsJet μ g (cplx x)) - (μ * nfChange h (cplx x) +
        c * nfChange h (cplx x) ^ 2 * conj (nfChange h (cplx x)) +
        d * conj (nfChange h (cplx x)) ^ 3)) =O[𝓝 0] fun x => N x ^ 4 :=
      (key.comp_tendsto hcx0).congr_right fun x => by simp [hN, norm_cplx]
    refine (h1.add h2).congr_left fun x => ?_
    simp only [hU]; ring
  have hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := isBigO_nfChange_sub_self h hcx hN1
  exact cubic_core hμc hd hUx hD hFx

/-- **The strong resonance `1:4` decided by the cubic normal form (Arnold).** Let `F : ℝ² → ℝ²`
have, in the complex coordinate `cplx`, the expansion
`F(z) = μ z + ∑_{2 ≤ j + k ≤ 3} g_{jk} zʲ z̄ᵏ + O(|z|⁴)` (`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤
K ‖x‖⁴` on `‖x‖ ≤ ρ`) with `μ = ±i` (`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`). A near-identity change
removes every quadratic and every nonresonant cubic term and leaves
`w ↦ μ w + c₁ w² w̄ + d w̄³ + O(|w|⁴)` with `c₁ = nsCoeff μ g` and `d = r14Coeff μ g` (`w̄³` is
resonant: `μ̄³ = μ`). With `ℓ₁ = Re(μ̄ c₁)`:
* `|d| < |c₁|` and `ℓ₁ < 0` ⇒ `0` is locally asymptotically stable (the quartic Lyapunov function
  `|w|⁴ − Re(γ w⁴)`, `γ = conj(μ̄d)/(μ̄c₁)`, `|γ| < 1`, decreases by
  `4|w|⁶ |ℓ₁| (1 − |d|²/|c₁|²) + O(|w|⁷)`), with the two-sided algebraic rate: for `‖y‖ < δ`
  and every `k`, `‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²` and `‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)`, so
  `‖Fᵏ y‖ ≍ k^{−1/2}` (`AlgebraicRate.norm_rate_of_lyapunov_pow` with `m = 1`);
* `|d| < |c₁|` and `ℓ₁ > 0` ⇒ unstable (the same function grows);
* `|c₁| < |d|` ⇒ unstable (`Re(conj(μ̄d) w⁴)` grows by at least `4|w|⁶|d|(|d| − |c₁|)`, and is
  positive on four sectors). -/
@[tmio T, powerlib_foundation] theorem resonance14 {F : ℝ² → ℝ²} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4) :
    (‖r14Coeff μ g‖ < ‖nsCoeff μ g‖ → (conj μ * nsCoeff μ g).re < 0 →
        LocalAsymptoticStable F 0 ∧ ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
            ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (‖r14Coeff μ g‖ < ‖nsCoeff μ g‖ → 0 < (conj μ * nsCoeff μ g).re → Unstable F 0) ∧
      (‖nsCoeff μ g‖ < ‖r14Coeff μ g‖ → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h3 : μ ^ 3 = 1 → g 0 2 = 0 := fun h => by
    exfalso; apply h2
    have : μ = 1 := by
      calc μ = μ * μ ^ 3 := by rw [h, mul_one]
        _ = μ ^ 4 := by ring
        _ = 1 := h4
    rw [this, one_pow]
  obtain ⟨h, d, E20, E11, E02, E30, E12, E03, Ec, hd4, -⟩ := exists_srnf μ g hμc h2 h3
  rw [hd4 h4] at E03
  obtain ⟨a, b, c', -⟩ := resonant_planar hμ hρ hF (Or.inr h4) E20 E11 E02 E30 E12 E03 Ec
  exact ⟨a, b, c'⟩

/-- **The strong resonance `1:4`: a positive first Lyapunov coefficient destabilizes, for every
`d`.** In the setting of `resonance14`, `Re(μ̄ c₁) > 0` ⇒ `0` is unstable, whatever `d`. For
`|d| < |c₁|` this is `resonance14`; for `|c₁| ≤ |d|` (including the equality band `|d| = |c₁|`)
the Chetaev function `V = Re(conj(μ̄d) w⁴) + (ℓ₁/2) |w|⁴` grows by at least
`ℓ₁² |w|⁶ + O(|w|⁷)` wherever it is positive: its increment is at least
`4|w|⁶ (|d|(|d| − |c₁|) + κ ℓ₁) + 4κ|w|² Re(conj(μ̄d) w⁴)`, `κ = ℓ₁/2`, and
`Re(conj(μ̄d) w⁴) > −κ|w|⁴` where `V > 0` (in the averaged flow: the invariant ray
`B e^{−4iφ} = Ā` grows at the rate `2 Re A`). -/
@[tmio T, powerlib_foundation] theorem resonance14_unstable_of_pos {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4)
    (hl : 0 < (conj μ * nsCoeff μ g).re) : Unstable F 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h3 : μ ^ 3 = 1 → g 0 2 = 0 := fun h => by
    exfalso; apply h2
    have : μ = 1 := by
      calc μ = μ * μ ^ 3 := by rw [h, mul_one]
        _ = μ ^ 4 := by ring
        _ = 1 := h4
    rw [this, one_pow]
  obtain ⟨h, d, E20, E11, E02, E30, E12, E03, Ec, hd4, -⟩ := exists_srnf μ g hμc h2 h3
  rw [hd4 h4] at E03
  obtain ⟨-, b, -, e⟩ := resonant_planar hμ hρ hF (Or.inr h4) E20 E11 E02 E30 E12 E03 Ec
  by_cases hdc : ‖r14Coeff μ g‖ < ‖nsCoeff μ g‖
  · exact b hdc hl
  · exact e hl (not_lt.mp hdc)

/-- **The strong resonance `1:4`, the conditions on `ℓ₁ ± |d|`.** In the setting of
`resonance14`: `Re(μ̄ c₁) + |d| < 0` ⇒ locally asymptotically stable, with the two-sided
algebraic rate of `resonance14` (`‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²` and
`‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)` for `‖y‖ < δ`, so `‖Fᵏ y‖ ≍ k^{−1/2}`); `Re(μ̄ c₁) − |d| > 0`
⇒ unstable (`|Re(μ̄ c₁)| ≤ |c₁|`, so these imply the conditions of `resonance14`). -/
@[tmio T, powerlib_foundation] theorem resonance14_of_lyapunovCoeff {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4) :
    ((conj μ * nsCoeff μ g).re + ‖r14Coeff μ g‖ < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
            ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (0 < (conj μ * nsCoeff μ g).re - ‖r14Coeff μ g‖ → Unstable F 0) := by
  obtain ⟨hs, hu, -⟩ := resonance14 hμ h4 h2 hρ hF
  have hre : |(conj μ * nsCoeff μ g).re| ≤ ‖nsCoeff μ g‖ := by
    have := Complex.abs_re_le_norm (conj μ * nsCoeff μ g)
    rwa [norm_mul, Complex.norm_conj, hμ, one_mul] at this
  have hd := norm_nonneg (r14Coeff μ g)
  refine ⟨fun h => hs ?_ (by linarith), fun h => hu ?_ (by linarith)⟩
  · have := (abs_le.mp hre).1; linarith
  · have := (abs_le.mp hre).2; linarith

/-- **The strong resonance `1:3` with `g₀₂ = 0`: the first Lyapunov coefficient decides.** Let
`F` have the expansion of `resonance14` with `|μ| = 1`, `μ³ = 1`, `μ ≠ 1` and no `z̄²` term,
`g₀₂ = 0` (otherwise `resonance13_unstable`). Then every quadratic and every nonresonant cubic
term is removable (only `w² w̄` is resonant among the cubic terms at `1:3`), the normal form is
`w ↦ μ w + c₁ w² w̄ + O(|w|⁴)` with `c₁ = nsCoeff μ g` (its term `2μ̄|g₀₂|²/(μ − μ̄²)` vanishes),
and `Re(μ̄ c₁) < 0` ⇒ locally asymptotically stable, with the two-sided algebraic rate
`‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²`, `‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)` for `‖y‖ < δ` (so
`‖Fᵏ y‖ ≍ k^{−1/2}`; the quartic form `|w|⁴` with `d = 0`, as in `resonance14`), `> 0` ⇒
unstable. -/
@[tmio T, powerlib_foundation] theorem resonance13_cubic {F : ℝ² → ℝ²} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h3 : μ ^ 3 = 1) (h1 : μ ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4)
    (hb : g 0 2 = 0) :
    ((conj μ * nsCoeff μ g).re < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
            ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (0 < (conj μ * nsCoeff μ g).re → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h2 : μ ^ 2 ≠ 1 := fun h => h1 (by
    calc μ = μ * μ ^ 2 := by rw [h, mul_one]
      _ = μ ^ 3 := by ring
      _ = 1 := h3)
  have h4 : μ ^ 4 ≠ 1 := fun h => h1 (by
    calc μ = μ ^ 4 * 1 - μ ^ 3 * μ + μ := by ring
      _ = 1 := by rw [h, h3]; ring)
  obtain ⟨h, d, E20, E11, E02, E30, E12, E03, Ec, -, hd0⟩ :=
    exists_srnf μ g hμc h2 (fun _ => hb)
  rw [hd0 h4] at E03
  obtain ⟨hs, hu, -, -⟩ := resonant_planar hμ hρ hF (Or.inl rfl) E20 E11 E02 E30 E12 E03 Ec
  have hc : ∀ l : ℝ, l = (conj μ * nsCoeff μ g).re → l ≠ 0 → ‖(0 : ℂ)‖ < ‖nsCoeff μ g‖ :=
    fun l hl hl0 => by
      rw [norm_zero, norm_pos_iff]
      rintro h0; rw [h0, mul_zero, Complex.zero_re] at hl; exact hl0 hl
  exact ⟨fun hl => hs (hc _ rfl hl.ne) hl, fun hl => hu (hc _ rfl hl.ne') hl⟩

end Cubic

/-! ## The undecided cases -/

section Undecided

/-- The maps `z ↦ μ (z − z² z̄ + z̄³ + σ z |z|⁴)` (`σ = ∓1`): at `1:4` their cubic normal form has
`c₁ = −μ`, `d = μ` (`|d| = |c₁|`, `Re(μ̄ c₁) = −1`). -/
def r14Example (μ : ℂ) (σ : ℝ) (x : ℝ²) : ℝ² :=
  ofCplx (μ * (cplx x - cplx x ^ 2 * conj (cplx x) + conj (cplx x) ^ 3 +
    (σ : ℂ) * cplx x * ((‖x‖ ^ 4 : ℝ) : ℂ)))

/-- Their Taylor coefficients: `g₂₁ = −μ`, `g₀₃ = μ`, all others `0`. -/
def r14ExampleJet (μ : ℂ) : ℕ → ℕ → ℂ :=
  fun j k => if j = 2 ∧ k = 1 then -μ else if j = 0 ∧ k = 3 then μ else 0

@[tmio T, powerlib_foundation] private theorem r14Example_ray (μ : ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    (hu4 : u ^ 4 = 1) (a : ℝ) :
    r14Example μ 1 (ofCplx (u * a)) = ofCplx (μ * u * ((a + a ^ 5 : ℝ) : ℂ)) := by
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hcu : conj u = u ^ 3 := by
    calc conj u = u ^ 4 * conj u := by rw [hu4, one_mul]
      _ = u ^ 3 * (u * conj u) := by ring
      _ = u ^ 3 := by rw [huc, mul_one]
  have hn : ‖ofCplx (u * a)‖ = |a| := by
    rw [norm_ofCplx, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [r14Example, cplx_ofCplx, hn]
  congr 1
  have ha4 : ((|a| ^ 4 : ℝ) : ℂ) = (a : ℂ) ^ 4 := by
    rw [show |a| ^ 4 = a ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    push_cast; ring
  rw [ha4, map_mul, Complex.conj_ofReal, hcu]
  push_cast
  linear_combination (μ * (a : ℂ) ^ 3 * u ^ 5) * hu4

/-- **`|d| = |c₁|` with `Re(μ̄ c₁) < 0` is not decided by the cubic normal form at `1:4`.** For
`μ = ±i` (`|μ| = 1`, `μ⁴ = 1`) the maps `F_σ(z) = μ (z − z² z̄ + z̄³ + σ z |z|⁴)` (`r14Example`)
have the same Taylor polynomial `nsJet μ g` to third order (`g = r14ExampleJet μ`, remainder
`|z|⁵ ≤ |z|⁴` on `|z| ≤ 1`), with `c₁ = nsCoeff μ g = −μ`, `d = r14Coeff μ g = μ`,
`|d| = |c₁| = 1`, `Re(μ̄ c₁) = −1`; `F₋` is locally asymptotically stable
(`|F₋(z)| ≤ |z| − |z|⁵`) and `F₊` is unstable (the rays `μᵏ ℝ` are invariant and
`|z| ↦ |z| + |z|⁵` along them: the neutral ray `w⁴ > 0` of the normal form decides at fifth
order). -/
@[tmio T, powerlib_foundation] theorem resonance14_equal_undecided {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) :
    nsCoeff μ (r14ExampleJet μ) = -μ ∧ r14Coeff μ (r14ExampleJet μ) = μ ∧
      ‖r14Coeff μ (r14ExampleJet μ)‖ = ‖nsCoeff μ (r14ExampleJet μ)‖ ∧
      (conj μ * nsCoeff μ (r14ExampleJet μ)).re = -1 ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (r14Example μ (-1) x) -
        nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (r14Example μ 1 x) -
        nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      LocalAsymptoticStable (r14Example μ (-1)) 0 ∧ Unstable (r14Example μ 1) 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hns : nsCoeff μ (r14ExampleJet μ) = -μ := by simp [nsCoeff, r14ExampleJet]
  have hr14 : r14Coeff μ (r14ExampleJet μ) = μ := by simp [r14Coeff, r14ExampleJet]
  have hjet : ∀ (σ : ℝ) (x : ℝ²), |σ| = 1 → ‖x‖ ≤ 1 → ‖cplx (r14Example μ σ x) -
      nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4 := fun σ x hσ hx => by
    rw [r14Example, cplx_ofCplx]
    have e : μ * (cplx x - cplx x ^ 2 * conj (cplx x) + conj (cplx x) ^ 3 +
        (σ : ℂ) * cplx x * ((‖x‖ ^ 4 : ℝ) : ℂ)) - nsJet μ (r14ExampleJet μ) (cplx x) =
        μ * ((σ : ℂ) * cplx x * ((‖x‖ ^ 4 : ℝ) : ℂ)) := by
      simp only [nsJet, r14ExampleJet]; norm_num; ring
    rw [e, norm_mul, norm_mul, norm_mul, hμ, Complex.norm_real, Complex.norm_real, norm_cplx,
      Real.norm_eq_abs, hσ, Real.norm_of_nonneg (by positivity)]
    have : ‖x‖ ^ 5 ≤ ‖x‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg x) hx (by norm_num)
    nlinarith [norm_nonneg x]
  refine ⟨hns, hr14, by rw [hr14, hns, norm_neg], ?_, fun x hx => hjet (-1) x (by norm_num) hx,
    fun x hx => hjet 1 x (by norm_num) hx, ?_, ?_⟩
  · rw [hns, mul_neg, Complex.neg_re, mul_comm, hμc, Complex.one_re]
  · -- `|F₋(z)| ≤ |z| − |z|⁵`
    refine localAsymptoticStable_of_norm_le_sub_pow (r := 1 / 2) (c := 1) (m := 5)
      (by norm_num) one_pos (by norm_num) fun y hy => ?_
    rw [sub_zero] at hy ⊢
    rw [sub_zero]
    set z := cplx y with hz
    have hzn : ‖z‖ = ‖y‖ := norm_cplx y
    set t := ‖y‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hzz : z * conj z = ((t ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]
    have e : z - z ^ 2 * conj z + conj z ^ 3 + ((-1 : ℝ) : ℂ) * z * ((t ^ 4 : ℝ) : ℂ) =
        z * ((1 - t ^ 2 - t ^ 4 : ℝ) : ℂ) + conj z ^ 3 := by
      have : z ^ 2 * conj z = z * ((t ^ 2 : ℝ) : ℂ) := by rw [← hzz]; ring
      rw [this]; push_cast; ring
    have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h4' : t ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg (t ^ 2)]
    have ha : 0 ≤ 1 - t ^ 2 - t ^ 4 := by linarith
    rw [r14Example, norm_ofCplx, ← hz, e, norm_mul, hμ, one_mul]
    calc ‖z * ((1 - t ^ 2 - t ^ 4 : ℝ) : ℂ) + conj z ^ 3‖ ≤
        ‖z * ((1 - t ^ 2 - t ^ 4 : ℝ) : ℂ)‖ + ‖conj z ^ 3‖ := norm_add_le _ _
      _ = t * (1 - t ^ 2 - t ^ 4) + t ^ 3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, norm_pow, Complex.norm_conj,
          hzn]
      _ = t - 1 * t ^ 5 := by ring
  · -- the invariant rays `μᵏ ℝ` and `|z| ↦ |z| + |z|⁵`
    intro hLS
    obtain ⟨δ, hδ, hb⟩ := hLS 1 one_pos
    set t := min δ 1 / 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < δ := by have := min_le_left δ 1; linarith
    have hiter : ∀ k : ℕ, ∃ a : ℝ, t + k * t ^ 5 ≤ a ∧
        (r14Example μ 1)^[k] (ofCplx ((t : ℂ))) = ofCplx (μ ^ k * a) := by
      intro k
      induction k with
      | zero => exact ⟨t, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨a, ha, he⟩ := ih
        have ha0 : t ≤ a := le_trans (by nlinarith [pow_pos ht0 5]) ha
        refine ⟨a + a ^ 5, ?_, ?_⟩
        · have : t ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ ht0.le ha0 5
          push_cast; linarith
        · rw [Function.iterate_succ_apply', he]
          have hu : ‖μ ^ k‖ = 1 := by rw [norm_pow, hμ, one_pow]
          have hu4 : (μ ^ k) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
          rw [r14Example_ray μ hu hu4 a, pow_succ]
          congr 1; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / t ^ 5)
    obtain ⟨a, ha, he⟩ := hiter k
    have hy : ‖ofCplx ((t : ℂ)) - 0‖ < δ := by
      rw [sub_zero, norm_ofCplx, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
    have := hb _ hy k
    rw [he, sub_zero, norm_ofCplx, norm_mul, norm_pow, hμ, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at this
    have hk' : 1 < k * t ^ 5 := by
      rw [div_lt_iff₀ (by positivity)] at hk; linarith
    have : a ≤ |a| := le_abs_self a
    linarith

/-- The maps `z ↦ μ z (1 + j|z|² + σ|z|⁴)` (`σ = ∓1`): `c₁ = jμ`, `Re(μ̄ c₁) = 0`, `d = 0`. -/
def nsZeroExample (μ : ℂ) (σ : ℝ) (x : ℝ²) : ℝ² :=
  ofCplx (μ * cplx x * (1 + Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) * ((‖x‖ ^ 4 : ℝ) : ℂ)))

/-- Their Taylor coefficients: `g₂₁ = jμ`, all others `0`. -/
def nsZeroExampleJet (μ : ℂ) : ℕ → ℕ → ℂ :=
  fun j k => if j = 2 ∧ k = 1 then Complex.I * μ else 0

/-- **`Re(μ̄ c₁) = 0` with `c₁ ≠ 0` decides nothing.** For every `|μ| = 1` (in particular at
`1:4`, where `d = r14Coeff μ g = 0 < |c₁|`) the maps `z ↦ μ z (1 + j|z|² ∓ |z|⁴)`
(`nsZeroExample`) have the same Taylor polynomial to third order (`g = nsZeroExampleJet μ`,
`c₁ = jμ ≠ 0`, `Re(μ̄ c₁) = 0`), and the first is locally asymptotically stable
(`|F₋(z)|² = |z|²(1 − |z|⁴ + |z|⁸)`), the second unstable (`|F₊(z)| ≥ |z| + |z|⁵`). -/
@[tmio T, powerlib_foundation] theorem ns_lyapunov_zero_undecided {μ : ℂ} (hμ : ‖μ‖ = 1) :
    nsCoeff μ (nsZeroExampleJet μ) = Complex.I * μ ∧ r14Coeff μ (nsZeroExampleJet μ) = 0 ∧
      (conj μ * nsCoeff μ (nsZeroExampleJet μ)).re = 0 ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (nsZeroExample μ (-1) x) -
        nsJet μ (nsZeroExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (nsZeroExample μ 1 x) -
        nsJet μ (nsZeroExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      LocalAsymptoticStable (nsZeroExample μ (-1)) 0 ∧ Unstable (nsZeroExample μ 1) 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hns : nsCoeff μ (nsZeroExampleJet μ) = Complex.I * μ := by
    simp [nsCoeff, nsZeroExampleJet]
  have hjet : ∀ (σ : ℝ) (x : ℝ²), |σ| = 1 → ‖x‖ ≤ 1 → ‖cplx (nsZeroExample μ σ x) -
      nsJet μ (nsZeroExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4 := fun σ x hσ hx => by
    rw [nsZeroExample, cplx_ofCplx]
    have hzz : cplx x * conj (cplx x) = (‖x‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cplx]; push_cast; ring
    have e : μ * cplx x * (1 + Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) * ((‖x‖ ^ 4 : ℝ) : ℂ)) -
        nsJet μ (nsZeroExampleJet μ) (cplx x) = μ * cplx x * ((σ : ℂ) * ((‖x‖ ^ 4 : ℝ) : ℂ)) := by
      simp only [nsJet, nsZeroExampleJet]
      norm_num
      linear_combination (-(Complex.I * μ * cplx x)) * hzz
    rw [e, norm_mul, norm_mul, norm_mul, hμ, Complex.norm_real, Complex.norm_real, norm_cplx,
      Real.norm_eq_abs, hσ, Real.norm_of_nonneg (by positivity)]
    have : ‖x‖ ^ 5 ≤ ‖x‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg x) hx (by norm_num)
    nlinarith [norm_nonneg x]
  have hnorm : ∀ (σ : ℝ) (y : ℝ²), ‖nsZeroExample μ σ y‖ =
      ‖y‖ * Real.sqrt ((1 + σ * ‖y‖ ^ 4) ^ 2 + (‖y‖ ^ 2) ^ 2) := fun σ y => by
    rw [nsZeroExample, norm_ofCplx, norm_mul, norm_mul, hμ, one_mul, norm_cplx]
    congr 1
    have e : (1 + Complex.I * ((‖y‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) * ((‖y‖ ^ 4 : ℝ) : ℂ)) =
        ((1 + σ * ‖y‖ ^ 4 : ℝ) : ℂ) + ((‖y‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.norm_add_mul_I]
  refine ⟨hns, by simp [r14Coeff, nsZeroExampleJet], ?_, fun x hx => hjet (-1) x (by norm_num) hx,
    fun x hx => hjet 1 x (by norm_num) hx, ?_, ?_⟩
  · rw [hns, ← mul_assoc, mul_comm (conj μ), mul_assoc, mul_comm (conj μ), hμc, mul_one,
      Complex.I_re]
  · refine localAsymptoticStable_of_norm_le_sub_pow (r := 1 / 2) (c := 1 / 4) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) fun y hy => ?_
    rw [sub_zero] at hy ⊢
    rw [sub_zero, hnorm]
    set t := ‖y‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hsq : Real.sqrt ((1 + -1 * t ^ 4) ^ 2 + (t ^ 2) ^ 2) ≤ 1 - 1 / 4 * t ^ 4 := by
      have h4 : t ^ 4 ≤ 1 / 16 := by
        have : t ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ ht0 hy.le 4
        norm_num at this; linarith
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith [pow_nonneg ht0 4]
    calc t * Real.sqrt ((1 + -1 * t ^ 4) ^ 2 + (t ^ 2) ^ 2) ≤ t * (1 - 1 / 4 * t ^ 4) :=
          mul_le_mul_of_nonneg_left hsq ht0
      _ = t - 1 / 4 * t ^ 5 := by ring
  · refine unstable_of_norm_add_pow_le (by norm_num) (r := 1) (c := 1) (m := 5) one_pos one_pos
      fun y _ => ?_
    rw [sub_zero, sub_zero, hnorm]
    set t := ‖y‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hsq : 1 + 1 * t ^ 4 ≤ Real.sqrt ((1 + 1 * t ^ 4) ^ 2 + (t ^ 2) ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith [pow_nonneg ht0 4]
    calc t + 1 * t ^ 5 = t * (1 + 1 * t ^ 4) := by ring
      _ ≤ t * Real.sqrt ((1 + 1 * t ^ 4) ^ 2 + (t ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsq ht0

end Undecided

end powerlib.Map
