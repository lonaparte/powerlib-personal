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
  `ℓ₁ < 0` with `|d| = |c₁| > 0` (`resonance14_equal_undecided`: `z ↦ μ(z − z²z̄ + z̄³ ∓ z|z|⁴)`
  = `rayFamily μ (−1) (∓1) 2`,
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
`Map.unstable_of_add_pow_le`, `Map.localAsymptoticStable_of_lyapunov_pow`; the near-identity
change `Map.nfChange` with its bounds `Map.isBigO_nfChange_sub_self`, `Map.isBigO_nfChange_sub`.

Results.
* `resonance13_unstable` — `1:3` with `g₀₂ ≠ 0`: unstable.
* `resonance13_cubic` — `1:3` with `g₀₂ = 0`: the first Lyapunov coefficient decides (with
  the rate in the stable case).
* `r14Coeff`, `resonance14` — `1:4`: the coefficient `d` and Arnold's conditions.
* `resonance14_unstable_of_pos` — `1:4`: `ℓ₁ > 0` ⇒ unstable, for every `d`.
* `resonance14_of_lyapunovCoeff` — `1:4`: the conditions `ℓ₁ ± |d| ≷ 0`.
* `rayFamily`, `rayFamily_ray`, **`rayFamily_unstable`**, `rayFamily_neg_one_las`,
  `rayFamily_neg_one_two` — the ray family `z ↦ μ (z + a (z² z̄ − z̄³) + σ z |z|^{2p})` and its
  invariant rays `z⁴ ∈ ℝ₊` (also used by `theorem/Map/StrongResonanceDegenerate.lean`).
* `r14ExampleJet`, `resonance14_equal_undecided` (on `rayFamily μ (−1) (∓1) 2`),
  `nsZeroExampleJet`, `ns_lyapunov_zero_undecided` (on `Map.nsZeroExample`,
  `theorem/Map/NeimarkSacker.lean`) — the undecided cases.

Corrections.
None: an extension (the strong resonances `1:3`, `1:4` excluded by
`theorem/Map/NeimarkSacker.lean`).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map

open Filter Topology Asymptotics ComplexConjugate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
    fun i j hij => isBigO_pow_of_isBigO_one hN1 hij
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  -- the map in the coordinate
  have hab : (fun x : ℝ² => cplx (F x) - nsJet μ g (cplx x)) =O[𝓝 0] fun x => N x ^ 3 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) hρ] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [hN] using hF x hx
  have hJ2 : (fun x : ℝ² => nsJet μ g (cplx x) - μ * cplx x) =O[𝓝 0] fun x => N x ^ 2 :=
    isBigO_nsJet_sub μ g hcx hN1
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
    refine exists_re_mul_pow_pos (U := U) (K₀ := K₀) ?_ hβ0 (by norm_num)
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
equations of `Map.nf_identity` with `c = nsCoeff μ g`; `d = r14Coeff μ g` if `μ⁴ = 1` and `d = 0`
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

/-- The maps `z ↦ μ (z + a (z² z̄ − z̄³) + σ z |z|^{2p})`: cubic coefficients `c₁ = μ a`,
`d = −μ a`, a radial term of degree `2p + 1`. -/
def rayFamily (μ a : ℂ) (σ : ℝ) (p : ℕ) (x : ℝ²) : ℝ² :=
  Map.ofCplx (μ * (Map.cplx x + a * (Map.cplx x ^ 2 * conj (Map.cplx x) -
    conj (Map.cplx x) ^ 3) + (σ : ℂ) * Map.cplx x * ((‖x‖ ^ (2 * p) : ℝ) : ℂ)))

/-- **The rays `z⁴ ∈ ℝ₊` are invariant**: `F(u t) = μ u (t + σ t^{2p+1})` for `|u| = 1`, `u⁴ = 1`
and real `t` (the cubic part vanishes on them). -/
@[tmio T, powerlib_foundation] theorem rayFamily_ray (μ a : ℂ) (σ : ℝ) (p : ℕ) {u : ℂ}
    (hu : ‖u‖ = 1) (hu4 : u ^ 4 = 1) (t : ℝ) :
    rayFamily μ a σ p (Map.ofCplx (u * t)) =
      Map.ofCplx (μ * u * ((t + σ * t ^ (2 * p + 1) : ℝ) : ℂ)) := by
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hcu : conj u = u ^ 3 := by
    calc conj u = u ^ 4 * conj u := by rw [hu4, one_mul]
      _ = u ^ 3 * (u * conj u) := by ring
      _ = u ^ 3 := by rw [huc, mul_one]
  have hn : ‖Map.ofCplx (u * t)‖ = |t| := by
    rw [Map.norm_ofCplx, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [rayFamily, Map.cplx_ofCplx, hn]
  congr 1
  have ht : ((|t| ^ (2 * p) : ℝ) : ℂ) = (t : ℂ) ^ (2 * p) := by
    rw [pow_mul, sq_abs]; push_cast; rw [pow_mul]
  rw [ht, map_mul, Complex.conj_ofReal, hcu]
  push_cast
  linear_combination (-(μ * a * (t : ℂ) ^ 3 * u ^ 5)) * hu4

/-- **A positive radial term destabilizes the ray family.** For `|μ| = 1`, `μ⁴ = 1`, every `a`,
every `p` and `σ > 0`, `0` is unstable for `rayFamily μ a σ p`: along the invariant ray `ℝ₊`,
`t ↦ t + σ t^{2p+1}` leaves every neighbourhood. -/
@[tmio T, powerlib_foundation] theorem rayFamily_unstable {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) (a : ℂ) {σ : ℝ} (hσ : 0 < σ) (p : ℕ) :
    Map.Unstable (rayFamily μ a σ p) 0 := by
  intro hLS
  obtain ⟨δ, hδ, hb⟩ := hLS 1 one_pos
  set t := min δ 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < δ := by have := min_le_left δ 1; linarith
  have hiter : ∀ k : ℕ, ∃ b : ℝ, t + k * (σ * t ^ (2 * p + 1)) ≤ b ∧
      (rayFamily μ a σ p)^[k] (Map.ofCplx ((t : ℂ))) = Map.ofCplx (μ ^ k * b) := by
    intro k
    induction k with
    | zero => exact ⟨t, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb', he⟩ := ih
      have hb0 : t ≤ b := le_trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg k) (mul_pos hσ (pow_pos ht0 _)).le)) hb'
      refine ⟨b + σ * b ^ (2 * p + 1), ?_, ?_⟩
      · have : t ^ (2 * p + 1) ≤ b ^ (2 * p + 1) := pow_le_pow_left₀ ht0.le hb0 _
        push_cast; nlinarith
      · rw [Function.iterate_succ_apply', he]
        have hu : ‖μ ^ k‖ = 1 := by rw [norm_pow, hμ, one_pow]
        have hu4 : (μ ^ k) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
        rw [rayFamily_ray μ a σ p hu hu4 b, pow_succ]
        congr 1; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (σ * t ^ (2 * p + 1)))
  obtain ⟨b, hb', he⟩ := hiter k
  have hy : ‖Map.ofCplx ((t : ℂ)) - 0‖ < δ := by
    rw [sub_zero, Map.norm_ofCplx, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
  have := hb _ hy k
  rw [he, sub_zero, Map.norm_ofCplx, norm_mul, norm_pow, hμ, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at this
  have hk' : 1 < k * (σ * t ^ (2 * p + 1)) := by
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  have : b ≤ |b| := le_abs_self b
  linarith

/-- **The ray family at `a = −1` with a negative radial term is stable.** For `|μ| = 1`, `σ < 0`
and `p ≥ 1`, `|F(z)| ≤ |z| − |σ| |z|^{2p+1}` near `0` for `F = rayFamily μ (−1) σ p`, so `0` is
locally asymptotically stable. -/
@[tmio T, powerlib_foundation] theorem rayFamily_neg_one_las {μ : ℂ} (hμ : ‖μ‖ = 1) {σ : ℝ}
    (hσ : σ < 0) {p : ℕ} (hp : 1 ≤ p) : LocalAsymptoticStable (rayFamily μ (-1) σ p) 0 := by
  set β := -σ with hβ
  have hβ0 : 0 < β := by linarith
  refine Map.localAsymptoticStable_of_norm_le_sub_pow (r := 1 / (2 * (1 + β))) (c := β)
    (m := 2 * p + 1) (by positivity) hβ0 (by omega) fun y hy => ?_
  rw [sub_zero] at hy ⊢
  rw [sub_zero]
  set z := Map.cplx y with hz
  have hzn : ‖z‖ = ‖y‖ := Map.norm_cplx y
  set t := ‖y‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hr1 : 1 / (2 * (1 + β)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht1 : t ≤ 1 := by linarith
  have hzz : z * conj z = ((t ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]
  have e : z + -1 * (z ^ 2 * conj z - conj z ^ 3) + (σ : ℂ) * z * ((t ^ (2 * p) : ℝ) : ℂ) =
      z * ((1 - t ^ 2 + σ * t ^ (2 * p) : ℝ) : ℂ) + conj z ^ 3 := by
    have : z ^ 2 * conj z = z * ((t ^ 2 : ℝ) : ℂ) := by rw [← hzz]; ring
    rw [this]; push_cast; ring
  have htp : t ^ (2 * p) ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by omega)
  have hsmall : (1 + β) * t ^ 2 ≤ 1 / 4 := by
    have h1 : t * (2 * (1 + β)) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hy
    have h2 : t * (1 + β) < 1 / 2 := by linarith
    have h3 : t ≤ 1 / 2 := by linarith
    nlinarith [mul_nonneg ht0 (by positivity : (0 : ℝ) ≤ 1 + β)]
  have ha : 0 ≤ 1 - t ^ 2 + σ * t ^ (2 * p) := by
    have : σ * t ^ (2 * p) = -(β * t ^ (2 * p)) := by rw [hβ]; ring
    nlinarith [mul_le_mul_of_nonneg_left htp hβ0.le]
  rw [rayFamily, Map.norm_ofCplx, ← hz, e, norm_mul, hμ, one_mul]
  calc ‖z * ((1 - t ^ 2 + σ * t ^ (2 * p) : ℝ) : ℂ) + conj z ^ 3‖ ≤
      ‖z * ((1 - t ^ 2 + σ * t ^ (2 * p) : ℝ) : ℂ)‖ + ‖conj z ^ 3‖ := norm_add_le _ _
    _ = t * (1 - t ^ 2 + σ * t ^ (2 * p)) + t ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, norm_pow, Complex.norm_conj,
        hzn]
    _ = t - β * t ^ (2 * p + 1) := by rw [hβ]; ring

/-- `rayFamily μ (−1) σ 2` is `z ↦ μ (z − z² z̄ + z̄³ + σ z |z|⁴)`: at `1:4` its cubic normal form
has `c₁ = −μ`, `d = μ` (`|d| = |c₁|`, `Re(μ̄ c₁) = −1`). -/
@[tmio T, powerlib_foundation] theorem rayFamily_neg_one_two (μ : ℂ) (σ : ℝ) (x : ℝ²) :
    rayFamily μ (-1) σ 2 x = ofCplx (μ * (cplx x - cplx x ^ 2 * conj (cplx x) +
      conj (cplx x) ^ 3 + (σ : ℂ) * cplx x * ((‖x‖ ^ 4 : ℝ) : ℂ))) := by
  rw [rayFamily, show 2 * 2 = 4 from rfl]
  congr 1
  ring

/-- Their Taylor coefficients: `g₂₁ = −μ`, `g₀₃ = μ`, all others `0`. -/
def r14ExampleJet (μ : ℂ) : ℕ → ℕ → ℂ :=
  fun j k => if j = 2 ∧ k = 1 then -μ else if j = 0 ∧ k = 3 then μ else 0

/-- **`|d| = |c₁|` with `Re(μ̄ c₁) < 0` is not decided by the cubic normal form at `1:4`.** For
`μ = ±i` (`|μ| = 1`, `μ⁴ = 1`) the maps `F_σ(z) = μ (z − z² z̄ + z̄³ + σ z |z|⁴)`
(`rayFamily μ (−1) σ 2`, `rayFamily_neg_one_two`) have the same Taylor polynomial `nsJet μ g` to
third order (`g = r14ExampleJet μ`, remainder `|z|⁵ ≤ |z|⁴` on `|z| ≤ 1`), with
`c₁ = nsCoeff μ g = −μ`, `d = r14Coeff μ g = μ`, `|d| = |c₁| = 1`, `Re(μ̄ c₁) = −1`; `F₋` is
locally asymptotically stable (`|F₋(z)| ≤ |z| − |z|⁵`, `rayFamily_neg_one_las`) and `F₊` is
unstable (`rayFamily_unstable`: the rays `μᵏ ℝ` are invariant and `|z| ↦ |z| + |z|⁵` along them;
the neutral ray `w⁴ > 0` of the normal form decides at fifth order). -/
@[tmio T, powerlib_foundation] theorem resonance14_equal_undecided {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) :
    nsCoeff μ (r14ExampleJet μ) = -μ ∧ r14Coeff μ (r14ExampleJet μ) = μ ∧
      ‖r14Coeff μ (r14ExampleJet μ)‖ = ‖nsCoeff μ (r14ExampleJet μ)‖ ∧
      (conj μ * nsCoeff μ (r14ExampleJet μ)).re = -1 ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (rayFamily μ (-1) (-1) 2 x) -
        nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (rayFamily μ (-1) 1 2 x) -
        nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      LocalAsymptoticStable (rayFamily μ (-1) (-1) 2) 0 ∧ Unstable (rayFamily μ (-1) 1 2) 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hns : nsCoeff μ (r14ExampleJet μ) = -μ := by simp [nsCoeff, r14ExampleJet]
  have hr14 : r14Coeff μ (r14ExampleJet μ) = μ := by simp [r14Coeff, r14ExampleJet]
  have hjet : ∀ (σ : ℝ) (x : ℝ²), |σ| = 1 → ‖x‖ ≤ 1 → ‖cplx (rayFamily μ (-1) σ 2 x) -
      nsJet μ (r14ExampleJet μ) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4 := fun σ x hσ hx => by
    rw [rayFamily_neg_one_two, cplx_ofCplx]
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
  · exact rayFamily_neg_one_las hμ (by norm_num) (by norm_num)
  · exact rayFamily_unstable hμ h4 _ one_pos 2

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
