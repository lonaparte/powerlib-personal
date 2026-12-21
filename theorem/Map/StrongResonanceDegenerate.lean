import theorem.Map.StrongResonanceBoundary

/-! # Strong resonance `1:4`: the degenerate bands `Λ = 0` and `ℓ₁ = 0`, `|d| = |c₁|`

`theorem/Map/StrongResonanceBoundary.lean` decides the band `ℓ₁ = Re(μ̄ c₁) < 0`, `|d| = |c₁|` of
the strong resonance `1:4` by the fifth-order quantity
`Λ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄))` and leaves two cases open: `Λ = 0`, and the band
`ℓ₁ = 0`, `|d| = |c₁| > 0`. This module shows, by explicit families with exactly invariant rays,
that neither is decided by the normal form `nf14` (the jet of order five): in both, maps with
the same `nf14` are stable or unstable according to a higher-order (or, at `ℓ₁ = 0`, the fifth-
order radial) coefficient.

* **The ray family** (`rayFamily μ a σ p`): `z ↦ μ (z + a (z² z̄ − z̄³) + σ z |z|^{2p})`. Its cubic
  coefficients are `c₁ = μ a`, `d = −μ a` (`|d| = |c₁|`), and its cubic part vanishes on the rays
  `z⁴ ∈ ℝ₊` (`u² ū − ū³ = 0` for `u⁴ = 1`), which are therefore invariant:
  `F(u t) = μ u (t + σ t^{2p+1})` (`rayFamily_ray`). For `σ > 0` the fixed point is unstable for
  every `a` and `p` (`rayFamily_unstable`).
* **`Λ = 0` is not decided at fifth order** (`resonance14_boundary_zero_undecided`): for `a = −1`
  (`c₁ = −μ`, `d = μ`, `ℓ₁ = −1`) and `p ≥ 3` the maps agree with `nf14 μ (−μ) μ 0 0 0` up to
  `|σ| ‖x‖^{2p+1} ≤ |σ| ‖x‖⁶`, so `Λ = 0`; they are locally asymptotically stable for `σ < 0`
  (`|F(z)| ≤ |z| − |σ| |z|^{2p+1}`) and unstable for `σ > 0`. The verdict is the sign of the first
  nonvanishing radial coefficient on the neutral ray, at the order `2p + 1`, for every `p ≥ 3`.
* **The band `ℓ₁ = 0`, `|d| = |c₁| > 0`** (`resonance14_lyapunov_zero_examples`): for `a = i`
  (`c₁ = iμ`, `d = −iμ`, `ℓ₁ = 0`, `|d| = |c₁| = 1`) and `p = 2` the maps are exactly
  `nf14 μ (iμ) (−iμ) (σμ) 0 0`; they are locally asymptotically stable for `σ < 0` and unstable for
  `σ > 0`. With `J = Im z²` (the cubic first integral `Im(A|w|⁴ + B w̄⁴) = 2 J²` of the averaged
  flow, `A = i`, `B = −i`) the map acts by `J ↦ −J (a² − 4J²)` (`a = 1 + σ|z|⁴`) and
  `|F z|² = |z|² (a² + 4J²) − 4 a J Re z²`, so `V = |J| + (|σ|/16) |z|⁴` decreases by
  `(σ²/8) |z|⁸` (`step_lyapunov_zero`); `V` is not comparable to `|z|²` (it is `O(|z|⁴)` on the
  rays), and local asymptotic stability follows from the decrease (`las_of_quartic_lyapunov`).
  Numerically the orbits approach a ray, `|z|` growing to about `√|z₀|`, and then decay along it.

Scope.
* The families are planar maps in the complex coordinate `cplx` with the map semantics of
  `theorem/Map/Defs.lean`; the conclusions are about these families only. A criterion on the band
  `ℓ₁ = 0`, `|d| = |c₁| > 0` (the passage of orbits through the neutral ray, when the ray is not
  invariant, decided by a principal-value balance of the fifth-order terms) is not proved, and
  neither is the seventh-order quantity that decides `Λ = 0` in general; the examples show only
  that both verdicts occur with the same `nf14`.
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §35 (the
resonance `1:4` and its degenerate case `|A| = |B|`); Kuznetsov, *Elements of Applied Bifurcation
Theory* (3rd ed.), §9.5.4; the open items of `theorem/Map/StrongResonanceBoundary.lean` (Scope:
"`Λ = 0` is not decided", "Not covered: the band `ℓ₁ = 0`, `|d| = |c₁| > 0` … no verdict and no
example pair are proved"); `Map.localAsymptoticStable_of_norm_le_sub_pow`.

Results.
* `rayFamily`, `rayFamily_ray`, **`rayFamily_unstable`** — the family and its invariant rays.
* **`resonance14_boundary_zero_undecided`** — `Λ = 0`: both verdicts with the same `nf14`.
* `las_of_quartic_lyapunov`, `step_lyapunov_zero`, **`resonance14_lyapunov_zero_examples`** — the
  band `ℓ₁ = 0`, `|d| = |c₁| > 0`: a stable and an unstable family with the same `nf14`.

Corrections.
None: examples for the cases left open by `theorem/Map/StrongResonanceBoundary.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Map.StrongResonanceDegenerate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The ray family -/

section Ray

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

end Ray

/-! ## `Λ = 0` -/

section LambdaZero

/-- **`Λ = 0` on the band `|d| = |c₁|`, `ℓ₁ < 0` is not decided by `nf14`.** For `|μ| = 1`,
`μ⁴ = 1`, every `p ≥ 3` and every real `σ`, the maps `z ↦ μ (z − z² z̄ + z̄³ + σ z |z|^{2p})`
(`rayFamily μ (−1) σ p`) agree with the normal form `nf14 μ (−μ) μ 0 0 0` up to
`|σ| ‖x‖^{2p+1} ≤ |σ| ‖x‖⁶` (`c₁ = −μ`, `d = μ`, `ℓ₁ = −1`, `c₂ = e₁ = e₀ = 0`), so their decisive
quantity is `Λ = 0`; they are locally asymptotically stable for `σ < 0`
(`|F(z)| ≤ |z| − |σ| |z|^{2p+1}`) and unstable for `σ > 0` (`rayFamily_unstable`). -/
@[tmio T, powerlib_foundation] theorem resonance14_boundary_zero_undecided {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) {p : ℕ} (hp : 3 ≤ p) (σ : ℝ) :
    (conj μ * -μ).re = -1 ∧ StrongResonanceBoundary.r14BoundaryCoeff (-μ) μ 0 0 0 = 0 ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖Map.cplx (rayFamily μ (-1) σ p x) -
        StrongResonanceBoundary.nf14 μ (-μ) μ 0 0 0 (Map.cplx x)‖ ≤ |σ| * ‖x‖ ^ 6) ∧
      (σ < 0 → Map.LocalAsymptoticStable (rayFamily μ (-1) σ p) 0) ∧
      (0 < σ → Map.Unstable (rayFamily μ (-1) σ p) 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  refine ⟨?_, ?_, fun x hx => ?_, fun hσ => ?_, fun hσ => rayFamily_unstable hμ h4 _ hσ p⟩
  · rw [mul_neg, mul_comm, hμc]; norm_num
  · simp [StrongResonanceBoundary.r14BoundaryCoeff]
  · rw [rayFamily, Map.cplx_ofCplx, StrongResonanceBoundary.nf14]
    have e : μ * (Map.cplx x + -1 * (Map.cplx x ^ 2 * conj (Map.cplx x) - conj (Map.cplx x) ^ 3) +
        (σ : ℂ) * Map.cplx x * ((‖x‖ ^ (2 * p) : ℝ) : ℂ)) -
        (μ * Map.cplx x + -μ * Map.cplx x ^ 2 * conj (Map.cplx x) + μ * conj (Map.cplx x) ^ 3 +
          0 * Map.cplx x ^ 3 * conj (Map.cplx x) ^ 2 + 0 * Map.cplx x * conj (Map.cplx x) ^ 4 +
          0 * Map.cplx x ^ 5) = μ * ((σ : ℂ) * Map.cplx x * ((‖x‖ ^ (2 * p) : ℝ) : ℂ)) := by
      ring
    rw [e, norm_mul, norm_mul, norm_mul, hμ, Complex.norm_real, Complex.norm_real, Map.norm_cplx,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul, mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg x) hx (by omega))
      (abs_nonneg σ)
  · -- `|F(z)| ≤ |z| − |σ| |z|^{2p+1}`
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

end LambdaZero

/-! ## The band `ℓ₁ = 0`, `|d| = |c₁| > 0` -/

section LyapunovZero

/-- **Local asymptotic stability from a quartic lower bound.** If `κ ‖y‖⁴ ≤ V(y)` everywhere,
`V(y) ≤ 2 ‖y‖²` and `V(F y) ≤ V(y) − c ‖y‖⁸` for `‖y‖ < r` (`κ, c > 0`), then `0` is locally
asymptotically stable for `F` (`V` need not be comparable to `‖y‖²`: the sublevel sets of `V`
trap the orbits, and `V(Fᵏ y) → 0` since it decreases by at least `c V⁴/16`). -/
@[tmio T, powerlib_foundation] theorem las_of_quartic_lyapunov {F : ℝ² → ℝ²} {V : ℝ² → ℝ}
    {r κ c : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hc : 0 < c) (hlow : ∀ y, κ * ‖y‖ ^ 4 ≤ V y)
    (hup : ∀ y, ‖y‖ < r → V y ≤ 2 * ‖y‖ ^ 2)
    (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y - c * ‖y‖ ^ 8) : Map.LocalAsymptoticStable F 0 := by
  have hbig : ∀ m : ℝ, 0 < m → ∀ y : ℝ², V y < κ * m ^ 4 → ‖y‖ < m := by
    intro m hm y hy
    by_contra h
    have : κ * m ^ 4 ≤ κ * ‖y‖ ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (not_lt.mp h) 4) hκ.le
    linarith [hlow y]
  have hinv : ∀ m : ℝ, 0 < m → m ≤ r → ∀ y : ℝ², V y < κ * m ^ 4 → ∀ k : ℕ,
      ‖F^[k] y‖ < m ∧ V (F^[k] y) ≤ V y := by
    intro m hm hmr y hy k
    induction k with
    | zero => exact ⟨hbig m hm y hy, le_rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hV : V (F^[k + 1] y) ≤ V y := by
        rw [Function.iterate_succ_apply']
        have := hdec _ (h1.trans_le hmr)
        nlinarith [pow_nonneg (norm_nonneg (F^[k] y)) 8]
      exact ⟨hbig m hm _ (hV.trans_lt hy), hV⟩
  have hstart : ∀ m : ℝ, 0 < m → ∀ y : ℝ², ‖y‖ < min r (min 1 (κ * m ^ 4 / 2)) →
      V y < κ * m ^ 4 := by
    intro m hm y hy
    have h1 : ‖y‖ < 1 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖y‖ < κ * m ^ 4 / 2 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
    linarith [hup y (hy.trans_le (min_le_left _ _))]
  refine ⟨fun ε hε => ?_, ?_⟩
  · set m := min ε r with hm
    have hm0 : 0 < m := lt_min hε hr
    refine ⟨min r (min 1 (κ * m ^ 4 / 2)), by positivity, fun y hy k => ?_⟩
    rw [sub_zero] at hy ⊢
    exact ((hinv m hm0 (min_le_right _ _) y (hstart m hm0 y hy) k).1).trans_le (min_le_left _ _)
  · refine ⟨min r (min 1 (κ * r ^ 4 / 2)), by positivity, fun y hy => ?_⟩
    rw [sub_zero] at hy
    have hinvr := hinv r hr le_rfl y (hstart r hr y hy)
    set v : ℕ → ℝ := fun k => V (F^[k] y) with hv
    have hv0 : ∀ k, 0 ≤ v k := fun k =>
      le_trans (by positivity) (hlow (F^[k] y))
    have hstep : ∀ k, v (k + 1) ≤ v k - c * (v k / 2) ^ 4 := by
      intro k
      have hk := (hinvr k).1
      have hd := hdec _ hk
      have hu := hup _ hk
      simp only [hv]
      rw [Function.iterate_succ_apply']
      have hq : (V (F^[k] y) / 2) ^ 4 ≤ ‖F^[k] y‖ ^ 8 := by
        have h0 : 0 ≤ V (F^[k] y) / 2 := by linarith [hv0 k]
        calc (V (F^[k] y) / 2) ^ 4 ≤ (‖F^[k] y‖ ^ 2) ^ 4 :=
              pow_le_pow_left₀ h0 (by linarith) 4
          _ = ‖F^[k] y‖ ^ 8 := by ring
      nlinarith
    have hanti : Antitone v := antitone_nat_of_succ_le fun k => by
      have := hstep k; nlinarith [pow_nonneg (div_nonneg (hv0 k) two_pos.le) 4]
    have hsmall : ∀ η > 0, ∃ K, v K < η := by
      intro η hη
      by_contra h
      push Not at h
      have hdecr : ∀ K : ℕ, v K ≤ v 0 - K * (c * (η / 2) ^ 4) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have h1 := hstep K
          have h2 : (η / 2) ^ 4 ≤ (v K / 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith [h K]) 4
          push_cast
          nlinarith
      obtain ⟨K, hK⟩ := exists_nat_gt (v 0 / (c * (η / 2) ^ 4))
      have := hdecr K
      have hK' : v 0 < K * (c * (η / 2) ^ 4) := by
        rwa [div_lt_iff₀ (by positivity)] at hK
      linarith [hv0 K]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hsmall (κ * ε ^ 4) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [dist_zero_right]
    exact hbig ε hε _ ((hanti hn).trans_lt hK)

set_option maxHeartbeats 1000000 in
/-- **One step of the Lyapunov function at `ℓ₁ = 0`.** For `|μ| = 1`, `μ⁴ = 1`, `β > 0` and
`‖y‖ < 1/(11(1 + β))`, the map `F = rayFamily μ i (−β) 2` decreases
`V(y) = |Im(cplx y)²| + (β/16) ‖y‖⁴` by at least `(β²/8) ‖y‖⁸`: with `z = x₁ + i x₂`,
`J = Im z² = 2 x₁ x₂`, `a = 1 − β|z|⁴`, the image is `μ ((a − 2J) x₁ + i (a + 2J) x₂)`, so
`|J| ↦ |J| (a² − 4J²)` and `|F z| ≤ (a + 2|J|) |z|`. -/
@[tmio T, powerlib_foundation] theorem step_lyapunov_zero {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1) {β : ℝ} (hβ : 0 < β) {y : ℝ²} (hy : ‖y‖ < 1 / (11 * (1 + β))) :
    |(Map.cplx (rayFamily μ Complex.I (-β) 2 y) ^ 2).im| +
        β / 16 * ‖rayFamily μ Complex.I (-β) 2 y‖ ^ 4 ≤
      |(Map.cplx y ^ 2).im| + β / 16 * ‖y‖ ^ 4 - β ^ 2 / 8 * ‖y‖ ^ 8 := by
  set z := Map.cplx y with hz
  have hzn : ‖z‖ = ‖y‖ := Map.norm_cplx y
  set t := ‖y‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  set x₁ := z.re with hx₁
  set x₂ := z.im with hx₂
  have ht2 : t ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
    rw [← hzn, Complex.sq_norm, Complex.normSq_apply]; ring
  set J := 2 * x₁ * x₂ with hJ
  set a := 1 - β * t ^ 4 with ha
  -- the image in coordinates
  set w := z + Complex.I * (z ^ 2 * conj z - conj z ^ 3) + ((-β : ℝ) : ℂ) * z *
    ((t ^ (2 * 2) : ℝ) : ℂ) with hw
  have hwre : w.re = (a - 2 * J) * x₁ := by
    simp only [hw, ha, hJ, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im, pow_succ, pow_zero, one_mul,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← hx₁, ← hx₂]
    rw [show t * t * t * t = (t ^ 2) ^ 2 by ring, ht2]; ring
  have hwim : w.im = (a + 2 * J) * x₂ := by
    simp only [hw, ha, hJ, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im, pow_succ, pow_zero, one_mul,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← hx₁, ← hx₂]
    rw [show t * t * t * t = (t ^ 2) ^ 2 by ring, ht2]; ring
  have hF : Map.cplx (rayFamily μ Complex.I (-β) 2 y) = μ * w := by
    rw [rayFamily, Map.cplx_ofCplx]
  have hFn : ‖rayFamily μ Complex.I (-β) 2 y‖ = ‖w‖ := by
    rw [← Map.norm_cplx, hF, norm_mul, hμ, one_mul]
  have hμ2 : μ ^ 2 = 1 ∨ μ ^ 2 = -1 := by
    have : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hJw : |((μ * w) ^ 2).im| = |J| * |a ^ 2 - 4 * J ^ 2| := by
    have e : (w ^ 2).im = J * (a ^ 2 - 4 * J ^ 2) := by
      rw [pow_two, Complex.mul_im, hwre, hwim, hJ]; ring
    rw [mul_pow]
    rcases hμ2 with h | h
    · rw [h, one_mul, e, abs_mul]
    · rw [h, neg_one_mul, Complex.neg_im, abs_neg, e, abs_mul]
  have hz2 : (z ^ 2).im = J := by rw [pow_two, Complex.mul_im, hJ]; ring
  -- sizes
  have hr1 : 1 / (11 * (1 + β)) ≤ 1 / 11 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ht1 : t < 1 / 11 := hy.trans_le hr1
  have hβt : β * t ≤ 1 / 11 := by
    have h1 : t * (11 * (1 + β)) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hy
    nlinarith
  set s := t ^ 4 with hs
  have hs0 : 0 ≤ s := by positivity
  have hst : s ≤ t := by
    rw [hs]; exact pow_le_of_le_one ht0 (by linarith) (by norm_num)
  have hβs : β * s ≤ 1 / 11 := le_trans (mul_le_mul_of_nonneg_left hst hβ.le) hβt
  have hJt : |J| ≤ t ^ 2 := by
    rw [ht2, hJ, abs_le]; constructor <;> nlinarith [sq_nonneg (x₁ + x₂), sq_nonneg (x₁ - x₂)]
  set j := |J| with hj
  have hj0 : 0 ≤ j := abs_nonneg _
  have hj11 : j ≤ 1 / 11 := by nlinarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; nlinarith
  have hJ2 : J ^ 2 = j ^ 2 := (sq_abs J).symm
  have hpos : 0 ≤ a ^ 2 - 4 * J ^ 2 := by rw [hJ2]; nlinarith
  -- the norm of the image
  have hwn : ‖w‖ ^ 2 ≤ (a + 2 * j) ^ 2 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim, ht2]
    have hJa := neg_abs_le J
    have hJb := le_abs_self J
    have h1 : (a - 2 * J) ^ 2 ≤ (a + 2 * j) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h2 : (a + 2 * J) ^ 2 ≤ (a + 2 * j) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x₁),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg x₂)]
  have hwn4 : ‖w‖ ^ 4 ≤ (a + 2 * j) ^ 4 * s := by
    have := pow_le_pow_left₀ (sq_nonneg _) hwn 2
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ ((a + 2 * j) ^ 2 * t ^ 2) ^ 2 := this
      _ = (a + 2 * j) ^ 4 * s := by rw [hs]; ring
  -- the real inequality
  set e := 2 * j - β * s with he
  have hae : a + 2 * j = 1 + e := by rw [ha, he]; ring
  have he1 : e ≤ 1 := by rw [he]; nlinarith
  have he2 : -1 ≤ e := by rw [he]; nlinarith
  have hq : (1 + e) ^ 4 ≤ 1 + 4 * e + 11 * e ^ 2 := by
    have : (1 + e) ^ 4 - (1 + 4 * e + 11 * e ^ 2) = e ^ 2 * ((e + 5) * (e - 1)) := by ring
    have h0 : e ^ 2 * ((e + 5) * (e - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg e) (mul_nonpos_of_nonneg_of_nonpos
        (by linarith) (by linarith))
    linarith
  have he2' : e ^ 2 ≤ 8 * j ^ 2 + 2 * β ^ 2 * s ^ 2 := by
    rw [he]; nlinarith [sq_nonneg (2 * j + β * s)]
  have h1 : j * |a ^ 2 - 4 * J ^ 2| ≤ j * (1 - β * s) := by
    rw [abs_of_nonneg hpos]
    refine mul_le_mul_of_nonneg_left ?_ hj0
    nlinarith [sq_nonneg J]
  have h2 : β / 16 * ‖w‖ ^ 4 ≤ β / 16 * (s * (1 + 4 * e + 11 * (8 * j ^ 2 +
      2 * β ^ 2 * s ^ 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hae] at hwn4
    calc ‖w‖ ^ 4 ≤ (1 + e) ^ 4 * s := hwn4
      _ ≤ (1 + 4 * e + 11 * e ^ 2) * s := mul_le_mul_of_nonneg_right hq hs0
      _ = s * (1 + 4 * e + 11 * e ^ 2) := by ring
      _ ≤ s * (1 + 4 * e + 11 * (8 * j ^ 2 + 2 * β ^ 2 * s ^ 2)) := by gcongr
  have h3 : 11 / 2 * β * s * j ^ 2 ≤ β / 2 * s * j := by
    have h0 := mul_nonneg (mul_nonneg hβ.le hs0) hj0
    calc 11 / 2 * β * s * j ^ 2 = (β * s * j) * (11 / 2 * j) := by ring
      _ ≤ (β * s * j) * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = β / 2 * s * j := by ring
  have h4' : 11 / 8 * β ^ 3 * s ^ 3 ≤ β ^ 2 / 8 * s ^ 2 := by
    have h0 := mul_nonneg (sq_nonneg β) (sq_nonneg s)
    calc 11 / 8 * β ^ 3 * s ^ 3 = (β ^ 2 * s ^ 2) * (11 / 8 * (β * s)) := by ring
      _ ≤ (β ^ 2 * s ^ 2) * (1 / 8) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = β ^ 2 / 8 * s ^ 2 := by ring
  rw [hF, hJw, hFn, hz2, ← hj, show t ^ 8 = s ^ 2 by rw [hs]; ring]
  rw [he] at h2
  linear_combination h1 + h2 + h3 + h4'

/-- **The band `ℓ₁ = 0`, `|d| = |c₁| > 0`: a stable and an unstable family with the same
`nf14`.** For `|μ| = 1`, `μ⁴ = 1` and every real `σ`, the maps
`z ↦ μ (z + i (z² z̄ − z̄³) + σ z |z|⁴)` (`rayFamily μ i σ 2`) are exactly the normal form
`nf14 μ (iμ) (−iμ) (σμ) 0 0`: `c₁ = iμ`, `d = −iμ`, `ℓ₁ = Re(μ̄ c₁) = 0`, `|d| = |c₁| = 1`. They are
locally asymptotically stable for `σ < 0` (`V = |Im z²| + (|σ|/16) |z|⁴`, `step_lyapunov_zero`,
`las_of_quartic_lyapunov`) and unstable for `σ > 0` (`rayFamily_unstable`). -/
@[tmio T, powerlib_foundation] theorem resonance14_lyapunov_zero_examples {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (σ : ℝ) :
    (conj μ * (Complex.I * μ)).re = 0 ∧ ‖-(Complex.I * μ)‖ = ‖Complex.I * μ‖ ∧
      ‖Complex.I * μ‖ = 1 ∧
      (∀ x : ℝ², Map.cplx (rayFamily μ Complex.I σ 2 x) = StrongResonanceBoundary.nf14 μ
        (Complex.I * μ) (-(Complex.I * μ)) (σ * μ) 0 0 (Map.cplx x)) ∧
      (σ < 0 → Map.LocalAsymptoticStable (rayFamily μ Complex.I σ 2) 0) ∧
      (0 < σ → Map.Unstable (rayFamily μ Complex.I σ 2) 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  refine ⟨?_, norm_neg _, by rw [norm_mul, Complex.norm_I, hμ, one_mul], fun x => ?_,
    fun hσ => ?_, fun hσ => rayFamily_unstable hμ h4 _ hσ 2⟩
  · rw [show conj μ * (Complex.I * μ) = Complex.I * (μ * conj μ) by ring, hμc, mul_one,
      Complex.I_re]
  · rw [rayFamily, Map.cplx_ofCplx, StrongResonanceBoundary.nf14]
    have h : ((‖x‖ ^ (2 * 2) : ℝ) : ℂ) = (Map.cplx x * conj (Map.cplx x)) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Map.norm_cplx]; push_cast; ring
    rw [h]; ring
  · set β := -σ with hβ
    have hβ0 : 0 < β := by linarith
    have hσβ : σ = -β := by rw [hβ]; ring
    rw [hσβ]
    refine las_of_quartic_lyapunov (V := fun y => |(Map.cplx y ^ 2).im| + β / 16 * ‖y‖ ^ 4)
      (r := 1 / (11 * (1 + β))) (κ := β / 16) (c := β ^ 2 / 8) (by positivity) (by positivity)
      (by positivity) (fun y => by linarith [abs_nonneg (Map.cplx y ^ 2).im])
      (fun y hy => ?_) (fun y hy => step_lyapunov_zero hμ h4 hβ0 hy)
    have hr1 : 1 / (11 * (1 + β)) ≤ 1 / 11 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have ht1 : ‖y‖ < 1 / 11 := hy.trans_le hr1
    have hJ : |(Map.cplx y ^ 2).im| ≤ ‖y‖ ^ 2 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_pow, Map.norm_cplx]
    have hβt : β * ‖y‖ ≤ 1 := by
      have h1 : ‖y‖ * (11 * (1 + β)) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hy
      nlinarith [norm_nonneg y]
    have hy1 : ‖y‖ ≤ 1 := by linarith
    have h3 : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg y) hy1 (by norm_num)
    have h4' : β * ‖y‖ ^ 4 ≤ ‖y‖ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hβt (pow_nonneg (norm_nonneg y) 3)
      calc β * ‖y‖ ^ 4 = β * ‖y‖ * ‖y‖ ^ 3 := by ring
        _ ≤ 1 * ‖y‖ ^ 3 := this
        _ = ‖y‖ ^ 3 := one_mul _
    linarith [norm_nonneg y, sq_nonneg ‖y‖, mul_nonneg hβ0.le (norm_nonneg y)]

end LyapunovZero

end powerlib.Map.StrongResonanceDegenerate
