import theorem.Attributes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Invariant graphs over a parabolic base: `C²` up to the fixed point

A map of the half-plane `r > 0` of the skew form `(r, u) ↦ (r + r³ α (r, u), u + r² β (r, u))`
with `α (0, 0) < 0 < ∂ᵤβ (0, 0)` contracts the base parabolically (`r ↦ r − a r³`) and expands
the fibre (`u ↦ (1 + b r²) u`). An invariant continuous graph `u = φ (r)` through `(0, 0)` is
the fast set of such a map (the blow-up chart of the `1:4` strong resonance). This module proves
that `φ` is `C²` up to `r = 0` in a chart normalized to second order.

* **Parabolic orbits** (`orbit_sum_sq_tendsto`, `orbit_prod_tendsto_zero`): along
  `x n − K (x n)³ ≤ x (n+1) ≤ x n`, `1 / (x n)² ≤ 1 / (x 0)² + 8 K n`, so `∑ (x n)² = ∞` and
  `∏ (1 − c (x n)²) → 0`. **Growth** (`growth_nonpos`): a quantity bounded above that grows by
  `1 + c ρ²` wherever it is positive is `≤ 0`; **decay** (`decay_of_growth`):
  `|h (R r)| ≥ (1 + c r²) |h r| − M r^(e+2)` and `h` bounded give `|h r| ≤ (M / c) r^e`.
* **Expanding slopes** (`hasStrictDerivAt_of_expanding_slopes`): if the secant slopes satisfy
  `slope f y z ≈ G x (slope f (R y) (R z))` near the diagonal with contractions `G x` of factor
  `1 − c x²`, then `f` has a continuous strict derivative `D = G x (D ∘ R)`; no rates are used:
  the slopes are compared through `N` steps and `∏ (1 − c (xₙ)²) → 0`.
* **`C¹` of an invariant graph** (`graph_hasStrictDerivAt`): `q (ρ (r, q r)) = Φ (r, q r)` with
  a parabolic base, `1/2 ≤ ∂ᵣρ ≤ 1`, `|∂ᵥρ| ≤ ε r²`, `1 + c r² ≤ ∂ᵥΦ ≤ 2`, `|∂ᵣΦ| ≤ ε r²`,
  `10 ε ≤ c`, `|q| ≤ κ r`: a cone argument along pairs of orbits gives `|Δq| ≤ |Δr|` (a pair
  outside the cone keeps growing), and strict differentiability of `ρ`, `Φ` gives the
  approximate slope relation, so `q` is `C¹` and `q'` satisfies the differentiated relation.
* **`Cᵏ` up to `0`** (`contDiffOn_Ico_of_tendsto`): successive interior derivatives with limits
  `0` at `0⁺` give `Cᵏ` on `[0, η)` with zero `k`-jet within `[0, ∞)`.
* **The normalized chart** (**`parabolic_graph_contDiff_two_normalized`**): `α`, `β` of class
  `C³`, `α (0,0) < 0 < ∂ᵤβ (0,0)`, `β (·, 0)` with zero `2`-jet at `0`, `φ` continuous on
  `[0, r₁)` with `φ 0 = 0` and invariant on `(0, r₁)`. Then `φ` is `C²` on some `[0, η)` with
  `φ'(0) = φ''(0) = 0`. Proof: decay `|φ| ≤ C r³`; `graph_hasStrictDerivAt` for `φ`; decay
  `|φ'| ≤ C r²`; `graph_hasStrictDerivAt` for `φ'` in the Möbius chart
  `φ' (R r) = (∂ᵣΦ + ∂ᵥΦ v) / (∂ᵣρ + ∂ᵥρ v)` along the graph; decay `|φ''| ≤ C r`;
  `contDiffOn_Ico_of_tendsto`.

Scope.
* The chart is normalized: the fibre map is `u + r² β` and `β (·, 0)` vanishes to order `2`
  (`theorem/Map/ParabolicChartNormalize.lean` reaches this form from a general chart).
  Loss: `C³` data give a `C²` graph.
* `Cᴺ` for `N ≥ 3` (`C^{N+1}` data, `β (·, 0)` vanishing to order `N`) and `C^∞`: the jet
  prolongation of the chart in `theorem/Map/ParabolicJet.lean` and
  `theorem/Map/ParabolicInvariantGraphHigher.lean` (`parabolic_graph_contDiff_normalized`,
  `parabolic_graph_smooth_normalized`).
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (higher regularity of the `1:4` fast curve), the general-remainder gap
left by `theorem/Map/StrongResonanceFastCurveSmooth.lean`; Baldomá, Fontich and Martín,
*Invariant manifolds of parabolic fixed points*, J. Differential Equations 268 (2020); Hirsch,
Pugh and Shub, *Invariant Manifolds*, Lecture Notes in Math. 583 (1977), the `Cʳ` section theorem.

Results.
* `orbit_sum_sq_tendsto`, `orbit_prod_tendsto_zero` — parabolic orbits; `orbit_pos_inv_sq`,
  `one_add_sum_le_prod` (private).
* `growth_nonpos`, `decay_of_growth` — growth and decay along a parabolic base.
* `slopeComp` — the composition of slope maps (definition); `slopeComp_lip`, `prod_le_one_of`,
  `slopeComp_tele`, `iterate_mem_cont` (private).
* `hasStrictDerivAt_of_expanding_slopes` — expanding slopes give a continuous strict derivative.
* `clm_pair`, `segment_mvt` — linear forms and the mean value theorem on `ℝ × ℝ`;
  `cubic_mono`, `clamp_lip` (private).
* `graph_hasStrictDerivAt` — `C¹` of an invariant graph over a parabolic base.
* `contDiffOn_Ico_of_tendsto` — `Cᵏ` up to `0`.
* `pr`, `pv` — partial derivatives on `ℝ × ℝ` (definitions); `hasDerivAt_pr`, `hasDerivAt_pv`,
  `hasDerivAt_graph`, `contDiff_pr`, `contDiff_pv`, `chart_partials` — their calculus.
* `normalized_box` — local bounds in a normalized chart; `mvt0`, `list_bound`, `amul`,
  `abs_sub_le_sum`, `contDiffOn_one_of_strict`, `tendsto_of_pow_bound` (private).
* `abs_le_of_sum`, `abs_cmul`, `est_lvl0`, `est_coef`, `est_den`, `est_pr`, `est_pv` — the
  elementary estimates of the two levels (private).
* **`parabolic_graph_contDiff_two_normalized`** — the invariant graph is `C²` up to `0`.

Corrections.
None: new module.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Set

namespace powerlib.Map.ParabolicInvariantGraph

/-- `|a − b| ≤ |a| + |b|`. -/
@[tmio T, powerlib_foundation] private theorem abs_sub_le_sum (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b)
  rwa [← sub_eq_add_neg, abs_neg] at this

/-! ### Parabolic orbits -/

/-- Along `x n − K (x n)³ ≤ x (n+1) ≤ x n` from `0 < x 0 < η`, `K η² ≤ 1/4`: the orbit stays in
`(0, η)` and `1 / (x n)² ≤ 1 / (x 0)² + 8 K n`. -/
@[tmio T, powerlib_foundation] private theorem orbit_pos_inv_sq {x : ℕ → ℝ} {K η : ℝ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (h0 : 0 < x 0) (hη : x 0 < η)
    (hle : ∀ n, x (n + 1) ≤ x n) (hlo : ∀ n, x n - K * x n ^ 3 ≤ x (n + 1)) (n : ℕ) :
    0 < x n ∧ x n < η ∧ 1 / x n ^ 2 ≤ 1 / x 0 ^ 2 + 8 * K * n := by
  induction n with
  | zero => simp [h0, hη]
  | succ n ih =>
    obtain ⟨hp, hlt, hinv⟩ := ih
    have hKx : K * x n ^ 2 ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hlt.le 2) hK) hKη
    have hhalf : x n / 2 ≤ x (n + 1) := by nlinarith [hlo n]
    have hp' : 0 < x (n + 1) := by linarith
    refine ⟨hp', lt_of_le_of_lt (hle n) hlt, ?_⟩
    have key : 1 / x (n + 1) ^ 2 ≤ 1 / x n ^ 2 + 8 * K := by
      rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : x n - x (n + 1) ≤ K * x n ^ 3 := by linarith [hlo n]
      have h2 : (x n - x (n + 1)) * (x n + x (n + 1)) ≤ K * x n ^ 3 * (2 * x n) := by
        have hab : 0 ≤ x n - x (n + 1) := by linarith [hle n]
        calc (x n - x (n + 1)) * (x n + x (n + 1)) ≤ (K * x n ^ 3) * (x n + x (n + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
          _ ≤ (K * x n ^ 3) * (2 * x n) :=
              mul_le_mul_of_nonneg_left (by linarith [hle n]) (by positivity)
      have h3 : x n ^ 2 ≤ 4 * x (n + 1) ^ 2 := by nlinarith
      have h4 : 0 ≤ K * x n ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    push_cast
    linarith
/-- Along a parabolic orbit, `∑ (x n)²` diverges. -/
@[tmio T, powerlib_foundation] theorem orbit_sum_sq_tendsto {x : ℕ → ℝ} {K η : ℝ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (h0 : 0 < x 0) (hη : x 0 < η)
    (hle : ∀ n, x (n + 1) ≤ x n) (hlo : ∀ n, x n - K * x n ^ 3 ≤ x (n + 1)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, x n ^ 2) atTop atTop := by
  set M := 1 / x 0 ^ 2 + 8 * K with hM
  have hMpos : 0 < M := by positivity
  have hlow : ∀ n : ℕ, (1 / M) * (1 / ((n : ℝ) + 1)) ≤ x n ^ 2 := by
    intro n
    obtain ⟨hp, -, hinv⟩ := orbit_pos_inv_sq hK hKη h0 hη hle hlo n
    have hle' : 1 / x n ^ 2 ≤ M * ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      have : 0 ≤ 1 / x 0 ^ 2 := by positivity
      nlinarith
    rw [one_div_mul_one_div]
    exact (one_div_le (by positivity) (by positivity)).2 hle'
  have ht : Tendsto (fun N => ∑ n ∈ Finset.range N, (1 / M) * (1 / ((n : ℝ) + 1))) atTop atTop := by
    simp_rw [← Finset.mul_sum]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono (fun N => Finset.sum_le_sum fun n _ => hlow n) ht

/-- `1 + c ∑ (x n)² ≤ ∏ (1 + c (x n)²)`. -/
@[tmio T, powerlib_foundation] private theorem one_add_sum_le_prod (x : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (N : ℕ) :
    1 + c * ∑ n ∈ Finset.range N, x n ^ 2 ≤ ∏ n ∈ Finset.range N, (1 + c * x n ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ c * x N ^ 2 := by positivity
    have h2 : 0 ≤ c * ∑ n ∈ Finset.range N, x n ^ 2 :=
      mul_nonneg hc (Finset.sum_nonneg fun n _ => sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + c * x N ^ 2), mul_nonneg h2 h1]

/-- Along a parabolic orbit with `c (x n)² ≤ 1`: `∏ (1 − c (x n)²) → 0`. -/
@[tmio T, powerlib_foundation] theorem orbit_prod_tendsto_zero {x : ℕ → ℝ} {K η c : ℝ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (hc : 0 < c) (hcη : c * η ^ 2 ≤ 1)
    (h0 : 0 < x 0) (hη : x 0 < η)
    (hle : ∀ n, x (n + 1) ≤ x n) (hlo : ∀ n, x n - K * x n ^ 3 ≤ x (n + 1)) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) atTop (𝓝 0) := by
  have hx := orbit_pos_inv_sq hK hKη h0 hη hle hlo
  have ht01 : ∀ n, 0 ≤ 1 - c * x n ^ 2 ∧ 1 - c * x n ^ 2 ≤ 1 := by
    intro n
    obtain ⟨hp, hlt, -⟩ := hx n
    have : c * x n ^ 2 ≤ c * η ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hlt.le 2) hc.le
    constructor <;> nlinarith [sq_nonneg (x n)]
  have hprod : ∀ N, (∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) *
      ∏ n ∈ Finset.range N, (1 + c * x n ^ 2) ≤ 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hA : 0 ≤ ∏ n ∈ Finset.range N, (1 - c * x n ^ 2) :=
        Finset.prod_nonneg fun n _ => (ht01 n).1
      have hB : 0 ≤ ∏ n ∈ Finset.range N, (1 + c * x n ^ 2) :=
        Finset.prod_nonneg fun n _ => by positivity
      have h1 : (1 - c * x N ^ 2) * (1 + c * x N ^ 2) ≤ 1 := by nlinarith [sq_nonneg (c * x N ^ 2)]
      have h2 : 0 ≤ (1 - c * x N ^ 2) * (1 + c * x N ^ 2) := mul_nonneg (ht01 N).1 (by positivity)
      calc (∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) * (1 - c * x N ^ 2) *
            ((∏ n ∈ Finset.range N, (1 + c * x n ^ 2)) * (1 + c * x N ^ 2))
          = ((∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) *
              ∏ n ∈ Finset.range N, (1 + c * x n ^ 2)) *
              ((1 - c * x N ^ 2) * (1 + c * x N ^ 2)) := by ring
        _ ≤ 1 * 1 := mul_le_mul ih h1 h2 zero_le_one
        _ = 1 := by ring
  have hS := orbit_sum_sq_tendsto hK hKη h0 hη hle hlo
  have hP : Tendsto (fun N => 1 + c * ∑ n ∈ Finset.range N, x n ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun N => by linarith) (hS.const_mul_atTop hc)
  have hinv : Tendsto (fun N => (1 + c * ∑ n ∈ Finset.range N, x n ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun N => Finset.prod_nonneg fun n _ => (ht01 n).1) (fun N => ?_)
  have hpos : 0 < 1 + c * ∑ n ∈ Finset.range N, x n ^ 2 :=
    by have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range N) => sq_nonneg (x n)); positivity
  have hle2 := one_add_sum_le_prod x hc.le N
  have hA : 0 ≤ ∏ n ∈ Finset.range N, (1 - c * x n ^ 2) :=
    Finset.prod_nonneg fun n _ => (ht01 n).1
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  calc (∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) * (1 + c * ∑ n ∈ Finset.range N, x n ^ 2)
      ≤ (∏ n ∈ Finset.range N, (1 - c * x n ^ 2)) * ∏ n ∈ Finset.range N, (1 + c * x n ^ 2) :=
        mul_le_mul_of_nonneg_left hle2 hA
    _ ≤ 1 := hprod N

/-- **Growth along parabolic orbits.** If `V` grows by the factor `1 + c ρ²` wherever it is
positive, along a map `T` whose radius `ρ` decreases at most parabolically, and `V` is bounded
above, then `V ≤ 0`. -/
@[tmio T, powerlib_foundation] theorem growth_nonpos {X : Type*} (T : X → X) (P : X → Prop)
    (ρ V : X → ℝ) {c K η B : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4)
    (hP : ∀ p, P p → P (T p)) (hρ : ∀ p, P p → 0 < ρ p ∧ ρ p < η)
    (hρle : ∀ p, P p → ρ (T p) ≤ ρ p) (hρlo : ∀ p, P p → ρ p - K * ρ p ^ 3 ≤ ρ (T p))
    (hV : ∀ p, P p → 0 < V p → (1 + c * ρ p ^ 2) * V p ≤ V (T p))
    (hB : ∀ p, P p → V p ≤ B) : ∀ p, P p → V p ≤ 0 := by
  intro p hp
  by_contra hpos
  push Not at hpos
  set x : ℕ → ℝ := fun n => ρ (T^[n] p) with hx
  have hPn : ∀ n, P (T^[n] p) := by
    intro n
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hP _ ih
  have hgrow : ∀ N, V p * ∏ n ∈ Finset.range N, (1 + c * x n ^ 2) ≤ V (T^[N] p) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Function.iterate_succ_apply']
      have hvpos : 0 < V (T^[N] p) :=
        lt_of_lt_of_le (mul_pos hpos (Finset.prod_pos fun n _ => by positivity)) ih
      have := hV _ (hPn N) hvpos
      calc V p * ((∏ n ∈ Finset.range N, (1 + c * x n ^ 2)) * (1 + c * x N ^ 2))
          = (V p * ∏ n ∈ Finset.range N, (1 + c * x n ^ 2)) * (1 + c * x N ^ 2) := by ring
        _ ≤ V (T^[N] p) * (1 + c * x N ^ 2) := mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (1 + c * ρ (T^[N] p) ^ 2) * V (T^[N] p) := by rw [hx]; ring
        _ ≤ _ := this
  have hS := orbit_sum_sq_tendsto (x := x) hK hKη (hρ _ hp).1 (hρ _ hp).2
    (fun n => by simp only [hx, Function.iterate_succ_apply']; exact hρle _ (hPn n))
    (fun n => by simp only [hx, Function.iterate_succ_apply']; exact hρlo _ (hPn n))
  have hT : Tendsto (fun N => V p * (c * ∑ n ∈ Finset.range N, x n ^ 2)) atTop atTop :=
    (hS.const_mul_atTop hc).const_mul_atTop hpos
  obtain ⟨N, hN⟩ := (hT.eventually_gt_atTop B).exists
  have h1 := hgrow N
  have h2 := one_add_sum_le_prod x hc.le N
  have h3 := hB _ (hPn N)
  nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]

/-- **Decay along a parabolic base.** If `|h (R r)| ≥ (1 + c r²) |h r| − M r^(e+2)` on `(0, η)`
for a parabolic base map `R` and `h` is bounded, then `|h r| ≤ (M / c) r^e`. -/
@[tmio T, powerlib_foundation] theorem decay_of_growth {h R : ℝ → ℝ} {η K c M B : ℝ} (e : ℕ)
    (hc : 0 < c) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (hM : 0 ≤ M)
    (hRI : ∀ r ∈ Ioo 0 η, R r ∈ Ioo 0 η) (hRle : ∀ r ∈ Ioo 0 η, R r ≤ r)
    (hRlo : ∀ r ∈ Ioo 0 η, r - K * r ^ 3 ≤ R r) (hB : ∀ r ∈ Ioo 0 η, |h r| ≤ B)
    (hgr : ∀ r ∈ Ioo 0 η, (1 + c * r ^ 2) * |h r| - M * r ^ (e + 2) ≤ |h (R r)|) :
    ∀ r ∈ Ioo 0 η, |h r| ≤ M / c * r ^ e := by
  have key := growth_nonpos R (· ∈ Ioo 0 η) id (fun r => |h r| - M / c * r ^ e) (B := B) hc hK
    hKη hRI (fun p hp => hp) hRle hRlo ?_ ?_
  · intro r hr
    linarith [key r hr]
  · intro r hr _
    have h1 := hgr r hr
    have h2 : M / c * R r ^ e ≤ M / c * r ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hRI r hr).1.le (hRle r hr) e) (by positivity)
    have h3 : M / c * r ^ e * (c * r ^ 2) = M * r ^ (e + 2) := by field_simp; ring
    simp only [id]
    nlinarith
  · intro r hr
    have h1 := hB r hr
    have h2 : 0 ≤ M / c * r ^ e := by have := hr.1; positivity
    linarith

/-! ### Secant slopes contracted along the base -/

/-- The composition `G (x 0) ∘ ⋯ ∘ G (x (n − 1))`. -/
def slopeComp (G : ℝ → ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => fun t => slopeComp G x n (G (x n) t)

@[tmio T, powerlib_foundation] private theorem slopeComp_lip {G : ℝ → ℝ → ℝ} {x : ℕ → ℝ}
    {c : ℝ} (hcontr : ∀ n s t, |G (x n) s - G (x n) t| ≤ (1 - c * x n ^ 2) * |s - t|)
    (h01 : ∀ n, 0 ≤ 1 - c * x n ^ 2) (n : ℕ) (s t : ℝ) :
    |slopeComp G x n s - slopeComp G x n t| ≤
      (∏ m ∈ Finset.range n, (1 - c * x m ^ 2)) * |s - t| := by
  induction n generalizing s t with
  | zero => simp [slopeComp]
  | succ n ih =>
    simp only [slopeComp, Finset.prod_range_succ]
    calc |slopeComp G x n (G (x n) s) - slopeComp G x n (G (x n) t)|
        ≤ (∏ m ∈ Finset.range n, (1 - c * x m ^ 2)) * |G (x n) s - G (x n) t| := ih _ _
      _ ≤ (∏ m ∈ Finset.range n, (1 - c * x m ^ 2)) * ((1 - c * x n ^ 2) * |s - t|) :=
          mul_le_mul_of_nonneg_left (hcontr n s t) (Finset.prod_nonneg fun m _ => h01 m)
      _ = _ := by ring

@[tmio T, powerlib_foundation] private theorem prod_le_one_of {x : ℕ → ℝ} {c : ℝ}
    (h01 : ∀ n, 0 ≤ 1 - c * x n ^ 2 ∧ 1 - c * x n ^ 2 ≤ 1) (n : ℕ) :
    0 ≤ ∏ m ∈ Finset.range n, (1 - c * x m ^ 2) ∧ ∏ m ∈ Finset.range n, (1 - c * x m ^ 2) ≤ 1 :=
  ⟨Finset.prod_nonneg fun m _ => (h01 m).1, Finset.prod_le_one₀ (fun m _ => (h01 m).1)
    (fun m _ => (h01 m).2)⟩

/-- Telescoping: if `|s n − G (x n) (s (n+1))| ≤ e` for `n < N`, then
`|s 0 − slopeComp G x N (s N)| ≤ N e`. -/
@[tmio T, powerlib_foundation] private theorem slopeComp_tele {G : ℝ → ℝ → ℝ} {x s : ℕ → ℝ}
    {c e : ℝ} (hcontr : ∀ n s t, |G (x n) s - G (x n) t| ≤ (1 - c * x n ^ 2) * |s - t|)
    (h01 : ∀ n, 0 ≤ 1 - c * x n ^ 2 ∧ 1 - c * x n ^ 2 ≤ 1) (N : ℕ)
    (hs : ∀ n < N, |s n - G (x n) (s (n + 1))| ≤ e) :
    |s 0 - slopeComp G x N (s N)| ≤ N * e := by
  induction N with
  | zero => simp [slopeComp]
  | succ N ih =>
    have ih' := ih (fun n hn => hs n (by omega))
    have hl := slopeComp_lip hcontr (fun n => (h01 n).1) N (s N) (G (x N) (s (N + 1)))
    have hp := (prod_le_one_of h01 N).2
    have hsN := hs N (by omega)
    have he : 0 ≤ e := le_trans (abs_nonneg _) hsN
    simp only [slopeComp]
    push_cast
    calc |s 0 - slopeComp G x N (G (x N) (s (N + 1)))|
        ≤ |s 0 - slopeComp G x N (s N)| +
          |slopeComp G x N (s N) - slopeComp G x N (G (x N) (s (N + 1)))| := abs_sub_le _ _ _
      _ ≤ N * e + 1 * e := by
          gcongr
          exact le_trans hl (mul_le_mul hp hsN (abs_nonneg _) zero_le_one)
      _ = (N + 1) * e := by ring

/-- The iterates of a continuous self-map of `(0, η)` stay in `(0, η)` and are continuous. -/
@[tmio T, powerlib_foundation] private theorem iterate_mem_cont {R : ℝ → ℝ} {η : ℝ}
    (hRI : ∀ x ∈ Ioo 0 η, R x ∈ Ioo 0 η) (hRc : ContinuousOn R (Ioo 0 η)) (n : ℕ) :
    (∀ x ∈ Ioo 0 η, R^[n] x ∈ Ioo 0 η) ∧ ContinuousOn (R^[n]) (Ioo 0 η) := by
  induction n with
  | zero => exact ⟨fun x hx => hx, continuousOn_id⟩
  | succ n ih =>
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact hRI _ (ih.1 x hx)
    · rw [Function.iterate_succ']; exact hRc.comp ih.2 (fun x hx => ih.1 x hx)

set_option maxHeartbeats 4000000 in
/-- **Expanding slopes give a continuous strict derivative.** On `(0, η)`, let `R` be a
continuous parabolic base map and `f` be `L`-Lipschitz. If near every diagonal point `(x, x)`
the secant slopes satisfy `slope f y z ≈ G x (slope f (R y) (R z))` and each `G x` contracts by
`1 − c x²`, then `f` has a continuous strict derivative `D`, `|D| ≤ L`, and
`D x = G x (D (R x))`. No rates are needed. -/
@[tmio T, powerlib_foundation] theorem hasStrictDerivAt_of_expanding_slopes {f R : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {η K c L : ℝ} (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (hc : 0 < c)
    (hcη : c * η ^ 2 ≤ 1) (hL0 : 0 ≤ L)
    (hRI : ∀ x ∈ Ioo 0 η, R x ∈ Ioo 0 η) (hRc : ContinuousOn R (Ioo 0 η))
    (hRle : ∀ x ∈ Ioo 0 η, R x ≤ x) (hRlo : ∀ x ∈ Ioo 0 η, x - K * x ^ 3 ≤ R x)
    (hL : ∀ y ∈ Ioo 0 η, ∀ z ∈ Ioo 0 η, |f z - f y| ≤ L * |z - y|)
    (hcontr : ∀ x ∈ Ioo 0 η, ∀ s t, |G x s - G x t| ≤ (1 - c * x ^ 2) * |s - t|)
    (happ : ∀ x ∈ Ioo 0 η, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Ioo 0 η, ∀ z ∈ Ioo 0 η, y ≠ z →
      |y - x| < δ → |z - x| < δ →
        R y ≠ R z ∧ |slope f y z - G x (slope f (R y) (R z))| ≤ ε) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Ioo 0 η) ∧ (∀ x ∈ Ioo 0 η, HasStrictDerivAt f (D x) x) ∧
      (∀ x ∈ Ioo 0 η, |D x| ≤ L) ∧ ∀ x ∈ Ioo 0 η, D x = G x (D (R x)) := by
  set I := Ioo (0 : ℝ) η with hI
  have hslope : ∀ y ∈ I, ∀ z ∈ I, y ≠ z → |slope f y z| ≤ L := by
    intro y hy z hz hyz
    rw [slope_def_field, abs_div]
    have : 0 < |z - y| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hyz))
    rw [div_le_iff₀ this]
    exact hL y hy z hz
  have hit := iterate_mem_cont hRI hRc
  -- the orbit of a point
  have horb : ∀ x ∈ I, ∀ n, 0 ≤ 1 - c * (R^[n] x) ^ 2 ∧ 1 - c * (R^[n] x) ^ 2 ≤ 1 := by
    intro x hx n
    have hm := (hit n).1 x hx
    have : c * (R^[n] x) ^ 2 ≤ c * η ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.le hm.2.le 2) hc.le
    constructor <;> nlinarith [sq_nonneg (R^[n] x)]
  have hΛ : ∀ x ∈ I, Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - c * (R^[n] x) ^ 2)) atTop
      (𝓝 0) := by
    intro x hx
    exact orbit_prod_tendsto_zero (x := fun n => R^[n] x) hK hKη hc hcη hx.1 hx.2
      (fun n => by simp only [Function.iterate_succ_apply']; exact hRle _ ((hit n).1 x hx))
      (fun n => by simp only [Function.iterate_succ_apply']; exact hRlo _ ((hit n).1 x hx))
  -- closeness of iterates
  have hclose : ∀ x ∈ I, ∀ (d : ℕ → ℝ), (∀ n, 0 < d n) → ∀ N, ∃ δ > 0, ∀ w ∈ I,
      |w - x| < δ → ∀ n ≤ N, |R^[n] w - R^[n] x| < d n := by
    intro x hx d hd N
    induction N with
    | zero => exact ⟨d 0, hd 0, fun w _ hw n hn => by
        rw [Nat.le_zero.1 hn]; simpa using hw⟩
    | succ N ih =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih
      have hca : ContinuousAt (R^[N + 1]) x := (hit (N + 1)).2.continuousAt (isOpen_Ioo.mem_nhds hx)
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hca (d (N + 1)) (hd (N + 1))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw hwx n hn => ?_⟩
      rcases Nat.lt_or_ge n (N + 1) with h | h
      · exact h₁ w hw (lt_of_lt_of_le hwx (min_le_left _ _)) n (by omega)
      · have : n = N + 1 := by omega
        subst this
        have := h₂ (x := w) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hwx (min_le_right _ _))
        rwa [Real.dist_eq] at this
  -- uniform Cauchy property of the slopes near the diagonal
  have hC : ∀ x ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ I, ∀ z ∈ I, ∀ y' ∈ I, ∀ z' ∈ I, y ≠ z → y' ≠ z' →
      |y - x| < δ → |z - x| < δ → |y' - x| < δ → |z' - x| < δ →
        |slope f y z - slope f y' z'| ≤ ε := by
    intro x hx ε hε
    obtain ⟨N, hN⟩ := ((hΛ x hx).eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / (2 * (2 * L + 1))))).exists
    set xs : ℕ → ℝ := fun n => R^[n] x with hxs
    set e := ε / (4 * (N + 1)) with he
    have hepos : 0 < e := by positivity
    have hδn : ∀ n, ∃ δ > 0, ∀ y ∈ I, ∀ z ∈ I, y ≠ z → |y - xs n| < δ → |z - xs n| < δ →
        R y ≠ R z ∧ |slope f y z - G (xs n) (slope f (R y) (R z))| ≤ e :=
      fun n => happ (xs n) ((hit n).1 x hx) e hepos
    choose d hdpos hdprop using hδn
    obtain ⟨δ, hδ, hδp⟩ := hclose x hx d hdpos N
    refine ⟨δ, hδ, ?_⟩
    -- the slope chain of a pair
    have hchain : ∀ y ∈ I, ∀ z ∈ I, y ≠ z → |y - x| < δ → |z - x| < δ →
        |slope f y z - slopeComp G xs N (slope f (R^[N] y) (R^[N] z))| ≤ N * e ∧
          R^[N] y ≠ R^[N] z := by
      intro y hy z hz hyz hyx hzx
      have hne : ∀ n ≤ N, R^[n] y ≠ R^[n] z := by
        intro n hn
        induction n with
        | zero => simpa using hyz
        | succ n ih =>
          have h1 := ih (by omega)
          have := (hdprop n _ ((hit n).1 y hy) _ ((hit n).1 z hz) h1
            (hδp y hy hyx n (by omega)) (hδp z hz hzx n (by omega))).1
          simpa [Function.iterate_succ_apply'] using this
      refine ⟨?_, hne N le_rfl⟩
      have := slopeComp_tele (G := G) (x := xs) (s := fun n => slope f (R^[n] y) (R^[n] z))
        (c := c) (e := e) (fun n s t => hcontr _ ((hit n).1 x hx) s t) (fun n => horb x hx n) N
        (fun n hn => by
          have := (hdprop n _ ((hit n).1 y hy) _ ((hit n).1 z hz) (hne n hn.le)
            (hδp y hy hyx n hn.le) (hδp z hz hzx n hn.le)).2
          simpa [Function.iterate_succ_apply'] using this)
      simpa using this
    intro y hy z hz y' hy' z' hz' hyz hyz' hyx hzx hyx' hzx'
    obtain ⟨h1, hn1⟩ := hchain y hy z hz hyz hyx hzx
    obtain ⟨h2, hn2⟩ := hchain y' hy' z' hz' hyz' hyx' hzx'
    have hl := slopeComp_lip (G := G) (x := xs) (c := c)
      (fun n s t => hcontr _ ((hit n).1 x hx) s t)
      (fun n => (horb x hx n).1) N (slope f (R^[N] y) (R^[N] z)) (slope f (R^[N] y') (R^[N] z'))
    have hb1 := hslope _ ((hit N).1 y hy) _ ((hit N).1 z hz) hn1
    have hb2 := hslope _ ((hit N).1 y' hy') _ ((hit N).1 z' hz') hn2
    have hd12 : |slope f (R^[N] y) (R^[N] z) - slope f (R^[N] y') (R^[N] z')| ≤ 2 * L + 1 := by
      have := abs_sub_le_sum (slope f (R^[N] y) (R^[N] z)) (slope f (R^[N] y') (R^[N] z'))
      linarith
    have hP0 := (prod_le_one_of (fun n => horb x hx n) N).1
    have hNe : (N : ℝ) * e = ε / 4 * (N / (N + 1)) := by rw [he]; field_simp
    have hNe' : (N : ℝ) * e ≤ ε / 4 := by
      rw [hNe]
      have : (N : ℝ) / (N + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    have hlast : (∏ n ∈ Finset.range N, (1 - c * xs n ^ 2)) *
        |slope f (R^[N] y) (R^[N] z) - slope f (R^[N] y') (R^[N] z')| ≤ ε / 2 := by
      calc _ ≤ (∏ n ∈ Finset.range N, (1 - c * xs n ^ 2)) * (2 * L + 1) :=
            mul_le_mul_of_nonneg_left hd12 hP0
        _ ≤ ε / (2 * (2 * L + 1)) * (2 * L + 1) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt hN) (by linarith)
        _ = ε / 2 := by field_simp
    calc |slope f y z - slope f y' z'|
        ≤ |slope f y z - slopeComp G xs N (slope f (R^[N] y) (R^[N] z))| +
          |slopeComp G xs N (slope f (R^[N] y) (R^[N] z)) -
            slopeComp G xs N (slope f (R^[N] y') (R^[N] z'))| +
          |slopeComp G xs N (slope f (R^[N] y') (R^[N] z')) - slope f y' z'| := by
          have := abs_sub_le (slope f y z) (slopeComp G xs N (slope f (R^[N] y) (R^[N] z)))
            (slope f y' z')
          have := abs_sub_le (slopeComp G xs N (slope f (R^[N] y) (R^[N] z)))
            (slopeComp G xs N (slope f (R^[N] y') (R^[N] z'))) (slope f y' z')
          linarith
      _ ≤ ε / 4 + ε / 2 + ε / 4 := by
          rw [abs_sub_comm (slopeComp G xs N _) (slope f y' z')]
          gcongr
          · linarith
          · exact le_trans hl hlast
          · linarith
      _ = ε := by ring
  -- existence of the limit of the slopes at each point
  have hex : ∀ x ∈ I, ∃ L₀, |L₀| ≤ L ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ I, ∀ z ∈ I, y ≠ z →
      |y - x| < δ → |z - x| < δ → |slope f y z - L₀| ≤ ε := by
    intro x hx
    set d := (η - x) / 2 with hd
    have hdpos : 0 < d := by have := hx.2; rw [hd]; linarith
    have hpt : ∀ k : ℕ, x + d / (k + 1) ∈ I ∧ x ≠ x + d / (k + 1) ∧
        |x + d / (k + 1) - x| = d / (k + 1) := by
      intro k
      have hk : 0 < d / ((k : ℝ) + 1) := by positivity
      have hk' : d / ((k : ℝ) + 1) ≤ d :=
        div_le_self hdpos.le (by linarith [k.cast_nonneg (α := ℝ)])
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos hk]
    set u : ℕ → ℝ := fun k => slope f x (x + d / (k + 1)) with hu
    have hsmall : ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, d / ((k : ℝ) + 1) < δ := by
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / d)
      refine ⟨N, fun k hk => ?_⟩
      have hk : (N : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
      calc d / ((k : ℝ) + 1) ≤ d / ((N : ℝ) + 1) :=
            div_le_div_of_nonneg_left hdpos.le (by positivity) hk
        _ = d * (1 / ((N : ℝ) + 1)) := by ring
        _ < d * (δ / d) := mul_lt_mul_of_pos_left hN hdpos
        _ = δ := by field_simp
    have hcs : CauchySeq u := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨δ, hδ, hδp⟩ := hC x hx (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := hsmall δ hδ
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h := hδp x hx _ (hpt n).1 x hx _ (hpt N).1 (hpt n).2.1 (hpt N).2.1 (by simpa using hδ)
        (by rw [(hpt n).2.2]; exact hN n hn) (by simpa using hδ)
        (by rw [(hpt N).2.2]; exact hN N le_rfl)
      linarith
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨L₀, ?_, ?_⟩
    · have : ∀ k, |u k| ≤ L := fun k => hslope x hx _ (hpt k).1 (hpt k).2.1
      exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hL₀) (Eventually.of_forall this)
    · intro ε hε
      obtain ⟨δ, hδ, hδp⟩ := hC x hx ε hε
      refine ⟨δ, hδ, fun y hy z hz hyz hyx hzx => ?_⟩
      obtain ⟨N, hN⟩ := hsmall δ hδ
      have hlim : Tendsto (fun k => |slope f y z - u k|) atTop (𝓝 (|slope f y z - L₀|)) :=
        (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hL₀)
      refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
      exact hδp y hy z hz x hx _ (hpt k).1 hyz (hpt k).2.1 hyx hzx (by simpa using hδ)
        (by rw [(hpt k).2.2]; exact hN k hk)
  classical
  set D : ℝ → ℝ := fun x => if hx : x ∈ I then Classical.choose (hex x hx) else 0 with hDdef
  have hD : ∀ x ∈ I, |D x| ≤ L ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ I, ∀ z ∈ I, y ≠ z →
      |y - x| < δ → |z - x| < δ → |slope f y z - D x| ≤ ε := by
    intro x hx
    simp only [hDdef, hx, ↓reduceDIte]
    exact Classical.choose_spec (hex x hx)
  -- a pair near any point
  have hpair : ∀ x ∈ I, ∀ δ > 0, ∃ t, 0 < t ∧ t < δ ∧ x + t ∈ I := by
    intro x hx δ hδ
    refine ⟨min (δ / 2) ((η - x) / 2), lt_min (by positivity) (by linarith [hx.2]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), ⟨?_, ?_⟩⟩
    · have : 0 < min (δ / 2) ((η - x) / 2) := lt_min (by positivity) (by linarith [hx.2])
      linarith [hx.1]
    · have := min_le_right (δ / 2) ((η - x) / 2)
      linarith [hx.2]
  refine ⟨D, ?_, ?_, fun x hx => (hD x hx).1, ?_⟩
  · -- continuity
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδp⟩ := (hD x hx).2 (ε / 3) (by positivity)
    refine ⟨δ / 2, by positivity, fun x' hx' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    obtain ⟨δ', hδ', hδp'⟩ := (hD x' hx').2 (ε / 3) (by positivity)
    obtain ⟨t, ht0, htδ, htI⟩ := hpair x' hx' (min δ' (δ / 2)) (lt_min hδ' (by positivity))
    have h1 := hδp' x' hx' (x' + t) htI (by linarith) (by simpa using hδ')
      (by rw [add_sub_cancel_left, abs_of_pos ht0]; exact lt_of_lt_of_le htδ (min_le_left _ _))
    have h2 := hδp x' hx' (x' + t) htI (by linarith) (by linarith [abs_lt.1 hdist])
      (by
        have := lt_of_lt_of_le htδ (min_le_right _ _)
        rw [abs_lt] at hdist ⊢; constructor <;> linarith)
    calc |D x' - D x| ≤ |slope f x' (x' + t) - D x'| + |slope f x' (x' + t) - D x| := by
          have := abs_sub_le (D x') (slope f x' (x' + t)) (D x)
          rw [abs_sub_comm (D x') (slope f x' (x' + t))] at this
          linarith
      _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
      _ < ε := by linarith
  · -- strict derivative
    intro x hx
    rw [HasStrictDerivAt, hasDerivAtFilter_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    obtain ⟨δ, hδ, hδp⟩ := (hD x hx).2 ε hε
    have hU : Ioo (x - δ) (x + δ) ∩ I ∈ 𝓝 x :=
      (isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, hx⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, x), p.1 ∈ Ioo (x - δ) (x + δ) ∩ I ∧
        p.2 ∈ Ioo (x - δ) (x + δ) ∩ I :=
      ((continuous_fst.tendsto (x, x)).eventually hU).and
        ((continuous_snd.tendsto (x, x)).eventually hU)
    filter_upwards [hev] with p hp
    obtain ⟨⟨hp1, hp1I⟩, ⟨hp2, hp2I⟩⟩ := hp
    by_cases heq : p.1 = p.2
    · simp [heq]
    · have hne : p.2 ≠ p.1 := Ne.symm heq
      have hs := hδp p.2 hp2I p.1 hp1I hne (by rw [abs_lt]; constructor <;> linarith [hp2.1, hp2.2])
        (by rw [abs_lt]; constructor <;> linarith [hp1.1, hp1.2])
      rw [slope_def_field] at hs
      have hd : p.1 - p.2 ≠ 0 := sub_ne_zero.2 heq
      have : f p.1 - f p.2 - (p.1 - p.2) • D x =
          (p.1 - p.2) * ((f p.1 - f p.2) / (p.1 - p.2) - D x) := by
        rw [smul_eq_mul]; field_simp
      rw [this, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  · -- the diagonal equation
    intro x hx
    have hRx := hRI x hx
    have key : ∀ ε > 0, |D x - G x (D (R x))| ≤ 3 * ε := by
      intro ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := (hD x hx).2 ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := (hD (R x) hRx).2 ε hε
      obtain ⟨δ₃, hδ₃, h₃⟩ := happ x hx ε hε
      obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.continuousAt_iff.1
        (hRc.continuousAt (isOpen_Ioo.mem_nhds hx)) δ₂ hδ₂
      obtain ⟨t, ht0, htδ, htI⟩ := hpair x hx (min (min δ₁ δ₃) δ₄)
        (lt_min (lt_min hδ₁ hδ₃) hδ₄)
      have hne : x ≠ x + t := by linarith
      have hxt : |x + t - x| = t := by rw [add_sub_cancel_left, abs_of_pos ht0]
      have ht1 : t < δ₁ := lt_of_lt_of_le htδ (le_trans (min_le_left _ _) (min_le_left _ _))
      have ht3 : t < δ₃ := lt_of_lt_of_le htδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have ht4 : t < δ₄ := lt_of_lt_of_le htδ (min_le_right _ _)
      obtain ⟨hRne, hap⟩ := h₃ x hx (x + t) htI hne (by simpa using hδ₃) (by rw [hxt]; exact ht3)
      have hb1 := h₁ x hx (x + t) htI hne (by simpa using hδ₁) (by rw [hxt]; exact ht1)
      have hR1 : |R x - R x| < δ₂ := by simpa using hδ₂
      have hR2 : |R (x + t) - R x| < δ₂ := by
        have := h₄ (x := x + t) (by rw [Real.dist_eq, hxt]; exact ht4)
        rwa [Real.dist_eq] at this
      have hb2 := h₂ (R x) hRx (R (x + t)) (hRI _ htI) hRne hR1 hR2
      have hcx := hcontr x hx (slope f (R x) (R (x + t))) (D (R x))
      have hf1 : (1 - c * x ^ 2) ≤ 1 := by nlinarith [sq_nonneg x]
      have hf0 : 0 ≤ 1 - c * x ^ 2 := by
        have : c * x ^ 2 ≤ c * η ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 2) hc.le
        linarith
      have hg : |G x (slope f (R x) (R (x + t))) - G x (D (R x))| ≤ ε :=
        le_trans hcx (le_trans (mul_le_mul hf1 hb2 (abs_nonneg _) zero_le_one) (by linarith))
      calc |D x - G x (D (R x))|
          ≤ |D x - slope f x (x + t)| + |slope f x (x + t) - G x (slope f (R x) (R (x + t)))| +
            |G x (slope f (R x) (R (x + t))) - G x (D (R x))| := by
            have := abs_sub_le (D x) (slope f x (x + t)) (G x (D (R x)))
            have := abs_sub_le (slope f x (x + t)) (G x (slope f (R x) (R (x + t)))) (G x (D (R x)))
            linarith
        _ ≤ ε + ε + ε := by
            rw [abs_sub_comm]
            exact add_le_add (add_le_add hb1 hap) hg
        _ = 3 * ε := by ring
    by_contra hne
    have hp : 0 < |D x - G x (D (R x))| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|D x - G x (D (R x))| / 4) (by positivity)
    linarith

/-! ### Invariant graphs over a parabolic base: `C¹` -/

/-- A linear form on `ℝ × ℝ` through its two partials. -/
@[tmio T, powerlib_foundation] theorem clm_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Mean value along a segment in a convex open set of `ℝ × ℝ`, through the two partials. -/
@[tmio T, powerlib_foundation] theorem segment_mvt {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hF : DifferentiableOn ℝ F U) {p q : ℝ × ℝ}
    (hp : p ∈ U) (hq : q ∈ U) : ∃ ξ : ℝ × ℝ, (∃ t ∈ Ioo (0 : ℝ) 1, ξ = p + t • (q - p)) ∧
      F q - F p = (q.1 - p.1) * fderiv ℝ F ξ (1, 0) + (q.2 - p.2) * fderiv ℝ F ξ (0, 1) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ U := fun t ht =>
    hconv.add_smul_sub_mem hp hq ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (p + t • (q - p)))
      (fderiv ℝ F (p + t • (q - p)) (q - p)) t := by
    intro t ht
    have hpath : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact ((hF.differentiableAt (hU.mem_nhds (hmem t ht))).hasFDerivAt).comp_hasDerivAt t hpath
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (p + t • (q - p)))
    (fun t => fderiv ℝ F (p + t • (q - p)) (q - p)) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  refine ⟨p + t • (q - p), ⟨t, ht, rfl⟩, ?_⟩
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at heq
  rw [← heq, show q - p = (q.1 - p.1, q.2 - p.2) from rfl, clm_pair]

/-- The cubic `s ↦ s − K s³` is monotone on `[0, η)` when `K η² ≤ 1/4`. -/
@[tmio T, powerlib_foundation] private theorem cubic_mono {K η s t : ℝ} (hK : 0 ≤ K)
    (hKη : K * η ^ 2 ≤ 1 / 4) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < η) :
    s - K * s ^ 3 ≤ t - K * t ^ 3 := by
  have h1 : K * (t ^ 2 + t * s + s ^ 2) ≤ 3 / 4 := by
    have : t ^ 2 + t * s + s ^ 2 ≤ 3 * η ^ 2 := by nlinarith
    nlinarith
  have : t - K * t ^ 3 - (s - K * s ^ 3) = (t - s) * (1 - K * (t ^ 2 + t * s + s ^ 2)) := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (by linarith : 0 ≤ 1 - K * (t ^ 2 + t * s + s ^ 2))]

/-- The clamp `t ↦ max (-1) (min 1 t)` is `1`-Lipschitz. -/
@[tmio T, powerlib_foundation] private theorem clamp_lip (s t : ℝ) :
    |max (-1) (min 1 s) - max (-1) (min 1 t)| ≤ |s - t| := by
  calc |max (-1) (min 1 s) - max (-1) (min 1 t)| ≤ |min 1 s - min 1 t| := by
        rw [max_comm (-1) (min 1 s), max_comm (-1) (min 1 t)]
        exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |1 - 1| |s - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |s - t| := by simp

set_option maxHeartbeats 4000000 in
/-- **`C¹` of an invariant graph over a parabolic base.** On `(0, η)`, let `q` be continuous
with `|q r| ≤ κ r` and invariant, `q (ρ (r, q r)) = Φ (r, q r)`, where `ρ`, `Φ` are `C¹` near
the cone `|v| ≤ κ r`, the base `R r = ρ (r, q r)` is parabolic (`r − K r³ ≤ R r ≤ r`), the
base partials satisfy `1/2 ≤ ∂ᵣρ ≤ 1`, `|∂ᵥρ| ≤ ε r²`, and the fibre expands:
`1 + c r² ≤ ∂ᵥΦ ≤ 2`, `|∂ᵣΦ| ≤ ε r²`, `10 ε ≤ c`. Then `q` has a continuous strict derivative
`D`, `|D| ≤ 1`, and `D (R r) (∂ᵣρ + ∂ᵥρ D r) = ∂ᵣΦ + ∂ᵥΦ D r`. -/
@[tmio T, powerlib_foundation] theorem graph_hasStrictDerivAt {ρ Φ : ℝ × ℝ → ℝ} {q : ℝ → ℝ}
    {η κ K c ε : ℝ} (hρ : ContDiffOn ℝ 1 ρ (Ioo 0 η ×ˢ Ioo (-1) 1))
    (hΦ : ContDiffOn ℝ 1 Φ (Ioo 0 η ×ˢ Ioo (-1) 1))
    (hq : ContinuousOn q (Ioo 0 η)) (hqs : ∀ r ∈ Ioo 0 η, |q r| ≤ κ * r)
    (hκ : 0 ≤ κ) (hκ3 : 3 * κ ≤ 1) (hκη : 2 * κ * η < 1) (hK : 0 ≤ K)
    (hKη : K * η ^ 2 ≤ 1 / 4) (hc : 0 < c) (hcη : c * η ^ 2 ≤ 1) (hε : 0 ≤ ε)
    (hεc : 10 * ε ≤ c) (hεη : ε * η ^ 2 ≤ 1 / 8)
    (hbd : ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 η → |p.2| ≤ κ * p.1 →
      1 / 2 ≤ fderiv ℝ ρ p (1, 0) ∧ fderiv ℝ ρ p (1, 0) ≤ 1 ∧
      |fderiv ℝ ρ p (0, 1)| ≤ ε * p.1 ^ 2 ∧ 1 + c * p.1 ^ 2 ≤ fderiv ℝ Φ p (0, 1) ∧
      fderiv ℝ Φ p (0, 1) ≤ 2 ∧ |fderiv ℝ Φ p (1, 0)| ≤ ε * p.1 ^ 2)
    (hR : ∀ r ∈ Ioo 0 η, ρ (r, q r) ∈ Ioo 0 η ∧ ρ (r, q r) ≤ r ∧ r - K * r ^ 3 ≤ ρ (r, q r))
    (hinv : ∀ r ∈ Ioo 0 η, q (ρ (r, q r)) = Φ (r, q r)) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Ioo 0 η) ∧ (∀ x ∈ Ioo 0 η, HasStrictDerivAt q (D x) x) ∧
      (∀ x ∈ Ioo 0 η, |D x| ≤ 1) ∧ ∀ x ∈ Ioo 0 η,
        D (ρ (x, q x)) * (fderiv ℝ ρ (x, q x) (1, 0) + fderiv ℝ ρ (x, q x) (0, 1) * D x) =
          fderiv ℝ Φ (x, q x) (1, 0) + fderiv ℝ Φ (x, q x) (0, 1) * D x := by
  set I := Ioo (0 : ℝ) η with hI
  set U := Ioo (0 : ℝ) η ×ˢ Ioo (-1 : ℝ) 1 with hUdef
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUc : Convex ℝ U := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hcone : ∀ p : ℝ × ℝ, p.1 ∈ I → |p.2| ≤ κ * p.1 → p ∈ U := by
    intro p hp1 hp2
    refine ⟨hp1, ?_⟩
    have : κ * p.1 < 1 := by nlinarith [hp1.1, hp1.2]
    rw [abs_le] at hp2
    constructor <;> linarith
  have hgU : ∀ r ∈ I, (r, q r) ∈ U := fun r hr => hcone _ hr (hqs r hr)
  have hρd : DifferentiableOn ℝ ρ U := hρ.differentiableOn one_ne_zero
  have hΦd : DifferentiableOn ℝ Φ U := hΦ.differentiableOn one_ne_zero
  set R : ℝ → ℝ := fun r => ρ (r, q r) with hRdef
  -- segment points stay in the cone
  have hseg : ∀ y ∈ I, ∀ z ∈ I, ∀ ξ : ℝ × ℝ,
      (∃ t ∈ Ioo (0 : ℝ) 1, ξ = (y, q y) + t • ((z, q z) - (y, q y))) →
      ξ.1 ∈ I ∧ min y z ≤ ξ.1 ∧ ξ.1 ≤ max y z ∧ |ξ.2| ≤ κ * ξ.1 := by
    intro y hy z hz ξ ⟨t, ht, hξ⟩
    subst hξ
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    have h1 : min y z ≤ y + t * (z - y) := by
      rcases le_total y z with h | h
      · rw [min_eq_left h]; nlinarith [ht.1]
      · rw [min_eq_right h]; nlinarith [ht.2]
    have h2 : y + t * (z - y) ≤ max y z := by
      rcases le_total y z with h | h
      · rw [max_eq_right h]; nlinarith [ht.2]
      · rw [max_eq_left h]; nlinarith [ht.1]
    refine ⟨⟨lt_of_lt_of_le (lt_min hy.1 hz.1) h1, lt_of_le_of_lt h2 (max_lt hy.2 hz.2)⟩, h1, h2,
      ?_⟩
    have hy' := hqs y hy
    have hz' := hqs z hz
    have : q y + t * (q z - q y) = (1 - t) * q y + t * q z := by ring
    rw [this]
    calc |(1 - t) * q y + t * q z| ≤ (1 - t) * |q y| + t * |q z| := by
          have := abs_add_le ((1 - t) * q y) (t * q z)
          rw [abs_mul, abs_mul, abs_of_pos (by linarith [ht.2] : (0:ℝ) < 1 - t),
            abs_of_pos ht.1] at this
          exact this
      _ ≤ (1 - t) * (κ * y) + t * (κ * z) :=
          add_le_add (mul_le_mul_of_nonneg_left hy' (by linarith [ht.2]))
            (mul_le_mul_of_nonneg_left hz' ht.1.le)
      _ = κ * (y + t * (z - y)) := by ring
  -- Lipschitz bound by growth along pairs
  have hstep : ∀ y ∈ I, ∀ z ∈ I, y ≤ z → 0 < |q z - q y| - |z - y| →
      (1 + c / 2 * y ^ 2) * (|q z - q y| - |z - y|) ≤
        |q (R z) - q (R y)| - |R z - R y| := by
    intro y hy z hz hyz hV
    have hqy := hqs y hy
    have hqz := hqs z hz
    have hfar : z < 2 * y := by
      by_contra hfar
      push Not at hfar
      have : |q z - q y| ≤ κ * z + κ * y := by
        have := abs_sub_le_sum (q z) (q y); linarith
      have h3 : κ * z + κ * y ≤ z - y := by nlinarith
      rw [abs_of_nonneg (by linarith : 0 ≤ z - y)] at hV
      linarith
    obtain ⟨ξ, hξt, hΦeq⟩ := segment_mvt hUo hUc hΦd (hgU y hy) (hgU z hz)
    obtain ⟨ξ', hξt', hρeq⟩ := segment_mvt hUo hUc hρd (hgU y hy) (hgU z hz)
    obtain ⟨hξI, hξ1, hξ2, hξc⟩ := hseg y hy z hz ξ hξt
    obtain ⟨hξI', hξ1', hξ2', hξc'⟩ := hseg y hy z hz ξ' hξt'
    simp only at hΦeq hρeq
    obtain ⟨-, -, -, hΦv, -, hΦr⟩ := hbd ξ hξI hξc
    obtain ⟨hρr0, hρr1, hρv, -, -, -⟩ := hbd ξ' hξI' hξc'
    rw [min_eq_left hyz] at hξ1 hξ1'
    rw [max_eq_right hyz] at hξ2 hξ2'
    have hsq : ξ.1 ^ 2 ≤ 4 * y ^ 2 := by nlinarith [hξI.1]
    have hsq' : ξ'.1 ^ 2 ≤ 4 * y ^ 2 := by nlinarith [hξI'.1]
    have hsq0 : y ^ 2 ≤ ξ.1 ^ 2 := by nlinarith [hy.1]
    have hA : |q (R z) - q (R y)| ≥ (1 + c * y ^ 2) * |q z - q y| - 4 * ε * y ^ 2 * |z - y| := by
      have hq1 : q (R z) = Φ (z, q z) := hinv z hz
      have hq2 : q (R y) = Φ (y, q y) := hinv y hy
      rw [hq1, hq2, hΦeq]
      have h1 : (1 + c * y ^ 2) * |q z - q y| ≤ fderiv ℝ Φ ξ (0, 1) * |q z - q y| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      have h2 : |(z - y) * fderiv ℝ Φ ξ (1, 0)| ≤ 4 * ε * y ^ 2 * |z - y| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      have h3 : fderiv ℝ Φ ξ (0, 1) * |q z - q y| = |(q z - q y) * fderiv ℝ Φ ξ (0, 1)| := by
        rw [abs_mul, abs_of_pos (by nlinarith [sq_nonneg ξ.1] : 0 < fderiv ℝ Φ ξ (0, 1))]; ring
      have h4 := abs_add_le ((z - y) * fderiv ℝ Φ ξ (1, 0) + (q z - q y) * fderiv ℝ Φ ξ (0, 1))
        (-((z - y) * fderiv ℝ Φ ξ (1, 0)))
      rw [abs_neg] at h4
      have h5 : (z - y) * fderiv ℝ Φ ξ (1, 0) + (q z - q y) * fderiv ℝ Φ ξ (0, 1) +
          -((z - y) * fderiv ℝ Φ ξ (1, 0)) = (q z - q y) * fderiv ℝ Φ ξ (0, 1) := by ring
      rw [h5] at h4
      linarith
    have hB : |R z - R y| ≤ |z - y| + 4 * ε * y ^ 2 * |q z - q y| := by
      show |ρ (z, q z) - ρ (y, q y)| ≤ _
      rw [hρeq]
      calc |(z - y) * fderiv ℝ ρ ξ' (1, 0) + (q z - q y) * fderiv ℝ ρ ξ' (0, 1)|
          ≤ |(z - y) * fderiv ℝ ρ ξ' (1, 0)| + |(q z - q y) * fderiv ℝ ρ ξ' (0, 1)| :=
            abs_add_le _ _
        _ ≤ |z - y| * 1 + |q z - q y| * (4 * ε * y ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ fderiv ℝ ρ ξ' (1, 0))]
            gcongr
            nlinarith
        _ = _ := by ring
    have hc4 : 0 ≤ (c / 2 - 4 * ε) * y ^ 2 * (|q z - q y| + |z - y|) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg y)) (by positivity)
    nlinarith
  have hlip : ∀ y ∈ I, ∀ z ∈ I, |q z - q y| ≤ |z - y| := by
    have key := growth_nonpos (X := ℝ × ℝ) (fun p => (R p.1, R p.2))
      (fun p => p.1 ∈ I ∧ p.2 ∈ I) (fun p => min p.1 p.2)
      (fun p => |q p.2 - q p.1| - |p.2 - p.1|) (c := c / 2) (K := K) (η := η)
      (B := 2 * κ * η) (by positivity) hK hKη
      (fun p hp => ⟨(hR _ hp.1).1, (hR _ hp.2).1⟩)
      (fun p hp => ⟨lt_min hp.1.1 hp.2.1, lt_of_le_of_lt (min_le_left _ _) hp.1.2⟩)
      (fun p hp => min_le_min (hR _ hp.1).2.1 (hR _ hp.2).2.1) ?_ ?_ ?_
    · intro y hy z hz
      have := key (y, z) ⟨hy, hz⟩
      simp only at this
      linarith
    · intro p hp
      have hm0 : 0 ≤ min p.1 p.2 := le_min hp.1.1.le hp.2.1.le
      refine le_min ?_ ?_
      · exact le_trans (cubic_mono hK hKη hm0 (min_le_left _ _) hp.1.2) (hR _ hp.1).2.2
      · exact le_trans (cubic_mono hK hKη hm0 (min_le_right _ _) hp.2.2) (hR _ hp.2).2.2
    · intro p hp hV
      obtain ⟨y, z⟩ := p
      simp only at hp hV ⊢
      rcases le_total y z with h | h
      · rw [min_eq_left h]
        exact hstep y hp.1 z hp.2 h hV
      · rw [min_eq_right h]
        rw [abs_sub_comm (q z) (q y), abs_sub_comm z y] at hV ⊢
        rw [abs_sub_comm (q (R z)) (q (R y)), abs_sub_comm (R z) (R y)]
        exact hstep z hp.2 y hp.1 h hV
    · intro p hp
      have h1 := hqs _ hp.1
      have h2 := hqs _ hp.2
      have h3 := abs_sub_le_sum (q p.2) (q p.1)
      have h4 : κ * p.1 ≤ κ * η := mul_le_mul_of_nonneg_left hp.1.2.le hκ
      have h5 : κ * p.2 ≤ κ * η := mul_le_mul_of_nonneg_left hp.2.2.le hκ
      linarith [abs_nonneg (p.2 - p.1)]
  -- the contracting slope maps
  set cl : ℝ → ℝ := fun t => max (-1) (min 1 t) with hcl
  have hclb : ∀ t, |cl t| ≤ 1 := by
    intro t
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl1 : ∀ t, |t| ≤ 1 → cl t = t := by
    intro t ht
    rw [abs_le] at ht
    simp only [hcl, min_eq_right ht.2, max_eq_right ht.1]
  set G : ℝ → ℝ → ℝ := fun x T =>
    (cl T * fderiv ℝ ρ (x, q x) (1, 0) - fderiv ℝ Φ (x, q x) (1, 0)) /
      (fderiv ℝ Φ (x, q x) (0, 1) - fderiv ℝ ρ (x, q x) (0, 1) * cl T) with hG
  have hεx : ∀ x ∈ I, ε * x ^ 2 ≤ 1 / 8 := fun x hx =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 2) hε) hεη
  have hcx : ∀ x ∈ I, c * x ^ 2 ≤ 1 := fun x hx =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 2) hc.le) hcη
  have hcontr : ∀ x ∈ I, ∀ s t, |G x s - G x t| ≤ (1 - c / 4 * x ^ 2) * |s - t| := by
    intro x hx s t
    obtain ⟨hu0, hu1, ha, hP0, hP1, hb⟩ := hbd (x, q x) hx (hqs x hx)
    simp only at hu0 hu1 ha hP0 hP1 hb
    set u := fderiv ℝ ρ (x, q x) (1, 0)
    set a := fderiv ℝ ρ (x, q x) (0, 1)
    set P := fderiv ℝ Φ (x, q x) (0, 1)
    set b := fderiv ℝ Φ (x, q x) (1, 0)
    set d := ε * x ^ 2 with hd
    set S := cl s
    set T := cl t
    have hS := hclb s
    have hT := hclb t
    have hd8 := hεx x hx
    have hc1 := hcx x hx
    have hd0 : 0 ≤ d := by positivity
    have haS : |a * S| ≤ d := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg S]
    have haT : |a * T| ≤ d := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg T]
    have hden1 : P - d ≤ P - a * S := by linarith [(abs_le.1 haS).2]
    have hden2 : P - d ≤ P - a * T := by linarith [(abs_le.1 haT).2]
    have hPd : 0 < P - d := by nlinarith [sq_nonneg x]
    have hn1 : P - a * S ≠ 0 := by linarith
    have hn2 : P - a * T ≠ 0 := by linarith
    have hdiff : G x s - G x t = (S - T) * (u * P - a * b) / ((P - a * S) * (P - a * T)) := by
      rw [show G x s = (S * u - b) / (P - a * S) from rfl,
        show G x t = (T * u - b) / (P - a * T) from rfl, div_sub_div _ _ hn1 hn2]
      congr 1
      ring
    have hnum : |u * P - a * b| ≤ P + d ^ 2 := by
      have h1 : |a * b| ≤ d * d := by
        rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hd0
      have h2 : u * P ≤ P := by nlinarith
      have h3 : 0 ≤ u * P := by nlinarith
      calc |u * P - a * b| ≤ |u * P| + |a * b| := abs_sub_le_sum _ _
        _ ≤ P + d * d := by rw [abs_of_nonneg h3]; linarith
        _ = P + d ^ 2 := by ring
    have hden : (P - d) ^ 2 ≤ (P - a * S) * (P - a * T) := by
      have := mul_le_mul hden1 hden2 hPd.le (by linarith)
      nlinarith
    -- (P + d²) ≤ (1 − c x²/4)(P − d)²
    have hkey : P + d ^ 2 ≤ (1 - c / 4 * x ^ 2) * (P - d) ^ 2 := by
      set τ := c * x ^ 2 with hτ
      have hτ0 : 0 ≤ τ := by positivity
      have hdτ : d ≤ τ / 10 := by
        rw [hd, hτ]; nlinarith [sq_nonneg x]
      have hP1' : 1 + τ ≤ P := by rw [hτ]; linarith
      have e1 : (1 - τ / 4) * (P - d) ^ 2 ≥ (1 - τ / 4) * (P * (1 + τ) - 2 * P * d) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        nlinarith [sq_nonneg d]
      have e2 : (1 - τ / 4) * (P * (1 + τ) - 2 * P * d) ≥ P * (1 + 7 * τ / 20) := by
        have : (1 - τ / 4) * (1 + τ - 2 * d) ≥ 1 + 7 * τ / 20 := by nlinarith
        nlinarith
      have e3 : d ^ 2 ≤ P * (7 * τ / 20) := by nlinarith
      have : c / 4 * x ^ 2 = τ / 4 := by rw [hτ]; ring
      rw [this]
      linarith
    rw [hdiff, abs_div, abs_mul]
    have hdpos : 0 < (P - a * S) * (P - a * T) := lt_of_lt_of_le (by positivity) hden
    rw [abs_of_pos hdpos, div_le_iff₀ hdpos]
    have hST : |S - T| ≤ |s - t| := clamp_lip s t
    have hf0 : 0 ≤ 1 - c / 4 * x ^ 2 := by nlinarith
    calc |S - T| * |u * P - a * b| ≤ |S - T| * (P + d ^ 2) :=
          mul_le_mul_of_nonneg_left hnum (abs_nonneg _)
      _ ≤ |S - T| * ((1 - c / 4 * x ^ 2) * (P - d) ^ 2) :=
          mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ ≤ |s - t| * ((1 - c / 4 * x ^ 2) * ((P - a * S) * (P - a * T))) := by
          apply mul_le_mul hST _ (by positivity) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hden hf0
      _ = (1 - c / 4 * x ^ 2) * |s - t| * ((P - a * S) * (P - a * T)) := by ring
  -- approximate slope relation from strict differentiability
  have hstrict : ∀ x ∈ I, HasStrictFDerivAt ρ (fderiv ℝ ρ (x, q x)) (x, q x) ∧
      HasStrictFDerivAt Φ (fderiv ℝ Φ (x, q x)) (x, q x) := fun x hx =>
    ⟨(hρ.contDiffAt (hUo.mem_nhds (hgU x hx))).hasStrictFDerivAt one_ne_zero,
      (hΦ.contDiffAt (hUo.mem_nhds (hgU x hx))).hasStrictFDerivAt one_ne_zero⟩
  have happ : ∀ x ∈ I, ∀ ε' > 0, ∃ δ > 0, ∀ y ∈ I, ∀ z ∈ I, y ≠ z →
      |y - x| < δ → |z - x| < δ →
        R y ≠ R z ∧ |slope q y z - G x (slope q (R y) (R z))| ≤ ε' := by
    intro x hx ε' hε'
    set θ := min (ε' / 4) (1 / 8) with hθ
    have hθ0 : 0 < θ := lt_min (by positivity) (by norm_num)
    obtain ⟨hsρ, hsΦ⟩ := hstrict x hx
    have e1 := (hsρ.isLittleO.bound hθ0)
    have e2 := (hsΦ.isLittleO.bound hθ0)
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    have hqc : ContinuousAt q x := hq.continuousAt (isOpen_Ioo.mem_nhds hx)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 hqc δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy z hz hyz hyx hzx => ?_⟩
    have hdist : ∀ w ∈ I, |w - x| < min δ₁ δ₂ → dist (w, q w) (x, q x) < δ₁ := by
      intro w hw hwx
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt (lt_of_lt_of_le hwx (min_le_left _ _)) ?_
      have := h₂ (x := w) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hwx (min_le_right _ _))
      rwa [Real.dist_eq] at this
    have hpair : dist ((z, q z), (y, q y)) ((x, q x), (x, q x)) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt (hdist z hz hzx) (hdist y hy hyx)
    obtain ⟨hb1, hb2⟩ := h₁ hpair
    simp only at hb1 hb2
    have hnorm : ‖(z, q z) - (y, q y)‖ ≤ |z - y| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le le_rfl (hlip y hy z hz)
    rw [show (z, q z) - (y, q y) = (z - y, q z - q y) from rfl, clm_pair] at hb1 hb2
    rw [show (z, q z) - (y, q y) = (z - y, q z - q y) from rfl] at hnorm
    set Δ := z - y with hΔ
    have hΔ0 : Δ ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
    have hΔp : 0 < |Δ| := abs_pos.2 hΔ0
    obtain ⟨hu0, hu1, ha, hP0, hP1, hb⟩ := hbd (x, q x) hx (hqs x hx)
    simp only at hu0 hu1 ha hP0 hP1 hb
    set u := fderiv ℝ ρ (x, q x) (1, 0)
    set a := fderiv ℝ ρ (x, q x) (0, 1)
    set P := fderiv ℝ Φ (x, q x) (0, 1)
    set b := fderiv ℝ Φ (x, q x) (1, 0)
    set S := slope q y z with hSdef
    have hzy : z - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyz)
    have hSq : q z - q y = S * Δ := by
      rw [hSdef, slope_def_field, hΔ, div_mul_cancel₀ _ hzy]
    have hS1 : |S| ≤ 1 := by
      rw [hSdef, slope_def_field, abs_div, div_le_one (abs_pos.2 hzy)]; exact hlip y hy z hz
    set e₁ := ρ (z, q z) - ρ (y, q y) - (Δ * u + (q z - q y) * a) with he₁
    set e₂ := Φ (z, q z) - Φ (y, q y) - (Δ * b + (q z - q y) * P) with he₂
    have he₁b : |e₁| ≤ θ * |Δ| := le_trans hb1 (by rw [Real.norm_eq_abs] at *; nlinarith)
    have he₂b : |e₂| ≤ θ * |Δ| := le_trans hb2 (by rw [Real.norm_eq_abs] at *; nlinarith)
    have hd8 := hεx x hx
    have haS : |a * S| ≤ 1 / 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg S]
    have hθ8 : θ ≤ 1 / 8 := min_le_right _ _
    have hRdiff : R z - R y = Δ * (u + a * S) + e₁ := by
      simp only [hRdef]; rw [he₁, hSq]; ring
    have hRne : R y ≠ R z := by
      intro heq
      have h0 : Δ * (u + a * S) + e₁ = 0 := by rw [← hRdiff, heq, sub_self]
      have h1 : |Δ * (u + a * S)| ≤ θ * |Δ| := by
        have : Δ * (u + a * S) = -e₁ := by linarith
        rw [this, abs_neg]; exact he₁b
      rw [abs_mul] at h1
      have h2 : 1 / 4 ≤ |u + a * S| := by
        have := (abs_le.1 haS).1
        rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    refine ⟨hRne, ?_⟩
    set S' := slope q (R y) (R z) with hS'def
    have hRΔ : R z - R y ≠ 0 := sub_ne_zero.2 (Ne.symm hRne)
    have hS'1 : |S'| ≤ 1 := by
      rw [hS'def, slope_def_field, abs_div, div_le_one (abs_pos.2 hRΔ)]
      exact hlip _ (hR y hy).1 _ (hR z hz).1
    have hS'eq : S' * (R z - R y) = Φ (z, q z) - Φ (y, q y) := by
      rw [hS'def, slope_def_field, div_mul_cancel₀ _ hRΔ]
      simp only [hRdef]; rw [hinv z hz, hinv y hy]
    have hGx : G x S' = (S' * u - b) / (P - a * S') := by
      rw [show G x S' = (cl S' * u - b) / (P - a * cl S') from rfl, hcl1 S' hS'1]
    have haS' : |a * S'| ≤ 1 / 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg S']
    have hden : 7 / 8 ≤ P - a * S' := by
      have := (abs_le.1 haS').2; nlinarith [sq_nonneg x]
    have hlin : (S * (P - a * S') - (S' * u - b)) * Δ = S' * e₁ - e₂ := by
      rw [hRdiff] at hS'eq
      linear_combination he₂ - hS'eq - P * hSq
    have hbound : |S * (P - a * S') - (S' * u - b)| ≤ 2 * θ := by
      have h1 : |S * (P - a * S') - (S' * u - b)| * |Δ| ≤ 2 * θ * |Δ| := by
        rw [← abs_mul, hlin]
        calc |S' * e₁ - e₂| ≤ |S' * e₁| + |e₂| := abs_sub_le_sum _ _
          _ ≤ 1 * (θ * |Δ|) + θ * |Δ| := by
              rw [abs_mul]; gcongr
          _ = 2 * θ * |Δ| := by ring
      exact le_of_mul_le_mul_right h1 hΔp
    rw [hGx]
    have hden0 : P - a * S' ≠ 0 := by linarith
    have : S - (S' * u - b) / (P - a * S') =
        (S * (P - a * S') - (S' * u - b)) / (P - a * S') := by
      rw [eq_div_iff hden0, sub_mul, div_mul_cancel₀ _ hden0]
    rw [this, abs_div, abs_of_pos (by linarith : (0:ℝ) < P - a * S'),
      div_le_iff₀ (by linarith : (0:ℝ) < P - a * S')]
    have hθ4 : θ ≤ ε' / 4 := min_le_left _ _
    nlinarith [abs_nonneg (S * (P - a * S') - (S' * u - b))]
  -- the oscillation lemma
  have hRc : ContinuousOn R I :=
    hρ.continuousOn.comp (continuousOn_id.prodMk hq) (fun r hr => hgU r hr)
  obtain ⟨D, hDc, hDs, hDb, -⟩ := hasStrictDerivAt_of_expanding_slopes (f := q) (R := R) (G := G)
    (K := K) (c := c / 4) (L := 1) hK hKη (by positivity) (by nlinarith) zero_le_one
    (fun x hx => (hR x hx).1) hRc (fun x hx => (hR x hx).2.1) (fun x hx => (hR x hx).2.2)
    (fun y hy z hz => by rw [one_mul]; exact hlip y hy z hz) hcontr happ
  refine ⟨D, hDc, hDs, hDb, fun x hx => ?_⟩
  -- the derivative relation by the chain rule
  have hγ : HasDerivAt (fun r => (r, q r)) ((1 : ℝ), D x) x :=
    HasDerivAt.prodMk (hasDerivAt_id x) (hDs x hx).hasDerivAt
  have hρa : HasDerivAt (fun r => ρ (r, q r)) (fderiv ℝ ρ (x, q x) (1, D x)) x :=
    ((hρd.differentiableAt (hUo.mem_nhds (hgU x hx))).hasFDerivAt).comp_hasDerivAt x hγ
  have hΦa : HasDerivAt (fun r => Φ (r, q r)) (fderiv ℝ Φ (x, q x) (1, D x)) x :=
    ((hΦd.differentiableAt (hUo.mem_nhds (hgU x hx))).hasFDerivAt).comp_hasDerivAt x hγ
  have hqR : HasDerivAt (fun r => q (ρ (r, q r)))
      (D (ρ (x, q x)) * fderiv ℝ ρ (x, q x) (1, D x)) x :=
    ((hDs _ (hR x hx).1).hasDerivAt).comp x hρa
  have heq : (fun r => q (ρ (r, q r))) =ᶠ[𝓝 x] fun r => Φ (r, q r) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun r hr => hinv r hr
  have := hqR.unique (hΦa.congr_of_eventuallyEq heq)
  rw [clm_pair (fderiv ℝ ρ (x, q x)) 1 (D x), clm_pair (fderiv ℝ Φ (x, q x)) 1 (D x)] at this
  linear_combination this

/-! ### `Cᵏ` up to the endpoint -/

/-- **`Cᵏ` up to `0` from interior derivatives with limits.** If `d 0, d 1, …, d k` are
successive derivatives on `(0, η)`, `d k` is continuous there, each `d j` tends to `0` at `0⁺`
and `d j 0 = 0`, then `d 0` is `Cᵏ` on `[0, η)` with zero `k`-jet at `0` within `[0, ∞)`. -/
@[tmio T, powerlib_foundation] theorem contDiffOn_Ico_of_tendsto {η : ℝ} (hη : 0 < η)
    (d : ℕ → ℝ → ℝ) (k : ℕ) (hd : ∀ j < k, ∀ r ∈ Ioo 0 η, HasDerivAt (d j) (d (j + 1) r) r)
    (hc : ContinuousOn (d k) (Ioo 0 η)) (hlim : ∀ j ≤ k, Tendsto (d j) (𝓝[>] 0) (𝓝 0))
    (hz : ∀ j ≤ k, d j 0 = 0) :
    ContDiffOn ℝ k (d 0) (Ico 0 η) ∧ ∀ j ≤ k, iteratedDerivWithin j (d 0) (Ici 0) 0 = 0 := by
  have hcwa : ∀ j ≤ k, ContinuousWithinAt (d j) (Ici 0) 0 := by
    intro j hj
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hz j hj]
    exact hlim j hj
  have hderiv : ∀ j < k, ∀ r ∈ Ico 0 η, HasDerivWithinAt (d j) (d (j + 1) r) (Ico 0 η) r := by
    intro j hj r hr
    rcases eq_or_lt_of_le hr.1 with h0 | hpos
    · subst h0
      have h1 : HasDerivWithinAt (d j) (d (j + 1) 0) (Ici 0) 0 := by
        apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 η)
        · exact fun r hr => (hd j hj r hr).differentiableAt.differentiableWithinAt
        · exact (hcwa j hj.le).mono (fun x hx => le_of_lt hx.1)
        · exact Ioo_mem_nhdsGT hη
        · rw [hz (j + 1) hj]
          refine (hlim (j + 1) hj).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hη] with r hr
          exact (hd j hj r hr).deriv.symm
      exact h1.mono Ico_subset_Ici_self
    · exact (hd j hj r ⟨hpos, hr.2⟩).hasDerivWithinAt
  have heqon : ∀ j ≤ k, EqOn (iteratedDerivWithin j (d 0) (Ico 0 η)) (d j) (Ico 0 η) := by
    intro j hj
    induction j with
    | zero => intro r _; simp
    | succ j ih =>
      intro r hr
      rw [iteratedDerivWithin_succ, derivWithin_congr (ih (by omega)) (ih (by omega) hr)]
      exact (hderiv j (by omega) r hr).derivWithin ((uniqueDiffOn_Ico 0 η) r hr)
  have hcont : ∀ j ≤ k, ContinuousOn (d j) (Ico 0 η) := by
    intro j hj
    rcases eq_or_lt_of_le hj with h | h
    · subst h
      intro r hr
      rcases eq_or_lt_of_le hr.1 with h0 | hpos
      · subst h0; exact (hcwa j le_rfl).mono Ico_subset_Ici_self
      · exact ((hc r ⟨hpos, hr.2⟩).continuousAt
          (isOpen_Ioo.mem_nhds ⟨hpos, hr.2⟩)).continuousWithinAt
    · exact fun r hr => (hderiv j h r hr).continuousWithinAt
  refine ⟨?_, fun j hj => ?_⟩
  · have := contDiffOn_of_continuousOn_differentiableOn_deriv (𝕜 := ℝ) (f := d 0) (s := Ico 0 η)
      (n := (k : ℕ∞))
      (fun m hm => (hcont m (by exact_mod_cast hm)).congr (heqon m (by exact_mod_cast hm)))
      (fun m hm => fun r hr => ((hderiv m (by exact_mod_cast hm) r hr).differentiableWithinAt).congr
        (heqon m (Nat.le_of_lt (by exact_mod_cast hm)))
        (heqon m (Nat.le_of_lt (by exact_mod_cast hm)) hr))
    exact_mod_cast this
  · have h1 : Ico (0 : ℝ) η = Ici 0 ∩ Iio η := (Ici_inter_Iio).symm
    have h2 : iteratedDerivWithin j (d 0) (Ici 0) 0 = iteratedDerivWithin j (d 0) (Ico 0 η) 0 := by
      rw [h1, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_inter_open isOpen_Iio hη]
    rw [h2, heqon j hj ⟨le_rfl, hη⟩, hz j hj]

/-! ### Partial derivatives on `ℝ × ℝ` -/

/-- The partial derivative in the first variable. -/
def pr (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

/-- The partial derivative in the second variable. -/
def pv (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

@[tmio T, powerlib_foundation] theorem hasDerivAt_pr {F : ℝ × ℝ → ℝ} {r v : ℝ}
    (hF : DifferentiableAt ℝ F (r, v)) : HasDerivAt (fun s => F (s, v)) (pr F (r, v)) r :=
  hF.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_id' r) (hasDerivAt_const r v))

@[tmio T, powerlib_foundation] theorem hasDerivAt_pv {F : ℝ × ℝ → ℝ} {r v : ℝ}
    (hF : DifferentiableAt ℝ F (r, v)) : HasDerivAt (fun w => F (r, w)) (pv F (r, v)) v :=
  hF.hasFDerivAt.comp_hasDerivAt v (HasDerivAt.prodMk (hasDerivAt_const v r) (hasDerivAt_id' v))

/-- The derivative of `F` along a graph `s ↦ (s, φ s)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_graph {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {r d : ℝ}
    (hF : DifferentiableAt ℝ F (r, φ r)) (hφ : HasDerivAt φ d r) :
    HasDerivAt (fun s => F (s, φ s)) (pr F (r, φ r) + pv F (r, φ r) * d) r := by
  have := hF.hasFDerivAt.comp_hasDerivAt r (HasDerivAt.prodMk (hasDerivAt_id' r) hφ)
  rw [clm_pair] at this
  exact this.congr_deriv (by simp only [pr, pv]; ring)

@[tmio T, powerlib_foundation] theorem contDiff_pr {F : ℝ × ℝ → ℝ} {m : WithTop ℕ∞} {n : ℕ}
    (hF : ContDiff ℝ m F) (hm : (n : WithTop ℕ∞) + 1 ≤ m) : ContDiff ℝ n (pr F) :=
  (hF.fderiv_right hm).clm_apply contDiff_const

@[tmio T, powerlib_foundation] theorem contDiff_pv {F : ℝ × ℝ → ℝ} {m : WithTop ℕ∞} {n : ℕ}
    (hF : ContDiff ℝ m F) (hm : (n : WithTop ℕ∞) + 1 ≤ m) : ContDiff ℝ n (pv F) :=
  (hF.fderiv_right hm).clm_apply contDiff_const

/-- One mean value step from `0`: `h u − h 0 = h' ξ · u` with `|ξ| ≤ |u|`. -/
@[tmio T, powerlib_foundation] private theorem mvt0 {h h' : ℝ → ℝ} {δ u : ℝ}
    (hd : ∀ w, |w| ≤ δ → HasDerivAt h (h' w) w) (hu : |u| ≤ δ) :
    ∃ ξ, |ξ| ≤ |u| ∧ h u - h 0 = h' ξ * u := by
  rcases lt_trichotomy u 0 with hneg | hz | hpos
  · have hin : ∀ w ∈ Icc u 0, |w| ≤ δ := by
      intro w hw; rw [abs_le] at hu ⊢; constructor <;> linarith [hw.1, hw.2]
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope h h' hneg
      (fun w hw => (hd w (hin w hw)).continuousAt.continuousWithinAt)
      (fun w hw => hd w (hin w (Ioo_subset_Icc_self hw)))
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_le, abs_of_neg hneg]; constructor <;> linarith [hξ.1, hξ.2]
    · have hne : (0 : ℝ) - u ≠ 0 := by linarith
      rw [heq, div_mul_eq_mul_div, eq_div_iff hne]; ring
  · subst hz; exact ⟨0, by simp, by simp⟩
  · have hin : ∀ w ∈ Icc 0 u, |w| ≤ δ := by
      intro w hw; rw [abs_le] at hu ⊢; constructor <;> linarith [hw.1, hw.2]
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope h h' hpos
      (fun w hw => (hd w (hin w hw)).continuousAt.continuousWithinAt)
      (fun w hw => hd w (hin w (Ioo_subset_Icc_self hw)))
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_le, abs_of_pos hpos]; constructor <;> linarith [hξ.1, hξ.2]
    · have hne : u - 0 ≠ 0 := by linarith
      rw [heq, div_mul_eq_mul_div, eq_div_iff hne]; ring

/-- A finite family of continuous functions is uniformly bounded on a compact set. -/
@[tmio T, powerlib_foundation] private theorem list_bound (fs : List (ℝ × ℝ → ℝ))
    (hfs : ∀ f ∈ fs, Continuous f) (s : Set (ℝ × ℝ)) (hs : IsCompact s) :
    ∃ A, 1 ≤ A ∧ ∀ f ∈ fs, ∀ p ∈ s, |f p| ≤ A := by
  induction fs with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons f fs ih =>
    obtain ⟨A, hA1, hA⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (hfs f (by simp)).continuousOn
    refine ⟨max A C, le_trans hA1 (le_max_left _ _), fun g hg p hp => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact le_trans (by simpa using hC p hp) (le_max_right _ _)
    · exact le_trans (hA g hg p hp) (le_max_left _ _)

@[tmio T, powerlib_foundation] private theorem amul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

set_option maxHeartbeats 4000000 in
/-- **Local bounds in a normalized parabolic chart.** For `α`, `β` of class `C³` with
`α (0,0) < 0 < ∂ᵤβ (0,0)` and `β (·, 0)` vanishing to second order at `0`: on a box
`|r|, |u| ≤ δ₀`, `α ≤ −a`, `∂ᵤβ ≥ b`, the partials of `α` up to order `2` and the needed
partials of `β` are bounded by `A`, and `|β| ≤ A (|r|³ + |u|)`, `|∂ᵣβ| ≤ A (r² + |u|)`,
`|∂ᵣ²β| ≤ A (|r| + |u|)`. -/
@[tmio T, powerlib_foundation] theorem normalized_box {α β : ℝ × ℝ → ℝ} (hα : ContDiff ℝ 3 α)
    (hβ : ContDiff ℝ 3 β) (ha : α (0, 0) < 0) (hb : 0 < deriv (fun u => β (0, u)) 0)
    (hβ0 : ∀ i ≤ 2, iteratedDeriv i (fun r => β (r, 0)) 0 = 0) :
    ∃ a b δ₀ A : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 1 ≤ A ∧ ∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ →
      α (r, u) ≤ -a ∧ b ≤ pv β (r, u) ∧ |α (r, u)| ≤ A ∧ |pr α (r, u)| ≤ A ∧
      |pv α (r, u)| ≤ A ∧ |pr (pr α) (r, u)| ≤ A ∧ |pv (pr α) (r, u)| ≤ A ∧
      |pr (pv α) (r, u)| ≤ A ∧ |pv (pv α) (r, u)| ≤ A ∧ |pv β (r, u)| ≤ A ∧
      |pv (pr β) (r, u)| ≤ A ∧ |pr (pv β) (r, u)| ≤ A ∧ |pv (pv β) (r, u)| ≤ A ∧
      |β (r, u)| ≤ A * |r| ^ 3 + A * |u| ∧ |pr β (r, u)| ≤ A * r ^ 2 + A * |u| ∧
      |pr (pr β) (r, u)| ≤ A * |r| + A * |u| := by
  have hα2 : ContDiff ℝ 2 (pr α) := contDiff_pr hα (by norm_num)
  have hα2' : ContDiff ℝ 2 (pv α) := contDiff_pv hα (by norm_num)
  have hβ2 : ContDiff ℝ 2 (pr β) := contDiff_pr hβ (by norm_num)
  have hβ2' : ContDiff ℝ 2 (pv β) := contDiff_pv hβ (by norm_num)
  have hβ1 : ContDiff ℝ 1 (pr (pr β)) := contDiff_pr hβ2 (by norm_num)
  have hβ0' : ContDiff ℝ 0 (pr (pr (pr β))) := contDiff_pr hβ1 (by norm_num)
  have hβ0'' : ContDiff ℝ 0 (pv (pr (pr β))) := contDiff_pv hβ1 (by norm_num)
  set b0 := pv β (0, 0) with hb0
  have hb0' : deriv (fun u => β (0, u)) 0 = b0 :=
    (hasDerivAt_pv (hβ.differentiable (by norm_num) _)).deriv
  rw [hb0'] at hb
  -- neighbourhood of the signs
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), α p < α (0, 0) / 2 ∧ b0 / 2 < pv β p := by
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), α p < α (0, 0) / 2 :=
      hα.continuous.continuousAt.eventually (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), b0 / 2 < pv β p :=
      hβ2'.continuous.continuousAt.eventually (eventually_gt_nhds (by linarith))
    exact h1.and h2
  obtain ⟨δ', hδ', hδ'p⟩ := Metric.eventually_nhds_iff.1 hev
  set δ₀ := min (δ' / 2) 1 with hδ₀
  have hδ₀p : 0 < δ₀ := lt_min (by positivity) one_pos
  have hbox : ∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ → α (r, u) < α (0, 0) / 2 ∧ b0 / 2 < pv β (r, u) := by
    intro r u hr hu
    apply hδ'p
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have : δ₀ < δ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact max_lt (lt_of_le_of_lt hr this) (lt_of_le_of_lt hu this)
  have hK : IsCompact (Icc (-δ₀) δ₀ ×ˢ Icc (-δ₀) δ₀) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, hA1, hA⟩ := list_bound [α, pr α, pv α, pr (pr α), pv (pr α), pr (pv α), pv (pv α),
    pv β, pv (pr β), pr (pv β), pv (pv β), pr (pr (pr β)), pv (pr (pr β)), pr (pr β), pv β,
    pr β] (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl)
      · exact hα.continuous
      · exact hα2.continuous
      · exact hα2'.continuous
      · exact (contDiff_pr hα2 (n := 1) (by norm_num)).continuous
      · exact (contDiff_pv hα2 (n := 1) (by norm_num)).continuous
      · exact (contDiff_pr hα2' (n := 1) (by norm_num)).continuous
      · exact (contDiff_pv hα2' (n := 1) (by norm_num)).continuous
      · exact hβ2'.continuous
      · exact (contDiff_pv hβ2 (n := 1) (by norm_num)).continuous
      · exact (contDiff_pr hβ2' (n := 1) (by norm_num)).continuous
      · exact (contDiff_pv hβ2' (n := 1) (by norm_num)).continuous
      · exact hβ0'.continuous
      · exact hβ0''.continuous
      · exact hβ1.continuous
      · exact hβ2'.continuous
      · exact hβ2.continuous) _ hK
  have hmem : ∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ → (r, u) ∈ Icc (-δ₀) δ₀ ×ˢ Icc (-δ₀) δ₀ :=
    fun r u hr hu => ⟨abs_le.1 hr, abs_le.1 hu⟩
  have hB : ∀ f, f ∈ [α, pr α, pv α, pr (pr α), pv (pr α), pr (pv α), pv (pv α),
      pv β, pv (pr β), pr (pv β), pv (pv β), pr (pr (pr β)), pv (pr (pr β)), pr (pr β), pv β,
      pr β] → ∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ → |f (r, u)| ≤ A :=
    fun f hf r u hr hu => hA f hf _ (hmem r u hr hu)
  -- values at the origin
  have hd0 : DifferentiableAt ℝ β (0, 0) := hβ.differentiable (by norm_num) _
  have hg1 : pr β (0, 0) = 0 := by
    have := hβ0 1 (by norm_num)
    rwa [iteratedDeriv_one, (hasDerivAt_pr hd0).deriv] at this
  have hg2 : pr (pr β) (0, 0) = 0 := by
    have := hβ0 2 (by norm_num)
    have hderiv : deriv (fun r => β (r, 0)) = fun r => pr β (r, 0) := by
      funext r; exact (hasDerivAt_pr (hβ.differentiable (by norm_num) _)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv,
      (hasDerivAt_pr (hβ2.differentiable (by norm_num) _)).deriv] at this
    exact this
  have hg0 : β (0, 0) = 0 := by simpa using hβ0 0 (by norm_num)
  -- Taylor bounds along `u = 0`
  have hT2 : ∀ r : ℝ, |r| ≤ δ₀ → |pr (pr β) (r, 0)| ≤ A * |r| := by
    intro r hr
    obtain ⟨ξ, hξ, heq⟩ := mvt0 (h := fun s => pr (pr β) (s, 0))
      (h' := fun s => pr (pr (pr β)) (s, 0)) (δ := δ₀)
      (fun w _ => hasDerivAt_pr (hβ1.differentiable (by norm_num) _)) hr
    simp only [hg2, sub_zero] at heq
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hB _ (by simp) ξ 0 (le_trans hξ hr) (by simp [hδ₀p.le])) (abs_nonneg _)
  have hT1 : ∀ r : ℝ, |r| ≤ δ₀ → |pr β (r, 0)| ≤ A * r ^ 2 := by
    intro r hr
    obtain ⟨ξ, hξ, heq⟩ := mvt0 (h := fun s => pr β (s, 0)) (h' := fun s => pr (pr β) (s, 0))
      (δ := δ₀) (fun w _ => hasDerivAt_pr (hβ2.differentiable (by norm_num) _)) hr
    simp only [hg1, sub_zero] at heq
    rw [heq, abs_mul]
    have := hT2 ξ (le_trans hξ hr)
    calc |pr (pr β) (ξ, 0)| * |r| ≤ (A * |r|) * |r| :=
          mul_le_mul_of_nonneg_right (le_trans this (by gcongr)) (abs_nonneg _)
      _ = A * r ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hT0 : ∀ r : ℝ, |r| ≤ δ₀ → |β (r, 0)| ≤ A * |r| ^ 3 := by
    intro r hr
    obtain ⟨ξ, hξ, heq⟩ := mvt0 (h := fun s => β (s, 0)) (h' := fun s => pr β (s, 0))
      (δ := δ₀) (fun w _ => hasDerivAt_pr (hβ.differentiable (by norm_num) _)) hr
    simp only [hg0, sub_zero] at heq
    rw [heq, abs_mul]
    have := hT1 ξ (le_trans hξ hr)
    have hξ2 : ξ ^ 2 ≤ |r| ^ 2 := by rw [← sq_abs]; gcongr
    calc |pr β (ξ, 0)| * |r| ≤ (A * |r| ^ 2) * |r| :=
          mul_le_mul_of_nonneg_right (le_trans this (by gcongr)) (abs_nonneg _)
      _ = A * |r| ^ 3 := by ring
  -- Lipschitz bounds in `u`
  have hU : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F → (∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ → |pv F (r, u)| ≤ A) →
      ∀ r u : ℝ, |r| ≤ δ₀ → |u| ≤ δ₀ → |F (r, u) - F (r, 0)| ≤ A * |u| := by
    intro F hF hFb r u hr hu
    obtain ⟨ξ, hξ, heq⟩ := mvt0 (h := fun w => F (r, w)) (h' := fun w => pv F (r, w)) (δ := δ₀)
      (fun w _ => hasDerivAt_pv (hF.differentiable (by norm_num) _)) hu
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hFb r ξ hr (le_trans hξ hu)) (abs_nonneg _)
  refine ⟨-(α (0, 0)) / 2, b0 / 2, δ₀, A, by linarith, by linarith, hδ₀p, min_le_right _ _, hA1,
    fun r u hr hu => ?_⟩
  obtain ⟨h1, h2⟩ := hbox r u hr hu
  refine ⟨by linarith, h2.le, hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu,
    hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu,
    hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu,
    hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu, hB _ (by simp) r u hr hu, ?_, ?_, ?_⟩
  · have := hU β (hβ.of_le (by norm_num)) (fun r u hr hu => hB _ (by simp) r u hr hu) r u hr hu
    have h0 := hT0 r hr
    have := abs_sub_abs_le_abs_sub (β (r, u)) (β (r, 0))
    linarith
  · have := hU (pr β) (hβ2.of_le (by norm_num)) (fun r u hr hu => hB _ (by simp) r u hr hu)
      r u hr hu
    have h0 := hT1 r hr
    have := abs_sub_abs_le_abs_sub (pr β (r, u)) (pr β (r, 0))
    linarith
  · have := hU (pr (pr β)) hβ1 (fun r u hr hu => hB _ (by simp) r u hr hu) r u hr hu
    have h0 := hT2 r hr
    have := abs_sub_abs_le_abs_sub (pr (pr β) (r, u)) (pr (pr β) (r, 0))
    linarith

/-- The partials of the base `ρ (r, u) = r + r³ α (r, u)` and of the fibre
`Φ (r, u) = u + r² β (r, u)`. -/
@[tmio T, powerlib_foundation] theorem chart_partials {α β : ℝ × ℝ → ℝ}
    (hα : Differentiable ℝ α) (hβ : Differentiable ℝ β) (p : ℝ × ℝ) :
    pr (fun p : ℝ × ℝ => p.1 + p.1 ^ 3 * α p) p = 1 + 3 * p.1 ^ 2 * α p + p.1 ^ 3 * pr α p ∧
    pv (fun p : ℝ × ℝ => p.1 + p.1 ^ 3 * α p) p = p.1 ^ 3 * pv α p ∧
    pr (fun p : ℝ × ℝ => p.2 + p.1 ^ 2 * β p) p = 2 * p.1 * β p + p.1 ^ 2 * pr β p ∧
    pv (fun p : ℝ × ℝ => p.2 + p.1 ^ 2 * β p) p = 1 + p.1 ^ 2 * pv β p := by
  obtain ⟨r, v⟩ := p
  have hρ : Differentiable ℝ (fun p : ℝ × ℝ => p.1 + p.1 ^ 3 * α p) := by fun_prop
  have hΦ : Differentiable ℝ (fun p : ℝ × ℝ => p.2 + p.1 ^ 2 * β p) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hasDerivAt_pr (hρ (r, v))).unique ?_
    have := (hasDerivAt_id' r).add ((hasDerivAt_pow 3 r).mul (hasDerivAt_pr (hα (r, v))))
    exact this.congr_deriv (by simp; ring)
  · refine (hasDerivAt_pv (hρ (r, v))).unique ?_
    have := (hasDerivAt_const v r).add ((hasDerivAt_pv (hα (r, v))).const_mul (r ^ 3))
    exact this.congr_deriv (by simp)
  · refine (hasDerivAt_pr (hΦ (r, v))).unique ?_
    have := (hasDerivAt_const r v).add ((hasDerivAt_pow 2 r).mul (hasDerivAt_pr (hβ (r, v))))
    exact this.congr_deriv (by simp)
  · refine (hasDerivAt_pv (hΦ (r, v))).unique ?_
    have := (hasDerivAt_id' v).add ((hasDerivAt_pv (hβ (r, v))).const_mul (r ^ 2))
    exact this.congr_deriv (by simp)

/-- `C¹` of a function from a continuous strict derivative on an open interval. -/
@[tmio T, powerlib_foundation] private theorem contDiffOn_one_of_strict {f D : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hD : ContinuousOn D s) (hf : ∀ x ∈ s, HasStrictDerivAt f (D x) x) :
    ContDiffOn ℝ 1 f s := by
  have : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f s := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hf x hx).hasDerivAt.differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hD.congr fun x hx => (hf x hx).hasDerivAt.deriv
  simpa using this

/-- `C h r^e → 0` at `0⁺` gives `h → 0` at `0⁺`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_of_pow_bound {h : ℝ → ℝ} {C η : ℝ} {e : ℕ}
    (he : e ≠ 0) (hη : 0 < η) (hb : ∀ r ∈ Ioo 0 η, |h r| ≤ C * r ^ e) :
    Tendsto h (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => C * r ^ e) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => C * r ^ e) (𝓝 0) (𝓝 (C * 0 ^ e)) :=
      ((continuous_pow e).const_mul C).tendsto 0
    rw [zero_pow he, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  rw [Real.norm_eq_abs]
  exact hb r hr

/-! ### Elementary estimates for the normalized chart -/

@[tmio T, powerlib_foundation] private theorem abs_le_of_sum {x y X Y : ℝ} (hx : |x| ≤ X)
    (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  le_trans (abs_add_le _ _) (add_le_add hx hy)

@[tmio T, powerlib_foundation] private theorem abs_cmul {c x X : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ X) :
    |c * x| ≤ c * X := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hx hc

/-- The level-0 bounds of `graph_hasStrictDerivAt` in the normalized chart. -/
@[tmio T, powerlib_foundation] private theorem est_lvl0 {r v a b A κ η Al Ar Av Pv F : ℝ}
    (hr0 : 0 < r) (hrη : r < η) (hη1 : η < 1) (hA1 : 1 ≤ A) (hb : 0 < b)
    (hAb : A * η ≤ b / 40) (hAa : A * η ≤ a / 2) (hA40 : A * η ≤ 1 / 40)
    (hAκ : A * κ ≤ A * (1 / 40 * η)) (hv : |v| ≤ κ * r)
    (hAl : Al ≤ -a) (hAlA : |Al| ≤ A) (hArA : |Ar| ≤ A) (hAvA : |Av| ≤ A) (hPv : b ≤ Pv)
    (hPvA : |Pv| ≤ A) (hF : |F| ≤ 3 * A * r ^ 4 + 3 * A * r * |v|) :
    1 / 2 ≤ 1 + 3 * r ^ 2 * Al + r ^ 3 * Ar ∧ 1 + 3 * r ^ 2 * Al + r ^ 3 * Ar ≤ 1 ∧
      |r ^ 3 * Av| ≤ b / 10 * r ^ 2 ∧ 1 + b * r ^ 2 ≤ 1 + r ^ 2 * Pv ∧
      1 + r ^ 2 * Pv ≤ 2 ∧ |F| ≤ b / 10 * r ^ 2 := by
  have hAr : A * r ≤ A * η := mul_le_mul_of_nonneg_left hrη.le (by linarith)
  have hr1 : r < 1 := lt_trans hrη hη1
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  rw [abs_le] at hAlA hArA hPvA
  have t1 : 3 * r ^ 2 * (-A) ≤ 3 * r ^ 2 * Al := by nlinarith
  have t2 : r ^ 3 * (-A) ≤ r ^ 3 * Ar := by nlinarith
  have t3 : r ^ 3 * Ar ≤ r ^ 3 * A := by nlinarith
  have t4 : A * r ^ 2 ≤ 1 / 40 := by nlinarith
  have t5 : A * r ^ 3 ≤ a / 2 * r ^ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith, by nlinarith, ?_⟩
  · rw [abs_mul, abs_of_pos hr3]
    have : r ^ 3 * |Av| ≤ r ^ 3 * A := mul_le_mul_of_nonneg_left hAvA hr3.le
    nlinarith
  · have h1 : 3 * A * r * |v| ≤ 3 * A * r * (κ * r) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have h2 : A * r ^ 2 ≤ b / 40 * r := by nlinarith
    have h3 : A * κ ≤ b / 1600 := by nlinarith
    have h4 : A * r ^ 4 ≤ b / 40 * r ^ 2 := by
      have e : A * r ^ 4 = A * r ^ 2 * r ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
      have h5 : b / 40 * r * r ^ 2 ≤ b / 40 * r ^ 2 := by
        have := mul_le_mul_of_nonneg_left hr1.le (by positivity : (0:ℝ) ≤ b / 40 * r ^ 2)
        linarith [mul_comm (b / 40 * r) (r ^ 2)]
      linarith
    have h6 : 3 * A * r * (κ * r) = 3 * (A * κ) * r ^ 2 := by ring
    have h7 : 3 * (A * κ) * r ^ 2 ≤ 3 * (b / 1600) * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
    have hbr : 0 ≤ b * r ^ 2 := by positivity
    calc |F| ≤ 3 * A * r ^ 4 + 3 * A * r * |v| := hF
      _ ≤ 3 * A * r ^ 4 + 3 * A * r * (κ * r) := by linarith
      _ = 3 * (A * r ^ 4) + 3 * (A * κ) * r ^ 2 := by ring
      _ ≤ 3 * (b / 40 * r ^ 2) + 3 * (b / 1600) * r ^ 2 := by linarith
      _ ≤ b / 10 * r ^ 2 := by linarith

set_option maxHeartbeats 1000000 in
/-- The coefficient bounds of the level-1 chart. -/
@[tmio T, powerlib_foundation] private theorem est_coef {r W A C₂ a b : ℝ}
    {Bt Pr PrPr Pv PvPr PrPv PvPv Al Ar Av ArAr AvAr ArAv AvAv D : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hWr : W * r ≤ 1 / 40) (hAW : A ≤ W) (hW1 : 1 ≤ W)
    (hC₂W : C₂ ≤ W) (hAr : A * r ≤ a / 2) (hBt : |Bt| ≤ W * r ^ 3) (hPr : |Pr| ≤ W * r ^ 2)
    (hPrPr : |PrPr| ≤ W * r) (hPv : |Pv| ≤ A) (hPvPr : |PvPr| ≤ A) (hPrPv : |PrPv| ≤ A)
    (hPvPv : |PvPv| ≤ A) (hAl : Al ≤ -a) (hAlA : |Al| ≤ A) (hArA : |Ar| ≤ A) (hAvA : |Av| ≤ A)
    (hArAr : |ArAr| ≤ A) (hAvAr : |AvAr| ≤ A) (hArAv : |ArAv| ≤ A) (hAvAv : |AvAv| ≤ A)
    (hD2 : |D| ≤ C₂ * r ^ 2) (hD1 : |D| ≤ 1) (hPvb : b ≤ Pv) (ha : 0 < a) :
    |2 * r * Bt + r ^ 2 * Pr| ≤ 3 * W * r ^ 4 ∧
    |2 * Bt + 2 * r * (Pr + Pv * D) + (2 * r * Pr + r ^ 2 * (PrPr + PvPr * D))| ≤
      10 * W ^ 2 * r ^ 3 ∧
    |1 + r ^ 2 * Pv - 1| ≤ W * r ^ 2 ∧
    |2 * r * Pv + r ^ 2 * (PrPv + PvPv * D)| ≤ 4 * W * r ∧
    9 / 10 ≤ 1 + 3 * r ^ 2 * Al + r ^ 3 * Ar ∧
    1 + 3 * r ^ 2 * Al + r ^ 3 * Ar ≤ 1 - 2 * a * r ^ 2 ∧
    |6 * r * Al + 3 * r ^ 2 * (Ar + Av * D) + (3 * r ^ 2 * Ar + r ^ 3 * (ArAr + AvAr * D))| ≤
      17 * W * r ∧
    |r ^ 3 * Av| ≤ A * r ^ 3 ∧
    |3 * r ^ 2 * Av + r ^ 3 * (ArAv + AvAv * D)| ≤ 5 * W * r ^ 2 ∧
    1 + b * r ^ 2 ≤ 1 + r ^ 2 * Pv := by
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith
  have hr4 : r ^ 4 ≤ r ^ 3 := by nlinarith
  have hr0' : 0 ≤ r := hr0.le
  have hW0 : 0 ≤ W := by linarith
  have hW2 : W ≤ W ^ 2 := by nlinarith
  have hDW : |D| ≤ W * r ^ 2 := le_trans hD2 (mul_le_mul_of_nonneg_right hC₂W (sq_nonneg r))
  have hP1 : ∀ x : ℝ, |x| ≤ A → |x * D| ≤ W * (W * r ^ 2) := fun x hx =>
    amul (le_trans hx hAW) hDW
  have hP2 : ∀ x : ℝ, |x| ≤ A → |x * D| ≤ W := fun x hx => by
    have := amul hx hD1; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_cmul (by positivity : (0:ℝ) ≤ 2 * r) hBt
    have h2 := abs_cmul (sq_nonneg r) hPr
    have := abs_le_of_sum h1 h2
    nlinarith
  · have t1 := abs_cmul (by norm_num : (0:ℝ) ≤ 2) hBt
    have t3 := abs_cmul (by positivity : (0:ℝ) ≤ 2 * r) (abs_le_of_sum hPr (hP1 Pv hPv))
    have t4 := abs_cmul (by positivity : (0:ℝ) ≤ 2 * r) hPr
    have t6 := abs_cmul (sq_nonneg r) (abs_le_of_sum hPrPr (hP1 PvPr hPvPr))
    have := abs_le_of_sum (abs_le_of_sum t1 t3) (abs_le_of_sum t4 t6)
    have e1 : 2 * (W * r ^ 3) + 2 * r * (W * r ^ 2 + W * (W * r ^ 2)) +
        (2 * r * (W * r ^ 2) + r ^ 2 * (W * r + W * (W * r ^ 2))) ≤ 10 * W ^ 2 * r ^ 3 := by
      have h1 : W * r ^ 4 ≤ W * r ^ 3 := mul_le_mul_of_nonneg_left hr4 hW0
      have h2 : W * r ^ 3 ≤ W ^ 2 * r ^ 3 := mul_le_mul_of_nonneg_right hW2 (by positivity)
      have h3 : W ^ 2 * r ^ 4 ≤ W ^ 2 * r ^ 3 := mul_le_mul_of_nonneg_left hr4 (sq_nonneg W)
      have e : 2 * (W * r ^ 3) + 2 * r * (W * r ^ 2 + W * (W * r ^ 2)) +
          (2 * r * (W * r ^ 2) + r ^ 2 * (W * r + W * (W * r ^ 2))) =
          7 * (W * r ^ 3) + 2 * (W ^ 2 * r ^ 3) + W ^ 2 * r ^ 4 := by ring
      rw [e]; linarith
    linarith
  · rw [add_sub_cancel_left]
    have := abs_cmul (sq_nonneg r) (le_trans hPv hAW)
    linarith [mul_comm W (r ^ 2)]
  · have t1 := abs_cmul (by positivity : (0:ℝ) ≤ 2 * r) (le_trans hPv hAW)
    have t2 := abs_cmul (sq_nonneg r) (abs_le_of_sum (le_trans hPrPv hAW) (hP2 PvPv hPvPv))
    have := abs_le_of_sum t1 t2
    have : r ^ 2 * (W + W) ≤ 2 * W * r := by
      have := mul_le_mul_of_nonneg_left hr2 (by linarith : (0:ℝ) ≤ 2 * W)
      linarith [mul_comm (2 * W) (r ^ 2)]
    linarith
  · rw [abs_le] at hAlA hArA
    have h1 : 3 * r ^ 2 * (-A) ≤ 3 * r ^ 2 * Al := mul_le_mul_of_nonneg_left hAlA.1 (by positivity)
    have h2 : r ^ 3 * (-A) ≤ r ^ 3 * Ar := mul_le_mul_of_nonneg_left hArA.1 (by positivity)
    have hA0 : 0 ≤ A := le_trans (abs_nonneg _) hAvA
    have h3 : A * r ≤ W * r := mul_le_mul_of_nonneg_right hAW hr0'
    have h4 : A * r ^ 2 ≤ A * r := mul_le_mul_of_nonneg_left hr2 hA0
    have h5 : A * r ^ 3 ≤ A * r ^ 2 := mul_le_mul_of_nonneg_left hr3 hA0
    have e1 : 3 * r ^ 2 * (-A) = -(3 * (A * r ^ 2)) := by ring
    have e2 : r ^ 3 * (-A) = -(A * r ^ 3) := by ring
    linarith
  · rw [abs_le] at hArA
    have h1 : r ^ 3 * Ar ≤ r ^ 3 * A := mul_le_mul_of_nonneg_left hArA.2 (by positivity)
    have h2 : A * r * r ^ 2 ≤ a / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hAr (sq_nonneg r)
    have h3 : 3 * r ^ 2 * Al ≤ 3 * r ^ 2 * (-a) := mul_le_mul_of_nonneg_left hAl (by positivity)
    have e1 : A * r * r ^ 2 = r ^ 3 * A := by ring
    have e2 : 3 * r ^ 2 * (-a) = -(3 * (a * r ^ 2)) := by ring
    have e3 : a / 2 * r ^ 2 = 1 / 2 * (a * r ^ 2) := by ring
    have e4 : 2 * a * r ^ 2 = 2 * (a * r ^ 2) := by ring
    have : 0 ≤ a * r ^ 2 := by positivity
    linarith
  · have t1 := abs_cmul (by positivity : (0:ℝ) ≤ 6 * r) (le_trans hAlA hAW)
    have t2 := abs_cmul (by positivity : (0:ℝ) ≤ 3 * r ^ 2)
      (abs_le_of_sum (le_trans hArA hAW) (hP2 Av hAvA))
    have t3 := abs_cmul (by positivity : (0:ℝ) ≤ 3 * r ^ 2) (le_trans hArA hAW)
    have t4 := abs_cmul (by positivity : (0:ℝ) ≤ r ^ 3)
      (abs_le_of_sum (le_trans hArAr hAW) (hP2 AvAr hAvAr))
    have := abs_le_of_sum (abs_le_of_sum t1 t2) (abs_le_of_sum t3 t4)
    have : 6 * r * W + 3 * r ^ 2 * (W + W) + (3 * r ^ 2 * W + r ^ 3 * (W + W)) ≤ 17 * W * r := by
      have h1 : W * r ^ 2 ≤ W * r := mul_le_mul_of_nonneg_left hr2 hW0
      have h2 : W * r ^ 3 ≤ W * r ^ 2 := mul_le_mul_of_nonneg_left hr3 hW0
      have e : 6 * r * W + 3 * r ^ 2 * (W + W) + (3 * r ^ 2 * W + r ^ 3 * (W + W)) =
          6 * (W * r) + 9 * (W * r ^ 2) + 2 * (W * r ^ 3) := by ring
      rw [e]; linarith
    linarith
  · have := abs_cmul (by positivity : (0:ℝ) ≤ r ^ 3) hAvA
    linarith [mul_comm A (r ^ 3)]
  · have t1 := abs_cmul (by positivity : (0:ℝ) ≤ 3 * r ^ 2) (le_trans hAvA hAW)
    have t2 := abs_cmul (by positivity : (0:ℝ) ≤ r ^ 3)
      (abs_le_of_sum (le_trans hArAv hAW) (hP2 AvAv hAvAv))
    have := abs_le_of_sum t1 t2
    have : 3 * r ^ 2 * W + r ^ 3 * (W + W) ≤ 5 * W * r ^ 2 := by nlinarith
    linarith
  · nlinarith

/-- The denominator of the level-1 chart. -/
@[tmio T, powerlib_foundation] private theorem est_den {r W A Cc Ec v : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hW0 : 0 ≤ W) (hWr : W * r ≤ 1 / 40) (hAW : A ≤ W) (hv : |v| ≤ 1)
    (hC0 : 9 / 10 ≤ Cc)
    (hC1 : Cc ≤ 1) (hE : |Ec| ≤ A * r ^ 3) :
    7 / 8 ≤ Cc + Ec * v ∧ Cc + Ec * v ≤ 9 / 8 ∧ |Ec * v| ≤ W * r ^ 3 := by
  have h1 : |Ec * v| ≤ A * r ^ 3 * 1 := amul hE hv
  have h2 : A * r ^ 3 ≤ W * r ^ 3 := mul_le_mul_of_nonneg_right hAW (by positivity)
  have h3 : W * r ^ 3 ≤ 1 / 40 := by
    have : r ^ 3 ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
    have := mul_le_mul_of_nonneg_left this hW0
    rw [pow_one] at this
    linarith
  have h4 : |Ec * v| ≤ W * r ^ 3 := by linarith
  rw [abs_le] at h4
  exact ⟨by linarith, by linarith, abs_le.2 h4⟩

/-- The bound of `∂ᵣ` of the level-1 chart. -/
@[tmio T, powerlib_foundation] private theorem est_pr {r W Ac Ac' Bc Bc' Cc Cc' Ec Ec' v : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hW1 : 1 ≤ W) (hWr : W * r ≤ 1 / 40) (hv : |v| ≤ 1)
    (hA : |Ac| ≤ 3 * W * r ^ 4) (hA' : |Ac'| ≤ 10 * W ^ 2 * r ^ 3) (hB : |Bc - 1| ≤ W * r ^ 2)
    (hB' : |Bc'| ≤ 4 * W * r) (hC' : |Cc'| ≤ 17 * W * r) (hE' : |Ec'| ≤ 5 * W * r ^ 2)
    (hd1 : 7 / 8 ≤ Cc + Ec * v) (hd2 : Cc + Ec * v ≤ 9 / 8) :
    |((Ac' + Bc' * v) * (Cc + Ec * v) - (Ac + Bc * v) * (Cc' + Ec' * v)) / (Cc + Ec * v) ^ 2| ≤
      110 * W ^ 2 * (r ^ 3 + r * |v|) := by
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr4 : r ^ 4 ≤ r ^ 3 := by nlinarith
  have hW0 : 0 ≤ W := by linarith
  have hW2 : W ≤ W ^ 2 := by nlinarith
  have hBc2 : |Bc| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub Bc 1
    rw [abs_one] at this
    have : W * r ^ 2 ≤ 1 := by nlinarith
    linarith
  have t1 : |Ac' + Bc' * v| ≤ 10 * W ^ 2 * r ^ 3 + 4 * W * r * |v| :=
    abs_le_of_sum hA' (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB' (abs_nonneg _))
  have t2 : |(Ac' + Bc' * v) * (Cc + Ec * v)| ≤ (10 * W ^ 2 * r ^ 3 + 4 * W * r * |v|) * (9 / 8) :=
    amul t1 (by rw [abs_of_pos (by linarith)]; exact hd2)
  have t3 : |Ac + Bc * v| ≤ 3 * W * r ^ 4 + 2 * |v| :=
    abs_le_of_sum hA (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hBc2 (abs_nonneg _))
  have t4 : |Cc' + Ec' * v| ≤ 17 * W * r + 5 * W * r ^ 2 :=
    abs_le_of_sum hC' (by have := amul hE' hv; linarith)
  have t5 := amul t3 t4
  have t6 := abs_sub_le_sum ((Ac' + Bc' * v) * (Cc + Ec * v)) ((Ac + Bc * v) * (Cc' + Ec' * v))
  have hv0 := abs_nonneg v
  have e1 : (3 * W * r ^ 4 + 2 * |v|) * (17 * W * r + 5 * W * r ^ 2) ≤
      66 * W ^ 2 * r ^ 3 + 44 * W * r * |v| := by
    have h1 : 5 * W * r ^ 2 ≤ 5 * W * r := mul_le_mul_of_nonneg_left hr2 (by positivity)
    have h2 : 17 * W * r + 5 * W * r ^ 2 ≤ 22 * W * r := by linarith
    have h3 : (3 * W * r ^ 4 + 2 * |v|) * (17 * W * r + 5 * W * r ^ 2) ≤
        (3 * W * r ^ 4 + 2 * |v|) * (22 * W * r) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : (3 * W * r ^ 4 + 2 * |v|) * (22 * W * r) =
        66 * (W ^ 2 * r ^ 5) + 44 * (W * r * |v|) := by
      ring
    have h5 : W ^ 2 * r ^ 5 ≤ W ^ 2 * r ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by norm_num)) (sq_nonneg W)
    have e' : 66 * W ^ 2 * r ^ 3 + 44 * W * r * |v| =
        66 * (W ^ 2 * r ^ 3) + 44 * (W * r * |v|) := by
      ring
    linarith
  have key : |(Ac' + Bc' * v) * (Cc + Ec * v) - (Ac + Bc * v) * (Cc' + Ec' * v)| ≤
      80 * W ^ 2 * (r ^ 3 + r * |v|) := by
    have hWv : W * r * |v| ≤ W ^ 2 * r * |v| := by
      have := mul_le_mul_of_nonneg_right hW2 (by positivity : (0:ℝ) ≤ r * |v|)
      linarith [mul_assoc W r |v|, mul_assoc (W ^ 2) r |v|]
    have h1 : |(Ac' + Bc' * v) * (Cc + Ec * v) - (Ac + Bc * v) * (Cc' + Ec' * v)| ≤
        (10 * W ^ 2 * r ^ 3 + 4 * W * r * |v|) * (9 / 8) +
          (66 * W ^ 2 * r ^ 3 + 44 * W * r * |v|) := by linarith
    have e1' : (10 * W ^ 2 * r ^ 3 + 4 * W * r * |v|) * (9 / 8) +
        (66 * W ^ 2 * r ^ 3 + 44 * W * r * |v|) =
        309 / 4 * (W ^ 2 * r ^ 3) + 97 / 2 * (W * r * |v|) := by ring
    have e2' : 80 * W ^ 2 * (r ^ 3 + r * |v|) = 80 * (W ^ 2 * r ^ 3) + 80 * (W ^ 2 * r * |v|) := by
      ring
    have : 0 ≤ W ^ 2 * r ^ 3 := by positivity
    have : 0 ≤ W ^ 2 * r * |v| := by positivity
    linarith
  have hd0 : 0 ≤ Cc + Ec * v := by linarith
  have hsq : (49 / 64 : ℝ) ≤ (Cc + Ec * v) ^ 2 := by
    have := mul_le_mul hd1 hd1 (by norm_num) hd0
    linarith [sq (Cc + Ec * v)]
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (Cc + Ec * v) ^ 2), div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ 110 * W ^ 2 * (r ^ 3 + r * |v|) := by positivity
  have := mul_le_mul_of_nonneg_left hsq hpos
  have : 0 ≤ W ^ 2 * (r ^ 3 + r * |v|) := by positivity
  nlinarith

/-- The bounds of `∂ᵥ` of the level-1 chart. -/
@[tmio T, powerlib_foundation] private theorem est_pv {r W A b Ac Bc Cc Ec v : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hW0 : 0 ≤ W) (hb : 0 < b) (hWr : W * r ≤ 1 / 40) (hWb : W * r ≤ b / 40)
    (hAW : A ≤ W)
    (hbr : b * r ^ 2 ≤ 1 / 40) (hv : |v| ≤ 1) (hA : |Ac| ≤ 3 * W * r ^ 4)
    (hB : |Bc - 1| ≤ W * r ^ 2) (hBb : 1 + b * r ^ 2 ≤ Bc) (hC0 : 9 / 10 ≤ Cc) (hC1 : Cc ≤ 1)
    (hE : |Ec| ≤ A * r ^ 3) :
    1 + b / 2 * r ^ 2 ≤ (Bc * Cc - Ac * Ec) / (Cc + Ec * v) ^ 2 ∧
      (Bc * Cc - Ac * Ec) / (Cc + Ec * v) ^ 2 ≤ 2 := by
  obtain ⟨hd1, hd2, hEv⟩ := est_den hr0 hr1 hW0 hWr hAW hv hC0 hC1 hE
  have hEW : |Ec| ≤ W * r ^ 3 := le_trans hE (mul_le_mul_of_nonneg_right hAW (by positivity))
  have hAE : |Ac * Ec| ≤ 3 * W * r ^ 4 * (W * r ^ 3) := amul hA hEW
  rw [abs_le] at hAE hEv hB
  have hr3 : W * r ^ 3 ≤ r ^ 2 / 40 := by
    have : W * r ^ 3 = (W * r) * r ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hWr (sq_nonneg r)
    linarith
  have h7 : 3 * W * r ^ 4 * (W * r ^ 3) ≤ b / 100 * r ^ 2 := by
    have e1 : 3 * W * r ^ 4 = 3 * (W * r) * r ^ 3 := by ring
    have e2 : 3 * (W * r) * r ^ 3 ≤ 3 * (b / 40) * r ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e3 : r ^ 3 * (W * r ^ 3) ≤ r ^ 3 * (r ^ 2 / 40) :=
      mul_le_mul_of_nonneg_left hr3 (by positivity)
    have e4 : r ^ 5 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
    have e3' : 3 * W * r ^ 4 ≤ 3 * (b / 40) * r ^ 3 := by rw [e1]; exact e2
    have p1 : 3 * W * r ^ 4 * (W * r ^ 3) ≤ 3 * (b / 40) * r ^ 3 * (r ^ 2 / 40) :=
      mul_le_mul e3' hr3 (by positivity) (by positivity)
    have p2 : 3 * (b / 40) * r ^ 3 * (r ^ 2 / 40) = 3 * b / 1600 * r ^ 5 := by ring
    have p3 : 3 * b / 1600 * r ^ 5 ≤ 3 * b / 1600 * r ^ 2 :=
      mul_le_mul_of_nonneg_left e4 (by positivity)
    linarith
  have hd0 : 0 < Cc + Ec * v := by linarith
  have hsqpos : 0 < (Cc + Ec * v) ^ 2 := by positivity
  have hWr3 : 0 ≤ W * r ^ 3 := by positivity
  have hWr340 : W * r ^ 3 ≤ 1 / 40 := by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    linarith
  have hsq : (Cc + Ec * v) ^ 2 ≤ Cc ^ 2 + 3 * W * r ^ 3 := by
    have h1 : Cc * (Ec * v) ≤ Cc * (W * r ^ 3) := mul_le_mul_of_nonneg_left hEv.2 (by linarith)
    have h2 : Cc * (W * r ^ 3) ≤ W * r ^ 3 := mul_le_of_le_one_left hWr3 hC1
    have h3 : (Ec * v) ^ 2 ≤ (W * r ^ 3) ^ 2 := sq_le_sq' hEv.1 hEv.2
    have h4 : (W * r ^ 3) ^ 2 ≤ W * r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hWr340 hWr3
      nlinarith
    have e : (Cc + Ec * v) ^ 2 = Cc ^ 2 + 2 * (Cc * (Ec * v)) + (Ec * v) ^ 2 := by ring
    linarith
  have hCsq : Cc ^ 2 ≤ Cc := by
    have := mul_le_mul_of_nonneg_left hC1 (by linarith : (0:ℝ) ≤ Cc)
    linarith [sq Cc]
  constructor
  · rw [le_div_iff₀ hsqpos]
    have hBC : (1 + b * r ^ 2) * Cc ≤ Bc * Cc := mul_le_mul_of_nonneg_right hBb (by linarith)
    have hW3 : 4 * W * r ^ 3 ≤ b / 10 * r ^ 2 := by
      have : 4 * W * r ^ 3 = 4 * (W * r) * r ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hWb (sq_nonneg r)
      linarith
    have ht0 : 0 ≤ b / 2 * r ^ 2 := by positivity
    have L1 : (1 + b / 2 * r ^ 2) * (Cc + Ec * v) ^ 2 ≤
        (1 + b / 2 * r ^ 2) * (Cc ^ 2 + 3 * W * r ^ 3) :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    have L2 : (1 + b / 2 * r ^ 2) * Cc ^ 2 ≤ (1 + b / 2 * r ^ 2) * Cc :=
      mul_le_mul_of_nonneg_left hCsq (by linarith)
    have L3 : (1 + b / 2 * r ^ 2) * (3 * W * r ^ 3) ≤ 4 * (W * r ^ 3) := by
      have : 1 + b / 2 * r ^ 2 ≤ 4 / 3 := by linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 3 * W * r ^ 3)
      linarith
    have L4 : b / 2 * r ^ 2 * (9 / 10) ≤ b / 2 * r ^ 2 * Cc := mul_le_mul_of_nonneg_left hC0 ht0
    have e : (1 + b / 2 * r ^ 2) * (Cc ^ 2 + 3 * W * r ^ 3) =
        (1 + b / 2 * r ^ 2) * Cc ^ 2 + (1 + b / 2 * r ^ 2) * (3 * W * r ^ 3) := by ring
    have e2 : (1 + b * r ^ 2) * Cc = (1 + b / 2 * r ^ 2) * Cc + b / 2 * r ^ 2 * Cc := by ring
    linarith
  · rw [div_le_iff₀ hsqpos]
    have hWr2 : W * r ^ 2 ≤ 1 / 40 := by
      have : r ^ 2 ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
      have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ W)
      rw [pow_one] at this; linarith
    have hd78 : 49 / 64 ≤ (Cc + Ec * v) ^ 2 := by
      have := mul_le_mul hd1 hd1 (by norm_num) hd0.le
      linarith [sq (Cc + Ec * v)]
    have hBC : Bc * Cc ≤ (1 + W * r ^ 2) * 1 := by
      have hB2 : Bc ≤ 1 + W * r ^ 2 := by linarith [hB.2]
      exact mul_le_mul hB2 hC1 (by linarith) (by linarith)
    linarith

set_option maxHeartbeats 4000000 in
/-- **`C²` of the invariant graph in a normalized parabolic chart.** Let `α`, `β` be `C³` with
`α (0,0) < 0 < ∂ᵤβ (0,0)` and `β (·, 0)` vanishing to order `2` at `0`. If `φ` is continuous
on `[0, r₁)`, `φ 0 = 0`, and the graph is invariant,
`φ (r + r³ α (r, φ r)) = φ r + r² β (r, φ r)` on `(0, r₁)`, then `φ` is `C²` on some `[0, η)`
with `φ'(0) = φ''(0) = 0` (one-sided). -/
@[tmio T, powerlib_foundation] theorem parabolic_graph_contDiff_two_normalized
    {α β : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {r₁ : ℝ} (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (ha : α (0, 0) < 0) (hb : 0 < deriv (fun u => β (0, u)) 0)
    (hβ0 : ∀ i ≤ 2, iteratedDeriv i (fun r => β (r, 0)) 0 = 0)
    (hr₁ : 0 < r₁) (hφc : ContinuousOn φ (Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Ioo 0 r₁, φ (r + r ^ 3 * α (r, φ r)) = φ r + r ^ 2 * β (r, φ r)) :
    ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ 2 φ (Ico 0 η) ∧
      derivWithin φ (Ici 0) 0 = 0 ∧ iteratedDerivWithin 2 φ (Ici 0) 0 = 0 := by
  obtain ⟨a, b, δ₀, A, ha0, hb0, hδ₀, hδ₀1, hA1, hbox⟩ := normalized_box hα hβ ha hb hβ0
  have hαd : Differentiable ℝ α := hα.differentiable (by norm_num)
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  set ρ : ℝ × ℝ → ℝ := fun p => p.1 + p.1 ^ 3 * α p with hρdef
  set Φ : ℝ × ℝ → ℝ := fun p => p.2 + p.1 ^ 2 * β p with hΦdef
  have hpart := chart_partials hαd hβd
  have fρr : ∀ r v : ℝ, fderiv ℝ ρ (r, v) (1, 0) = 1 + 3 * r ^ 2 * α (r, v) + r ^ 3 * pr α (r, v) :=
    fun r v => (hpart (r, v)).1
  have fρv : ∀ r v : ℝ, fderiv ℝ ρ (r, v) (0, 1) = r ^ 3 * pv α (r, v) :=
    fun r v => (hpart (r, v)).2.1
  have fΦr : ∀ r v : ℝ, fderiv ℝ Φ (r, v) (1, 0) = 2 * r * β (r, v) + r ^ 2 * pr β (r, v) :=
    fun r v => (hpart (r, v)).2.2.1
  have fΦv : ∀ r v : ℝ, fderiv ℝ Φ (r, v) (0, 1) = 1 + r ^ 2 * pv β (r, v) :=
    fun r v => (hpart (r, v)).2.2.2
  have hρ3 : ContDiff ℝ 3 ρ := contDiff_fst.add ((contDiff_fst.pow 3).mul hα)
  have hΦ3 : ContDiff ℝ 3 Φ := contDiff_snd.add ((contDiff_fst.pow 2).mul hβ)
  -- continuity of `φ` at `0`
  obtain ⟨t₀, ht₀, hφδ⟩ : ∃ t₀ > 0, ∀ r ∈ Ico 0 r₁, r < t₀ → |φ r| < δ₀ := by
    have := hφc 0 ⟨le_rfl, hr₁⟩
    rw [Metric.continuousWithinAt_iff] at this
    obtain ⟨t, ht, h⟩ := this δ₀ hδ₀
    refine ⟨t, ht, fun r hr hrt => ?_⟩
    have := h hr (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hrt)
    rwa [Real.dist_eq, hφ0, sub_zero] at this
  set C₃ := A / b with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have ev : ∀ t : ℝ, 0 < t → ∀ᶠ η in 𝓝[>] (0 : ℝ), η < t := fun t ht =>
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, hη0'⟩ :=
    ((((((((ev δ₀ hδ₀).and (ev r₁ hr₁)).and (ev t₀ ht₀)).and (ev 1 one_pos)).and
      (ev (b / (40 * A * (1 + C₃))) (by positivity))).and (ev (a / (2 * A)) (by positivity))).and
      (ev (1 / (40 * A * (1 + b))) (by positivity))).and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη0'
  -- elementary consequences of the choice of `η`
  have hAC : A ≤ A * (1 + C₃) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hAηC : A * (1 + C₃) * η ≤ b / 40 := by
    rw [lt_div_iff₀ (by positivity)] at e5; linarith
  have hAη : A * η ≤ b / 40 :=
    le_trans (mul_le_mul_of_nonneg_right hAC hη0.le) hAηC
  have hAηa : A * η ≤ a / 2 := by
    rw [lt_div_iff₀ (by positivity)] at e6; linarith
  have hA1b : A ≤ A * (1 + b) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hAη1 : A * η ≤ 1 / 40 := by
    rw [lt_div_iff₀ (by positivity)] at e7
    have := mul_le_mul_of_nonneg_right hA1b hη0.le
    linarith
  have hbη : b * η ≤ 1 / 40 := by
    rw [lt_div_iff₀ (by positivity)] at e7
    have : b * η ≤ A * (1 + b) * η :=
      mul_le_mul_of_nonneg_right (by nlinarith) hη0.le
    linarith
  have hηI : ∀ r ∈ Ioo 0 η, 0 < r ∧ r < 1 ∧ r ≤ δ₀ ∧ r ∈ Ioo 0 r₁ ∧ |φ r| ≤ δ₀ := by
    intro r hr
    refine ⟨hr.1, by linarith [hr.2], by linarith [hr.2], ⟨hr.1, by linarith [hr.2]⟩, ?_⟩
    exact (hφδ r ⟨hr.1.le, by linarith [hr.2]⟩ (by linarith [hr.2])).le
  have hArη : ∀ r ∈ Ioo 0 η, A * r ≤ A * η := fun r hr =>
    mul_le_mul_of_nonneg_left hr.2.le (by linarith)
  -- the base map
  set R : ℝ → ℝ := fun r => r + r ^ 3 * α (r, φ r) with hRdef
  have hRb : ∀ r ∈ Ioo 0 η, R r ∈ Ioo 0 η ∧ R r ≤ r ∧ r - A * r ^ 3 ≤ R r := by
    intro r hr
    obtain ⟨hr0, hr1, hrδ, -, hφr⟩ := hηI r hr
    have hb' := hbox r (φ r) (by rw [abs_of_pos hr0]; exact hrδ) hφr
    have hαle := hb'.1
    have hαA := hb'.2.2.1
    rw [abs_le] at hαA
    have hr3 : 0 < r ^ 3 := by positivity
    have hAr2 : A * r ^ 2 ≤ 1 / 40 := by
      have := hArη r hr; nlinarith
    have hs : R r = r + r ^ 3 * α (r, φ r) := rfl
    have h1 : r ^ 3 * α (r, φ r) ≤ 0 := by nlinarith
    have h2 : -(A * r ^ 3) ≤ r ^ 3 * α (r, φ r) := by nlinarith
    have h3 : A * r ^ 3 ≤ r / 40 := by nlinarith
    refine ⟨⟨by rw [hs]; linarith, by rw [hs]; linarith [hr.2]⟩, by rw [hs]; linarith,
      by rw [hs]; linarith⟩
  -- decay of `φ`
  have hφdec : ∀ r ∈ Ioo 0 η, |φ r| ≤ A / b * r ^ 3 := by
    refine decay_of_growth (h := φ) (R := R) (K := A) (B := δ₀) 3 hb0 (by linarith)
      (by nlinarith) (by linarith) (fun r hr => (hRb r hr).1) (fun r hr => (hRb r hr).2.1)
      (fun r hr => (hRb r hr).2.2) (fun r hr => (hηI r hr).2.2.2.2) (fun r hr => ?_)
    obtain ⟨hr0, hr1, hrδ, hrr₁, hφr⟩ := hηI r hr
    have hrabs : |r| ≤ δ₀ := by rw [abs_of_pos hr0]; exact hrδ
    have hφR : φ (R r) = φ r + r ^ 2 * β (r, φ r) := hinv r hrr₁
    obtain ⟨ξ, hξ, hξeq⟩ := mvt0 (h := fun w => β (r, w)) (h' := fun w => pv β (r, w)) (δ := δ₀)
      (fun w _ => hasDerivAt_pv (hβd _)) hφr
    have hpv := (hbox r ξ hrabs (le_trans hξ hφr)).2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hβ0r, -, -⟩ := hbox r 0 hrabs (by simp [hδ₀.le])
    simp only [abs_zero, mul_zero, add_zero] at hβ0r
    rw [abs_of_pos hr0] at hβ0r
    have heq : φ (R r) = φ r * (1 + r ^ 2 * pv β (r, ξ)) + r ^ 2 * β (r, 0) := by
      rw [hφR]
      have : β (r, φ r) = β (r, 0) + pv β (r, ξ) * φ r := by linarith
      rw [this]; ring
    have hpos : 0 < 1 + r ^ 2 * pv β (r, ξ) := by
      have : 0 ≤ r ^ 2 * pv β (r, ξ) := mul_nonneg (sq_nonneg r) (by linarith)
      linarith
    have h1 : (1 + b * r ^ 2) * |φ r| ≤ |φ r * (1 + r ^ 2 * pv β (r, ξ))| := by
      rw [abs_mul, abs_of_pos hpos, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by have := mul_le_mul_of_nonneg_left hpv (sq_nonneg r); linarith) (abs_nonneg _)
    have h2 : |r ^ 2 * β (r, 0)| ≤ A * r ^ 5 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r ^ 2 * |β (r, 0)| ≤ r ^ 2 * (A * r ^ 3) :=
            mul_le_mul_of_nonneg_left hβ0r (sq_nonneg r)
        _ = A * r ^ 5 := by ring
    rw [heq]
    have := abs_add_le (φ r * (1 + r ^ 2 * pv β (r, ξ)) + r ^ 2 * β (r, 0)) (-(r ^ 2 * β (r, 0)))
    rw [abs_neg, add_neg_cancel_right] at this
    show (1 + b * r ^ 2) * |φ r| - A * r ^ (3 + 2) ≤ _
    norm_num
    linarith
  -- the bound of `∂ᵣΦ` near the graph
  have hFb : ∀ r v : ℝ, 0 < r → r ≤ δ₀ → r ≤ 1 → |v| ≤ δ₀ →
      |fderiv ℝ Φ (r, v) (1, 0)| ≤ 3 * A * r ^ 4 + 3 * A * r * |v| := by
    intro r v hr0 hrδ hr1 hv
    have hrabs : |r| ≤ δ₀ := by rw [abs_of_pos hr0]; exact hrδ
    rw [fΦr]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hβb, hprβ, -⟩ := hbox r v hrabs hv
    rw [abs_of_pos hr0] at hβb
    have h1 := abs_cmul (by positivity : (0:ℝ) ≤ 2 * r) hβb
    have h2 := abs_cmul (sq_nonneg r) hprβ
    have h3 := abs_le_of_sum h1 h2
    have h4 : r ^ 2 * (A * |v|) ≤ r * (A * |v|) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h5 : r ^ 2 * (A * r ^ 2) = A * r ^ 4 := by ring
    have h6 : 2 * r * (A * r ^ 3) = 2 * (A * r ^ 4) := by ring
    nlinarith
  -- level 0: `φ` is `C¹`
  set κ₀ := C₃ * η ^ 2 with hκ₀
  have hκ₀s : κ₀ ≤ 1 / 40 * η := by
    have : A / b * η ≤ 1 / 40 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb0]; linarith
    calc κ₀ = A / b * η * η := by rw [hκ₀, hC₃]; ring
      _ ≤ 1 / 40 * η := mul_le_mul_of_nonneg_right this hη0.le
  have hκ₀0 : 0 ≤ κ₀ := by positivity
  obtain ⟨D₁, hD₁c, hD₁s, hD₁b, hrel₁⟩ := graph_hasStrictDerivAt (ρ := ρ) (Φ := Φ) (q := φ)
    (η := η) (κ := κ₀) (K := A) (c := b) (ε := b / 10)
    (hρ3.contDiffOn.of_le (by norm_num)) (hΦ3.contDiffOn.of_le (by norm_num))
    (hφc.mono fun r hr => ⟨hr.1.le, by linarith [hr.2]⟩)
    (fun r hr => by
      have := hφdec r hr
      have h2 : r ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hr.1.le hr.2.le 2
      calc |φ r| ≤ A / b * r ^ 3 := this
        _ = (A / b * r ^ 2) * r := by ring
        _ ≤ (A / b * η ^ 2) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₃0) hr.1.le)
    hκ₀0 (by linarith) (by nlinarith) (by linarith) (by nlinarith) hb0
    (by nlinarith) (by positivity) (by linarith) (by nlinarith)
    (fun p hp1 hp2 => by
      obtain ⟨r, v⟩ := p
      simp only at hp1 hp2 ⊢
      obtain ⟨hr0, hr1, hrδ, -, -⟩ := hηI r hp1
      have hrabs : |r| ≤ δ₀ := by rw [abs_of_pos hr0]; exact hrδ
      have hv1 : |v| ≤ r / 40 := by
        have := mul_le_mul_of_nonneg_right hκ₀s hr0.le
        have : 1 / 40 * η * r ≤ r / 40 := by nlinarith
        linarith
      have hvδ : |v| ≤ δ₀ := by linarith
      obtain ⟨hαa, hpvβ, hαA, hprα, hpvα, -, -, -, -, hpvβA, -⟩ := hbox r v hrabs hvδ
      have hAκ : A * κ₀ ≤ A * (1 / 40 * η) := mul_le_mul_of_nonneg_left hκ₀s (by linarith)
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := est_lvl0 hr0 hp1.2 e4 hA1 hb0 hAη hAηa hAη1 hAκ
        hp2 hαa hαA hprα hpvα hpvβ hpvβA (hFb r v hr0 hrδ hr1.le hvδ)
      rw [fρr, fρv, fΦv]
      exact ⟨k1, k2, k3, k4, k5, k6⟩)
    (fun r hr => hRb r hr) (fun r hr => hinv r (hηI r hr).2.2.2.1)
  have hrel₁' : ∀ r ∈ Ioo 0 η, D₁ (R r) *
      ((1 + 3 * r ^ 2 * α (r, φ r) + r ^ 3 * pr α (r, φ r)) + r ^ 3 * pv α (r, φ r) * D₁ r) =
      (2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r)) + (1 + r ^ 2 * pv β (r, φ r)) * D₁ r := by
    intro r hr
    have := hrel₁ r hr
    rw [fρr, fρv, fΦr, fΦv] at this
    exact this
  -- the graph bounds used repeatedly
  have hG : ∀ r ∈ Ioo 0 η, |r| ≤ δ₀ ∧ |φ r| ≤ δ₀ ∧ |φ r| ≤ C₃ * r ^ 3 := fun r hr =>
    ⟨by rw [abs_of_pos hr.1]; exact (hηI r hr).2.2.1, (hηI r hr).2.2.2.2, hφdec r hr⟩
  -- decay of `φ'`
  set C₂ := 3 * A * (1 + C₃) / b with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hD₁dec : ∀ r ∈ Ioo 0 η, |D₁ r| ≤ C₂ * r ^ 2 := by
    refine decay_of_growth (h := D₁) (R := R) (K := A) (B := 1) 2 hb0 (by linarith)
      (by nlinarith) (by positivity) (fun r hr => (hRb r hr).1) (fun r hr => (hRb r hr).2.1)
      (fun r hr => (hRb r hr).2.2) (fun r hr => hD₁b r hr) (fun r hr => ?_)
    obtain ⟨hr0, hr1, hrδ, -, hφr⟩ := hηI r hr
    obtain ⟨hrabs, -, hφ3⟩ := hG r hr
    obtain ⟨hαa, hpvβ, hαA, hprα, hpvα, -⟩ := hbox r (φ r) hrabs hφr
    have hrel := hrel₁' r hr
    have hD := hD₁b r hr
    have hAr : A * r ≤ a / 2 := le_trans (hArη r hr) hAηa
    have hAr1 : A * r ≤ 1 / 40 := le_trans (hArη r hr) hAη1
    have hE : |r ^ 3 * pv α (r, φ r)| ≤ r ^ 3 * A := abs_cmul (by positivity) hpvα
    have hED : |r ^ 3 * pv α (r, φ r) * D₁ r| ≤ A * r ^ 3 := by
      have := amul hE hD; linarith [mul_comm A (r ^ 3)]
    rw [abs_le] at hED hαA hprα
    set W' := (1 + 3 * r ^ 2 * α (r, φ r) + r ^ 3 * pr α (r, φ r)) +
      r ^ 3 * pv α (r, φ r) * D₁ r with hW'
    have hr3 : A * r ^ 3 ≤ a / 2 * r ^ 2 := by
      have : A * r ^ 3 = (A * r) * r ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hAr (sq_nonneg r)
    have t1 : 3 * r ^ 2 * α (r, φ r) ≤ 3 * r ^ 2 * (-a) :=
      mul_le_mul_of_nonneg_left hαa (by positivity)
    have t2 : r ^ 3 * pr α (r, φ r) ≤ A * r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hprα.2 (by positivity : (0:ℝ) ≤ r ^ 3); linarith
    have t3 : 3 * r ^ 2 * (-A) ≤ 3 * r ^ 2 * α (r, φ r) :=
      mul_le_mul_of_nonneg_left hαA.1 (by positivity)
    have t4 : r ^ 3 * (-A) ≤ r ^ 3 * pr α (r, φ r) :=
      mul_le_mul_of_nonneg_left hprα.1 (by positivity)
    have hAr2 : A * r ^ 2 ≤ 1 / 40 := by
      have : A * r ^ 2 = (A * r) * r := by ring
      rw [this]; nlinarith
    have hW1 : W' ≤ 1 := by nlinarith
    have hW0 : 0 ≤ W' := by nlinarith
    have hF := hFb r (φ r) hr0 hrδ hr1.le hφr
    rw [fΦr] at hF
    have hF' : |2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r)| ≤ 3 * A * (1 + C₃) * r ^ 4 := by
      have : 3 * A * r * |φ r| ≤ 3 * A * r * (C₃ * r ^ 3) :=
        mul_le_mul_of_nonneg_left hφ3 (by positivity)
      have e : 3 * A * r * (C₃ * r ^ 3) = 3 * A * C₃ * r ^ 4 := by ring
      linarith
    have hQ : 1 + b * r ^ 2 ≤ 1 + r ^ 2 * pv β (r, φ r) := by
      have := mul_le_mul_of_nonneg_left hpvβ (sq_nonneg r); linarith
    have hlhs : |D₁ (R r) * W'| ≤ |D₁ (R r)| := by
      rw [abs_mul, abs_of_nonneg hW0]
      exact mul_le_of_le_one_right (abs_nonneg _) hW1
    have h1 : (1 + r ^ 2 * pv β (r, φ r)) * |D₁ r| ≤
        |D₁ (R r) * W'| + |2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r)| := by
      rw [hW', hrel]
      have := abs_add_le (2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r) +
        (1 + r ^ 2 * pv β (r, φ r)) * D₁ r) (-(2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r)))
      rw [abs_neg, add_neg_cancel_comm, abs_mul,
        abs_of_pos (by linarith [mul_nonneg (sq_nonneg r) hb0.le] :
          (0:ℝ) < 1 + r ^ 2 * pv β (r, φ r))] at this
      linarith
    have h2 : (1 + b * r ^ 2) * |D₁ r| ≤ (1 + r ^ 2 * pv β (r, φ r)) * |D₁ r| :=
      mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    show (1 + b * r ^ 2) * |D₁ r| - 3 * A * (1 + C₃) * r ^ (2 + 2) ≤ |D₁ (R r)|
    norm_num
    linarith
  -- level 1: the slope `D₁` is `C¹`
  set W := A * (1 + C₃) * (1 + C₂) with hWdef
  have hAC3W : A * (1 + C₃) ≤ W := le_mul_of_one_le_right (by positivity) (by linarith)
  have hAW : A ≤ W := le_trans hAC hAC3W
  have hW1 : 1 ≤ W := le_trans hA1 hAW
  have hC₂W : C₂ ≤ W := le_trans (by linarith : C₂ ≤ 1 + C₂)
    (le_mul_of_one_le_left (by positivity) (le_trans hA1 hAC))
  set M₁ := 110 * W ^ 2 with hM₁
  obtain ⟨η₁, ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, hη₁0'⟩ :=
    (((((ev η hη0).and (ev (1 / (40 * W)) (by positivity))).and
      (ev (b / (20 * M₁ * (1 + C₂))) (by positivity))).and
      (ev (b / (40 * W)) (by positivity))).and self_mem_nhdsWithin).exists
  have hη₁0 : 0 < η₁ := hη₁0'
  have hWη : W * η₁ ≤ 1 / 40 := by rw [lt_div_iff₀ (by positivity)] at f2; linarith
  have hMη : M₁ * (1 + C₂) * η₁ ≤ b / 20 := by rw [lt_div_iff₀ (by positivity)] at f3; linarith
  have hWbη : W * η₁ ≤ b / 40 := by rw [lt_div_iff₀ (by positivity)] at f4; linarith
  have hI1 : ∀ r ∈ Ioo 0 η₁, r ∈ Ioo 0 η := fun r hr => ⟨hr.1, lt_trans hr.2 f1⟩
  have hWr1 : ∀ r ∈ Ioo 0 η₁, W * r ≤ 1 / 40 ∧ W * r ≤ b / 40 ∧ r ≤ 1 := fun r hr =>
    ⟨le_trans (mul_le_mul_of_nonneg_left hr.2.le (by linarith)) hWη,
      le_trans (mul_le_mul_of_nonneg_left hr.2.le (by linarith)) hWbη,
      by linarith [(hηI r (hI1 r hr)).2.1]⟩
  -- `C¹` data along the graph
  have hφ1 : ContDiffOn ℝ 1 φ (Ioo 0 η) := contDiffOn_one_of_strict isOpen_Ioo hD₁c hD₁s
  have hγ : ContDiffOn ℝ 1 (fun r => (r, φ r)) (Ioo 0 η) := contDiffOn_id.prodMk hφ1
  have hc1 : ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F → ContDiffOn ℝ 1 (fun r => F (r, φ r)) (Ioo 0 η) :=
    fun F hF => hF.comp_contDiffOn hγ
  have hβ2 : ContDiff ℝ 2 (pr β) := contDiff_pr hβ (by norm_num)
  have hβ2' : ContDiff ℝ 2 (pv β) := contDiff_pv hβ (by norm_num)
  have hα2 : ContDiff ℝ 2 (pr α) := contDiff_pr hα (by norm_num)
  have hα2' : ContDiff ℝ 2 (pv α) := contDiff_pv hα (by norm_num)
  set Ac : ℝ → ℝ := fun r => 2 * r * β (r, φ r) + r ^ 2 * pr β (r, φ r) with hAc
  set Bc : ℝ → ℝ := fun r => 1 + r ^ 2 * pv β (r, φ r) with hBc
  set Cc : ℝ → ℝ := fun r => 1 + 3 * r ^ 2 * α (r, φ r) + r ^ 3 * pr α (r, φ r) with hCc
  set Ec : ℝ → ℝ := fun r => r ^ 3 * pv α (r, φ r) with hEc
  have hAcC : ContDiffOn ℝ 1 Ac (Ioo 0 η) :=
    ((contDiffOn_const.mul contDiffOn_id).mul (hc1 β (hβ.of_le (by norm_num)))).add
      ((contDiffOn_id.pow 2).mul (hc1 _ (hβ2.of_le (by norm_num))))
  have hBcC : ContDiffOn ℝ 1 Bc (Ioo 0 η) :=
    contDiffOn_const.add ((contDiffOn_id.pow 2).mul (hc1 _ (hβ2'.of_le (by norm_num))))
  have hCcC : ContDiffOn ℝ 1 Cc (Ioo 0 η) :=
    (contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul
      (hc1 α (hα.of_le (by norm_num))))).add
      ((contDiffOn_id.pow 3).mul (hc1 _ (hα2.of_le (by norm_num))))
  have hEcC : ContDiffOn ℝ 1 Ec (Ioo 0 η) :=
    (contDiffOn_id.pow 3).mul (hc1 _ (hα2'.of_le (by norm_num)))
  have hRC : ContDiffOn ℝ 1 R (Ioo 0 η) :=
    contDiffOn_id.add ((contDiffOn_id.pow 3).mul (hc1 α (hα.of_le (by norm_num))))
  -- derivatives along the graph
  have hgd : ∀ F : ℝ × ℝ → ℝ, Differentiable ℝ F → ∀ r ∈ Ioo 0 η,
      HasDerivAt (fun s => F (s, φ s)) (pr F (r, φ r) + pv F (r, φ r) * D₁ r) r :=
    fun F hF r hr => hasDerivAt_graph (hF _) (hD₁s r hr).hasDerivAt
  have hβ2d : Differentiable ℝ (pr β) := hβ2.differentiable (by norm_num)
  have hβ2d' : Differentiable ℝ (pv β) := hβ2'.differentiable (by norm_num)
  have hα2d : Differentiable ℝ (pr α) := hα2.differentiable (by norm_num)
  have hα2d' : Differentiable ℝ (pv α) := hα2'.differentiable (by norm_num)
  set Ac' : ℝ → ℝ := fun r => 2 * β (r, φ r) + 2 * r * (pr β (r, φ r) + pv β (r, φ r) * D₁ r) +
    (2 * r * pr β (r, φ r) + r ^ 2 * (pr (pr β) (r, φ r) + pv (pr β) (r, φ r) * D₁ r)) with hAc'
  set Bc' : ℝ → ℝ := fun r => 2 * r * pv β (r, φ r) +
    r ^ 2 * (pr (pv β) (r, φ r) + pv (pv β) (r, φ r) * D₁ r) with hBc'
  set Cc' : ℝ → ℝ := fun r => 6 * r * α (r, φ r) +
    3 * r ^ 2 * (pr α (r, φ r) + pv α (r, φ r) * D₁ r) +
    (3 * r ^ 2 * pr α (r, φ r) + r ^ 3 * (pr (pr α) (r, φ r) + pv (pr α) (r, φ r) * D₁ r))
    with hCc'
  set Ec' : ℝ → ℝ := fun r => 3 * r ^ 2 * pv α (r, φ r) +
    r ^ 3 * (pr (pv α) (r, φ r) + pv (pv α) (r, φ r) * D₁ r) with hEc'
  have hAcd : ∀ r ∈ Ioo 0 η, HasDerivAt Ac (Ac' r) r := by
    intro r hr
    have := (((hasDerivAt_id' r).const_mul 2).mul (hgd β hβd r hr)).add
      ((hasDerivAt_pow 2 r).mul (hgd _ hβ2d r hr))
    exact this.congr_deriv (by simp only [hAc']; push_cast; ring)
  have hBcd : ∀ r ∈ Ioo 0 η, HasDerivAt Bc (Bc' r) r := by
    intro r hr
    have := (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_pow 2 r).mul (hgd _ hβ2d' r hr))
    exact this.congr_deriv (by simp only [hBc']; push_cast; ring)
  have hCcd : ∀ r ∈ Ioo 0 η, HasDerivAt Cc (Cc' r) r := by
    intro r hr
    have := ((hasDerivAt_const r (1 : ℝ)).add
      (((hasDerivAt_pow 2 r).const_mul 3).mul (hgd α hαd r hr))).add
      ((hasDerivAt_pow 3 r).mul (hgd _ hα2d r hr))
    exact this.congr_deriv (by simp only [hCc']; push_cast; ring)
  have hEcd : ∀ r ∈ Ioo 0 η, HasDerivAt Ec (Ec' r) r := by
    intro r hr
    have := (hasDerivAt_pow 3 r).mul (hgd _ hα2d' r hr)
    exact this.congr_deriv (by simp only [hEc']; push_cast; ring)
  have hRd : ∀ r ∈ Ioo 0 η, HasDerivAt R (Cc r + Ec r * D₁ r) r := by
    intro r hr
    have := (hasDerivAt_id' r).add ((hasDerivAt_pow 3 r).mul (hgd α hαd r hr))
    exact this.congr_deriv (by simp only [hCc, hEc]; push_cast; ring)
  -- bounds of the coefficients on `(0, η₁)`
  have hcoef : ∀ r ∈ Ioo 0 η₁,
      |Ac r| ≤ 3 * W * r ^ 4 ∧ |Ac' r| ≤ 10 * W ^ 2 * r ^ 3 ∧ |Bc r - 1| ≤ W * r ^ 2 ∧
      |Bc' r| ≤ 4 * W * r ∧ 9 / 10 ≤ Cc r ∧ Cc r ≤ 1 - 2 * a * r ^ 2 ∧ |Cc' r| ≤ 17 * W * r ∧
      |Ec r| ≤ A * r ^ 3 ∧ |Ec' r| ≤ 5 * W * r ^ 2 ∧ 1 + b * r ^ 2 ≤ Bc r := by
    intro r hr1
    have hr := hI1 r hr1
    obtain ⟨hr0, hrl1, hrδ, -, hφr⟩ := hηI r hr
    obtain ⟨hrabs, -, hφ3⟩ := hG r hr
    obtain ⟨hαa, hpvβ, hαA, hprα, hpvα, hprprα, hpvprα, hprpvα, hpvpvα, hpvβA, hpvprβ, hprpvβ,
      hpvpvβ, hβb, hprβb, hprprβb⟩ := hbox r (φ r) hrabs hφr
    rw [abs_of_pos hr0] at hβb hprprβb
    obtain ⟨hWr, -, hr1'⟩ := hWr1 r hr1
    have hAr : A * r ≤ a / 2 := le_trans (hArη r hr) hAηa
    have hAφ : A * |φ r| ≤ A * C₃ * r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hφ3 (by linarith : (0:ℝ) ≤ A)
      linarith [mul_assoc A C₃ (r ^ 3)]
    have hr32 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1' (by norm_num)
    have hr31 : r ^ 3 ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1' (by norm_num)
    rw [pow_one] at hr31
    have hAC0 : 0 ≤ A * C₃ := by positivity
    have hβγ : |β (r, φ r)| ≤ W * r ^ 3 := by
      have : A * (1 + C₃) * r ^ 3 ≤ W * r ^ 3 := mul_le_mul_of_nonneg_right hAC3W (by positivity)
      have e : A * (1 + C₃) * r ^ 3 = A * r ^ 3 + A * C₃ * r ^ 3 := by ring
      linarith
    have hprβγ : |pr β (r, φ r)| ≤ W * r ^ 2 := by
      have : A * (1 + C₃) * r ^ 2 ≤ W * r ^ 2 := mul_le_mul_of_nonneg_right hAC3W (by positivity)
      have : A * C₃ * r ^ 3 ≤ A * C₃ * r ^ 2 := mul_le_mul_of_nonneg_left hr32 hAC0
      have e : A * (1 + C₃) * r ^ 2 = A * r ^ 2 + A * C₃ * r ^ 2 := by ring
      linarith
    have hprprβγ : |pr (pr β) (r, φ r)| ≤ W * r := by
      have : A * (1 + C₃) * r ≤ W * r := mul_le_mul_of_nonneg_right hAC3W hr0.le
      have : A * C₃ * r ^ 3 ≤ A * C₃ * r := mul_le_mul_of_nonneg_left hr31 hAC0
      have e : A * (1 + C₃) * r = A * r + A * C₃ * r := by ring
      linarith
    exact est_coef (r := r) (W := W) (A := A) (C₂ := C₂) (a := a) (b := b)
      (Bt := β (r, φ r)) (Pr := pr β (r, φ r)) (PrPr := pr (pr β) (r, φ r))
      (Pv := pv β (r, φ r)) (PvPr := pv (pr β) (r, φ r)) (PrPv := pr (pv β) (r, φ r))
      (PvPv := pv (pv β) (r, φ r)) (Al := α (r, φ r)) (Ar := pr α (r, φ r))
      (Av := pv α (r, φ r)) (ArAr := pr (pr α) (r, φ r)) (AvAr := pv (pr α) (r, φ r))
      (ArAv := pr (pv α) (r, φ r)) (AvAv := pv (pv α) (r, φ r)) (D := D₁ r)
      hr0 hr1' hWr hAW hW1 hC₂W hAr hβγ hprβγ hprprβγ hpvβA hpvprβ hprpvβ hpvpvβ
      hαa hαA hprα hpvα hprprα hpvprα hprpvα hpvpvα (hD₁dec r hr) (hD₁b r hr) hpvβ ha0
  have hden : ∀ r ∈ Ioo 0 η₁, ∀ v : ℝ, |v| ≤ 1 →
      7 / 8 ≤ Cc r + Ec r * v ∧ Cc r + Ec r * v ≤ 9 / 8 ∧ |Ec r * v| ≤ W * r ^ 3 := by
    intro r hr1 v hv
    obtain ⟨-, -, -, -, hC0, hC1, -, hE, -, -⟩ := hcoef r hr1
    obtain ⟨hWr, -, hr1'⟩ := hWr1 r hr1
    have : 0 ≤ 2 * a * r ^ 2 := by positivity
    exact est_den hr1.1 hr1' (by linarith) hWr hAW hv hC0 (by linarith) hE
  -- the level-1 chart
  set ρt : ℝ × ℝ → ℝ := fun p => R p.1 with hρt
  set Φt : ℝ × ℝ → ℝ := fun p => (Ac p.1 + Bc p.1 * p.2) / (Cc p.1 + Ec p.1 * p.2) with hΦt
  set U₁ := Ioo (0 : ℝ) η₁ ×ˢ Ioo (-1 : ℝ) 1 with hU₁
  have hU₁o : IsOpen U₁ := isOpen_Ioo.prod isOpen_Ioo
  have hfst : MapsTo (fun p : ℝ × ℝ => p.1) U₁ (Ioo 0 η) := fun p hp => hI1 _ hp.1
  have hρtC : ContDiffOn ℝ 1 ρt U₁ := hRC.comp contDiffOn_fst hfst
  have hΦtC : ContDiffOn ℝ 1 Φt U₁ := by
    refine ((hAcC.comp contDiffOn_fst hfst).add ((hBcC.comp contDiffOn_fst hfst).mul
      contDiffOn_snd)).div ((hCcC.comp contDiffOn_fst hfst).add
      ((hEcC.comp contDiffOn_fst hfst).mul contDiffOn_snd)) ?_
    intro p hp
    have := (hden p.1 hp.1 p.2 (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩)).1
    show (Cc ∘ fun p : ℝ × ℝ => p.1) p + (Ec ∘ fun p : ℝ × ℝ => p.1) p * p.2 ≠ 0
    simp only [Function.comp_apply]
    linarith
  -- partials of the level-1 chart
  have hpart1 : ∀ r ∈ Ioo 0 η₁, ∀ v : ℝ, |v| < 1 →
      pr ρt (r, v) = Cc r + Ec r * D₁ r ∧ pv ρt (r, v) = 0 ∧
      pv Φt (r, v) = (Bc r * Cc r - Ac r * Ec r) / (Cc r + Ec r * v) ^ 2 ∧
      pr Φt (r, v) = ((Ac' r + Bc' r * v) * (Cc r + Ec r * v) -
        (Ac r + Bc r * v) * (Cc' r + Ec' r * v)) / (Cc r + Ec r * v) ^ 2 := by
    intro r hr1 v hv
    have hmem : (r, v) ∈ U₁ := ⟨hr1, abs_lt.1 hv⟩
    have hρtd : DifferentiableAt ℝ ρt (r, v) :=
      (hρtC.differentiableOn one_ne_zero).differentiableAt (hU₁o.mem_nhds hmem)
    have hΦtd : DifferentiableAt ℝ Φt (r, v) :=
      (hΦtC.differentiableOn one_ne_zero).differentiableAt (hU₁o.mem_nhds hmem)
    have hr := hI1 r hr1
    have hd0 : Cc r + Ec r * v ≠ 0 := by
      have := (hden r hr1 v hv.le).1; linarith
    refine ⟨(hasDerivAt_pr hρtd).unique (hRd r hr), (hasDerivAt_pv hρtd).unique
      (hasDerivAt_const v (R r)), (hasDerivAt_pv hΦtd).unique ?_, (hasDerivAt_pr hΦtd).unique ?_⟩
    · have := HasDerivAt.div (((hasDerivAt_id' v).const_mul (Bc r)).const_add (Ac r))
        (((hasDerivAt_id' v).const_mul (Ec r)).const_add (Cc r)) hd0
      exact this.congr_deriv (by ring)
    · exact HasDerivAt.div ((hAcd r hr).add ((hBcd r hr).mul_const v))
        ((hCcd r hr).add ((hEcd r hr).mul_const v)) hd0
  have hprΦt : ∀ r ∈ Ioo 0 η₁, ∀ v : ℝ, |v| < 1 → |pr Φt (r, v)| ≤ M₁ * (r ^ 3 + r * |v|) := by
    intro r hr1 v hv
    obtain ⟨hA, hA', hB, hB', -, -, hC', -, hE', -⟩ := hcoef r hr1
    obtain ⟨hd1, hd2, -⟩ := hden r hr1 v hv.le
    obtain ⟨hWr, -, hr1'⟩ := hWr1 r hr1
    rw [(hpart1 r hr1 v hv).2.2.2]
    exact est_pr hr1.1 hr1' hW1 hWr hv.le hA hA' hB hB' hC' hE' hd1 hd2
  have hpvΦt : ∀ r ∈ Ioo 0 η₁, ∀ v : ℝ, |v| < 1 →
      1 + b / 2 * r ^ 2 ≤ pv Φt (r, v) ∧ pv Φt (r, v) ≤ 2 := by
    intro r hr1 v hv
    obtain ⟨hA, -, hB, -, hC0, hC1, -, hE, -, hBb⟩ := hcoef r hr1
    obtain ⟨hWr, hWbr, hr1'⟩ := hWr1 r hr1
    have hbr : b * r ^ 2 ≤ 1 / 40 := by
      have : b * r ^ 2 ≤ b * η := by
        have := hI1 r hr1
        have h1 : r ^ 2 ≤ r := by
          calc r ^ 2 = r * r := sq r
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr1' this.1.le
            _ = r := mul_one r
        have : r ^ 2 ≤ η := le_trans h1 this.2.le
        exact mul_le_mul_of_nonneg_left this hb0.le
      linarith
    have : 0 ≤ 2 * a * r ^ 2 := by positivity
    rw [(hpart1 r hr1 v hv).2.2.1]
    exact est_pv hr1.1 hr1' (by linarith) hb0 hWr hWbr hAW hbr hv.le hA hB hBb hC0 (by linarith) hE
  have hR'1 : ∀ r ∈ Ioo 0 η₁, 1 / 2 ≤ Cc r + Ec r * D₁ r ∧ Cc r + Ec r * D₁ r ≤ 1 := by
    intro r hr1
    obtain ⟨-, -, -, -, hC0, hC1, -, hE, -, -⟩ := hcoef r hr1
    have hED : |Ec r * D₁ r| ≤ A * r ^ 3 * 1 := amul hE (hD₁b r (hI1 r hr1))
    have hAr : A * r ≤ a / 2 := le_trans (hArη r (hI1 r hr1)) hAηa
    have hr3 : A * r ^ 3 ≤ a / 2 * r ^ 2 := by
      have : A * r ^ 3 = (A * r) * r ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hAr (sq_nonneg r)
    have h40 : A * r ^ 3 ≤ 1 / 40 := by
      obtain ⟨hWr, -, hr1'⟩ := hWr1 r hr1
      have hr31 : r ^ 3 ≤ r ^ 1 := pow_le_pow_of_le_one hr1.1.le hr1' (by norm_num)
      rw [pow_one] at hr31
      have hA0 : 0 ≤ A := by linarith
      have h1 := mul_le_mul_of_nonneg_left hr31 hA0
      have h2 := mul_le_mul_of_nonneg_right hAW hr1.1.le
      linarith
    rw [abs_le, mul_one] at hED
    have h0 : 0 ≤ a * r ^ 2 := by positivity
    have e1 : 2 * a * r ^ 2 = 2 * (a * r ^ 2) := by ring
    have e2 : a / 2 * r ^ 2 = 1 / 2 * (a * r ^ 2) := by ring
    constructor <;> linarith
  -- level 1: `graph_hasStrictDerivAt` for `D₁`
  set κ₁ := C₂ * η₁ with hκ₁
  have hκ₁s : κ₁ ≤ 1 / 40 := le_trans (mul_le_mul_of_nonneg_right hC₂W hη₁0.le) hWη
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  have hbη₁ : b * η₁ ^ 2 ≤ 1 := by
    have : η₁ ≤ 1 := by linarith [lt_trans f1 e4]
    have hsq : η₁ ^ 2 ≤ η₁ := by
      have := pow_le_pow_of_le_one hη₁0.le this (by norm_num : 1 ≤ 2); rwa [pow_one] at this
    have : b * η₁ ^ 2 ≤ b * η₁ := mul_le_mul_of_nonneg_left hsq hb0.le
    have : b * η₁ ≤ b * η := mul_le_mul_of_nonneg_left f1.le hb0.le
    linarith
  have hAη₁ : A * η₁ ^ 2 ≤ 1 / 4 := by
    have : η₁ ≤ 1 := by linarith [lt_trans f1 e4]
    have hsq : η₁ ^ 2 ≤ η₁ := by
      have := pow_le_pow_of_le_one hη₁0.le this (by norm_num : 1 ≤ 2); rwa [pow_one] at this
    have : A * η₁ ^ 2 ≤ A * η₁ := mul_le_mul_of_nonneg_left hsq (by linarith)
    have : A * η₁ ≤ A * η := mul_le_mul_of_nonneg_left f1.le (by linarith)
    linarith
  obtain ⟨D₂, hD₂c, hD₂s, hD₂b, hrel₂⟩ := graph_hasStrictDerivAt (ρ := ρt) (Φ := Φt) (q := D₁)
    (η := η₁) (κ := κ₁) (K := A) (c := b / 2) (ε := b / 20) hρtC hΦtC
    (hD₁c.mono fun r hr => hI1 r hr)
    (fun r hr => by
      have := hD₁dec r (hI1 r hr)
      calc |D₁ r| ≤ C₂ * r ^ 2 := this
        _ = (C₂ * r) * r := by ring
        _ ≤ (C₂ * η₁) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2.le hC₂0) hr.1.le)
    hκ₁0 (by linarith) (by
      have := mul_le_mul_of_nonneg_left (show η₁ ≤ 1 by linarith [lt_trans f1 e4]) hκ₁0
      linarith) (by linarith) hAη₁ (by positivity)
    (by linarith) (by positivity) (by linarith) (by linarith)
    (fun p hp1 hp2 => by
      obtain ⟨r, v⟩ := p
      simp only at hp1 hp2 ⊢
      have hv1 : |v| < 1 := by
        have : κ₁ * r < 1 := by
          have := mul_le_mul_of_nonneg_left (hWr1 r hp1).2.2 hκ₁0
          linarith
        linarith
      obtain ⟨e1', e2', -, -⟩ := hpart1 r hp1 v hv1
      obtain ⟨hpv1, hpv2⟩ := hpvΦt r hp1 v hv1
      obtain ⟨hR1, hR2⟩ := hR'1 r hp1
      have hpr := hprΦt r hp1 v hv1
      change 1 / 2 ≤ pr ρt (r, v) ∧ pr ρt (r, v) ≤ 1 ∧ |pv ρt (r, v)| ≤ b / 20 * r ^ 2 ∧
        1 + b / 2 * r ^ 2 ≤ pv Φt (r, v) ∧ pv Φt (r, v) ≤ 2 ∧ |pr Φt (r, v)| ≤ b / 20 * r ^ 2
      rw [e1', e2', abs_zero]
      refine ⟨hR1, hR2, by positivity, hpv1, hpv2, ?_⟩
      have h1 : M₁ * (r ^ 3 + r * |v|) ≤ M₁ * (r ^ 2 * η₁ + r * (κ₁ * r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : r ^ 3 ≤ r ^ 2 * η₁ := by
          have := mul_le_mul_of_nonneg_left hp1.2.le (sq_nonneg r)
          have e : r ^ 3 = r ^ 2 * r := by ring
          linarith
        have : r * |v| ≤ r * (κ₁ * r) := mul_le_mul_of_nonneg_left hp2 hp1.1.le
        linarith
      have h2 : M₁ * (r ^ 2 * η₁ + r * (κ₁ * r)) = M₁ * (1 + C₂) * η₁ * r ^ 2 := by
        rw [hκ₁]; ring
      have h3 : M₁ * (1 + C₂) * η₁ * r ^ 2 ≤ b / 20 * r ^ 2 :=
        mul_le_mul_of_nonneg_right hMη (sq_nonneg r)
      linarith)
    (fun r hr => by
      have := hRb r (hI1 r hr)
      exact ⟨⟨this.1.1, lt_of_le_of_lt this.2.1 hr.2⟩, this.2.1, this.2.2⟩)
    (fun r hr => by
      have hr' := hI1 r hr
      have hrel := hrel₁' r hr'
      have hd0 : Cc r + Ec r * D₁ r ≠ 0 := by
        have := (hR'1 r hr).1; linarith
      show D₁ (R r) = (Ac r + Bc r * D₁ r) / (Cc r + Ec r * D₁ r)
      rw [eq_div_iff hd0]
      linear_combination hrel)
  -- decay of `φ''`
  have hD₂dec : ∀ r ∈ Ioo 0 η₁, |D₂ r| ≤ M₁ * (1 + C₂) / (b / 2) * r ^ 1 := by
    refine decay_of_growth (h := D₂) (R := R) (K := A) (B := 1) 1 (by positivity) (by linarith)
      hAη₁ (by positivity)
      (fun r hr => by
        have := hRb r (hI1 r hr)
        exact ⟨this.1.1, lt_of_le_of_lt this.2.1 hr.2⟩)
      (fun r hr => (hRb r (hI1 r hr)).2.1) (fun r hr => (hRb r (hI1 r hr)).2.2)
      (fun r hr => hD₂b r hr) (fun r hr => ?_)
    have hv1 : |D₁ r| < 1 := by
      have := hD₁dec r (hI1 r hr)
      have : C₂ * r ^ 2 ≤ C₂ * η₁ := by
        apply mul_le_mul_of_nonneg_left _ hC₂0
        have h1 : r ≤ 1 := (hWr1 r hr).2.2
        calc r ^ 2 = r * r := sq r
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr.1.le
          _ = r := mul_one r
          _ ≤ η₁ := hr.2.le
      linarith
    obtain ⟨e1', e2', -, -⟩ := hpart1 r hr (D₁ r) hv1
    have hrel : D₂ (R r) * (pr ρt (r, D₁ r) + pv ρt (r, D₁ r) * D₂ r) =
        pr Φt (r, D₁ r) + pv Φt (r, D₁ r) * D₂ r := hrel₂ r hr
    rw [e1', e2', zero_mul, add_zero] at hrel
    obtain ⟨hR1, hR2⟩ := hR'1 r hr
    obtain ⟨hpv, -⟩ := hpvΦt r hr (D₁ r) hv1
    have hpr := hprΦt r hr (D₁ r) hv1
    have hpr' : |pr Φt (r, D₁ r)| ≤ M₁ * (1 + C₂) * r ^ (1 + 2) := by
      have : r * |D₁ r| ≤ r * (C₂ * r ^ 2) :=
        mul_le_mul_of_nonneg_left (hD₁dec r (hI1 r hr)) hr.1.le
      have hM : 0 ≤ M₁ := by positivity
      calc |pr Φt (r, D₁ r)| ≤ M₁ * (r ^ 3 + r * |D₁ r|) := hpr
        _ ≤ M₁ * (r ^ 3 + r * (C₂ * r ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hM; linarith
        _ = M₁ * (1 + C₂) * r ^ (1 + 2) := by ring
    have hlhs : |D₂ (R r) * (Cc r + Ec r * D₁ r)| ≤ |D₂ (R r)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ Cc r + Ec r * D₁ r)]
      exact mul_le_of_le_one_right (abs_nonneg _) hR2
    have hpvpos : 0 < pv Φt (r, D₁ r) := by
      have : 0 ≤ b / 2 * r ^ 2 := by positivity
      linarith
    have h1 : pv Φt (r, D₁ r) * |D₂ r| ≤ |D₂ (R r) * (Cc r + Ec r * D₁ r)| + |pr Φt (r, D₁ r)| := by
      rw [hrel]
      have := abs_add_le (pr Φt (r, D₁ r) + pv Φt (r, D₁ r) * D₂ r) (-(pr Φt (r, D₁ r)))
      rw [abs_neg, add_neg_cancel_comm, abs_mul, abs_of_pos hpvpos] at this
      linarith
    have h2 : (1 + b / 2 * r ^ 2) * |D₂ r| ≤ pv Φt (r, D₁ r) * |D₂ r| :=
      mul_le_mul_of_nonneg_right hpv (abs_nonneg _)
    exact sub_le_iff_le_add.mpr (le_trans h2 (le_trans h1 (add_le_add hlhs hpr')))
  -- assembling `C²` up to `0`
  set d : ℕ → ℝ → ℝ := fun j => match j with
    | 0 => φ
    | 1 => fun r => if r = 0 then 0 else D₁ r
    | _ => fun r => if r = 0 then 0 else D₂ r with hd
  have hdne : ∀ r : ℝ, r ≠ 0 → d 1 r = D₁ r ∧ d 2 r = D₂ r := fun r hr => by
    simp [hd, hr]
  have hφlim : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_pow_bound (e := 3) (by norm_num) hη₁0
      (fun r hr => hφdec r (hI1 r hr))
  have hD₁lim : Tendsto (d 1) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_pow_bound (e := 2) (C := C₂) (by norm_num) hη₁0
      (fun r hr => by rw [(hdne r hr.1.ne').1]; exact hD₁dec r (hI1 r hr))
  have hD₂lim : Tendsto (d 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_pow_bound (e := 1) (by norm_num) hη₁0
      (fun r hr => by rw [(hdne r hr.1.ne').2]; exact hD₂dec r hr)
  obtain ⟨hcd, hjet⟩ := contDiffOn_Ico_of_tendsto hη₁0 d 2
    (fun j hj r hr => by
      interval_cases j
      · show HasDerivAt φ (d 1 r) r
        rw [(hdne r hr.1.ne').1]
        exact (hD₁s r (hI1 r hr)).hasDerivAt
      · show HasDerivAt (d 1) (d 2 r) r
        rw [(hdne r hr.1.ne').2]
        refine (hD₂s r hr).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr.1] with s hs
        exact (hdne s (ne_of_gt hs)).1)
    ((hD₂c.congr fun r hr => (hdne r hr.1.ne').2))
    (fun j hj => by
      interval_cases j
      · exact hφlim
      · exact hD₁lim
      · exact hD₂lim)
    (fun j hj => by interval_cases j <;> simp [hd, hφ0])
  refine ⟨η₁, hη₁0, by linarith [lt_trans f1 e2], hcd, ?_, hjet 2 le_rfl⟩
  rw [← iteratedDerivWithin_one]
  exact hjet 1 (by norm_num)

end powerlib.Map.ParabolicInvariantGraph
