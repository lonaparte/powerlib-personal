import theorem.Map.ParabolicInvariantGraph
import theorem.Map.ParabolicJet

/-! # Invariant graphs over a parabolic base: `Cᴺ` and `C^∞` up to the fixed point

Continuation of `theorem/Map/ParabolicInvariantGraph.lean`. For the skew map
`(r, u) ↦ (r + r³ α (r, u), u + r² β (r, u))` with `α (0, 0) < 0 < ∂ᵤβ (0, 0)`, an invariant
continuous graph `u = φ (r)` through `(0, 0)` is `Cᴺ` up to `r = 0` when `α`, `β` are `Cᴺ⁺¹` and
`β (·, 0)` vanishes to order `N` at `0` (`N ≥ 2`); it is `C^∞` up to `0` for `C^∞` data
normalized to every order.

* **Words of partial derivatives** (`pw`, `contDiff_pw`, `hasDerivAt_pw_graph`,
  `pw_bound_box`, `pure_word_bound`): iterated partials along words of `∂ᵣ`, `∂ᵤ` and their
  bounds; the pure `∂ᵣ`-partials of `β` are `O(r^(N+1−i) + |u|)`.
* **Affine levels** (`affine_decay`, `affine_level`): a solution of
  `q (R r) = B r + A r · q r` with `A ≥ 1 + c r²` decays like `r^e` if `B = O(r^(e+2))`; with
  `C¹` data, `|A'| ≤ M r`, `|B'| ≤ M r^(e+1)`, `|q| ≤ M r^e`, `e ≥ 2`, the `C¹` engine
  `ParabolicInvariantGraph.graph_hasStrictDerivAt` makes `q` `C¹` with `|q'| = O(r^(e−1))`.
* **The prolonged relations** (`exprR`, `exprRp`, `exprQ`, `exprH1`, `hstep`, `exprH`): in the
  jet expressions of `theorem/Map/ParabolicJet.lean`, the `ℓ`-th derivative of the invariance
  relation is `φ⁽ˡ⁾ (R r) · R'(r)^ℓ = Q (r) φ⁽ˡ⁾ (r) + Hₗ (r)` with
  `Q = 1 + r² ∂ᵤβ − φ' (R r) r³ ∂ᵤα` and `Hₗ` of order `ℓ − 1` in `φ` (`ℓ ≥ 2`), depth `ℓ`
  in the chart and weight `N + 3 − ℓ` (`identity_one`, `identity_step`, `exprH_props`).
  Hence `Hₗ` is `C¹` as soon as `φ` is `Cˡ`: no derivative is lost per level.
* **The level step** (`level_step`): `Cˡ` with the level-`ℓ` relation and decay
  `|φ⁽ⁱ⁾| = O(r^(N+1−i))` gives the same at level `ℓ + 1`, for `ℓ + 1 ≤ N`.
* **The normalized chart** (**`parabolic_graph_contDiff_normalized`**): `α`, `β` of class
  `Cᴺ⁺¹`, `N ≥ 2`, `α (0,0) < 0 < ∂ᵤβ (0,0)`, `β (·, 0)` with zero `N`-jet at `0`, `φ` continuous
  on `[0, r₁)` with `φ 0 = 0` and invariant on `(0, r₁)`: `φ` is `Cᴺ` on some `[0, η)` with zero
  `N`-jet at `0`. **`parabolic_graph_smooth_normalized`**: the `C^∞` version.

Scope.
* The chart is normalized: the fibre map is `u + r² β` and `β (·, 0)` vanishes to order `N`
  (`theorem/Map/ParabolicChartNormalize.lean` reaches this form from a general chart).
  Loss: `Cᴺ⁺¹` data give a `Cᴺ` graph.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (higher regularity of the `1:4` fast curve); Baldomá, Fontich and
Martín, *Invariant manifolds of parabolic fixed points*, J. Differential Equations 268 (2020);
Hirsch, Pugh and Shub, *Invariant Manifolds*, Lecture Notes in Math. 583 (1977), the `Cʳ`
section theorem.

Results.
* `pw` — iterated partial derivatives along words (definition); `contDiff_pw`, `continuous_pw`,
  `hasDerivAt_pw_graph`, `pw_bound_box`, `pure_word_bound`.
* `growth_of_deriv_ge` — growth of a function with derivative `≥ C`.
* `affine_decay`, `affine_level` — affine invariance relations over a parabolic base;
  `contDiffOn_one_of_hasDerivAt` (private).
* `exprR`, `exprRp`, `exprQ`, `exprH1`, `hstep`, `exprH` — the prolonged invariance relation
  (definitions); `order_exprRp`, `depth_exprRp`, `order_exprQ`, `depth_exprQ`, `wt_DQ`,
  `wt_DRp`, `hstep_props`, `exprH_props` — their orders, depths and weights; `eval_exprRp`,
  `eval_exprQ`, `eval_exprH1`, `eval_exprH2` — their values; `identity_one`, `identity_step` —
  the differentiated relations.
* `level_step` — one level of regularity.
* `contDiffOn_of_levels` — `Cᴺ` up to `0` from interior derivatives with polynomial decay.
* **`parabolic_graph_contDiff_normalized`** — the invariant graph is `Cᴺ` up to `0`.
* **`parabolic_graph_smooth_normalized`** — the `C^∞` version.

Corrections.
None: new module.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace powerlib.Map.ParabolicInvariantGraphHigher

open ParabolicInvariantGraph ParabolicJet ParabolicJet.JExpr

/-! ### Words of partial derivatives -/

/-- The iterated partial derivative along a word (`true` = `∂ᵣ`, `false` = `∂ᵤ`; the head of the
word is the outermost derivative). -/
def pw (F : ℝ × ℝ → ℝ) : List Bool → ℝ × ℝ → ℝ
  | [] => F
  | true :: w => pr (pw F w)
  | false :: w => pv (pw F w)

/-- A word of length `ℓ` of partials of a `Cᵐ` function is `Cⁿ` for `ℓ + n ≤ m`. -/
@[tmio T, powerlib_foundation] theorem contDiff_pw {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ m F) (w : List Bool) {n : ℕ} (hn : w.length + n ≤ m) :
    ContDiff ℝ n (pw F w) := by
  induction w generalizing n with
  | nil =>
    have h : n ≤ m := by simpa using hn
    exact hF.of_le (by exact_mod_cast h)
  | cons b w ih =>
    have h := ih (n := n + 1) (by simp only [List.length_cons] at hn; omega)
    have hle : ((n : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    cases b
    · exact contDiff_pv h hle
    · exact contDiff_pr h hle

/-- A word of length `≤ m` of partials of a `Cᵐ` function is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_pw {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ m F) {w : List Bool} (hw : w.length ≤ m) : Continuous (pw F w) :=
  (contDiff_pw hF w (n := 0) (by omega)).continuous

/-- The chain rule for a word along a graph. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_pw_graph {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ m F) {w : List Bool} (hw : w.length + 1 ≤ m) {φ : ℝ → ℝ} {r d₁ : ℝ}
    (hφ : HasDerivAt φ d₁ r) :
    HasDerivAt (fun s => pw F w (s, φ s))
      (pw F (true :: w) (r, φ r) + pw F (false :: w) (r, φ r) * d₁) r :=
  hasDerivAt_graph (((contDiff_pw hF w hw).differentiable (by norm_num)) _) hφ

/-- A word of length `≤ m` is bounded on every box. -/
@[tmio T, powerlib_foundation] theorem pw_bound_box {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiff ℝ m F) {w : List Bool} (hw : w.length ≤ m) (δ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ r u : ℝ, |r| ≤ δ → |u| ≤ δ → |pw F w (r, u)| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-δ) δ ×ˢ Icc (-δ) δ)).exists_bound_of_continuousOn
      (continuous_pw hF hw).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun r u hr hu => ?_⟩
  have := hC (r, u) ⟨abs_le.1 hr, abs_le.1 hu⟩
  rw [Real.norm_eq_abs] at this
  exact le_trans this (le_max_left _ _)

/-- **Pure `∂ᵣ`-partials of a normalized function.** If `F` is `Cᴺ⁺¹` and `F (·, 0)` has zero
`N`-jet at `0`, then `|∂ᵣⁱF (r, u)| ≤ M (r^(N+1−i) + |u|)` on `[0, δ] × [−δ, δ]`, `i ≤ N`. -/
@[tmio T, powerlib_foundation] theorem pure_word_bound {F : ℝ × ℝ → ℝ} {N : ℕ}
    (hF : ContDiff ℝ (N + 1 : ℕ) F)
    (h0 : ∀ i ≤ N, iteratedDeriv i (fun r => F (r, 0)) 0 = 0) (δ : ℝ) :
    ∀ i ≤ N, ∃ M, 0 ≤ M ∧ ∀ r u : ℝ, 0 ≤ r → r ≤ δ → |u| ≤ δ →
      |pw F (List.replicate i true) (r, u)| ≤ M * (r ^ (N + 1 - i) + |u|) := by
  have hdiff : ∀ i ≤ N, ∀ p, DifferentiableAt ℝ (pw F (List.replicate i true)) p :=
    fun i hi p => ((contDiff_pw hF (List.replicate i true) (n := 1)
      (by simp; omega)).differentiable (by norm_num)) p
  have hder : ∀ i ≤ N, ∀ t : ℝ, HasDerivAt (fun s => pw F (List.replicate i true) (s, 0))
      (pw F (List.replicate (i + 1) true) (t, 0)) t := by
    intro i hi t
    rw [List.replicate_succ]
    exact hasDerivAt_pr (hdiff i hi _)
  have hrep : ∀ i ≤ N, ∀ t : ℝ,
      iteratedDeriv i (fun r => F (r, 0)) t = pw F (List.replicate i true) (t, 0) := by
    intro i hi
    induction i with
    | zero => intro t; simp [pw]
    | succ i ih =>
      intro t
      rw [iteratedDeriv_succ]
      have : iteratedDeriv i (fun r => F (r, 0)) = fun s => pw F (List.replicate i true) (s, 0) :=
        funext (ih (by omega))
      rw [this]
      exact (hder i (by omega) t).deriv
  have hzero : ∀ i ≤ N, pw F (List.replicate i true) (0, 0) = 0 := fun i hi => by
    rw [← hrep i hi 0]; exact h0 i hi
  -- downward induction along `[0, δ]`
  have hdown : ∀ j ≤ N + 1, ∃ M, 0 ≤ M ∧ ∀ r ∈ Icc 0 δ,
      |pw F (List.replicate (N + 1 - j) true) (r, 0)| ≤ M * r ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc 0 δ)).exists_bound_of_continuousOn
        ((continuous_pw hF (w := List.replicate (N + 1) true) (by simp)).comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
      refine ⟨max C 0, le_max_right _ _, fun r hr => ?_⟩
      have h1 : |pw F (List.replicate (N + 1) true) (r, 0)| ≤ C := by simpa using hC r hr
      rw [Nat.sub_zero, pow_zero, mul_one]
      exact le_trans h1 (le_max_left _ _)
    | succ j ih =>
      intro hj
      obtain ⟨M, hM, hb⟩ := ih (by omega)
      have hi : N + 1 - j = (N + 1 - (j + 1)) + 1 := by omega
      refine ⟨M, hM, fun r hr => ?_⟩
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun s => pw F (List.replicate (N + 1 - (j + 1)) true) (s, 0))
        (f' := fun s => pw F (List.replicate (N + 1 - j) true) (s, 0)) (C := M * r ^ j)
        (a := 0) (b := r)
        (fun x _ => by
          rw [hi]; exact (hder _ (by omega) x).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          refine le_trans (hb x ⟨hx.1, le_trans hx.2.le hr.2⟩) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le j) hM)
        r ⟨hr.1, le_rfl⟩
      simp only [Real.norm_eq_abs, hzero (N + 1 - (j + 1)) (by omega), sub_zero] at hmvt
      calc |pw F (List.replicate (N + 1 - (j + 1)) true) (r, 0)| ≤ M * r ^ j * r := hmvt
        _ = M * r ^ (j + 1) := by ring
  intro i hi
  obtain ⟨M, hM, hb⟩ := hdown (N + 1 - i) (by omega)
  have hNi : N + 1 - (N + 1 - i) = i := by omega
  rw [hNi] at hb
  obtain ⟨M₂, hM₂, hb₂⟩ := pw_bound_box hF (w := false :: List.replicate i true)
    (by simp; omega) δ
  refine ⟨M + M₂, add_nonneg hM hM₂, fun r u hr0 hrδ hu => ?_⟩
  have hrδ' : |r| ≤ δ := by rw [abs_of_nonneg hr0]; exact hrδ
  have hδ : 0 ≤ δ := le_trans (abs_nonneg u) hu
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => pw F (List.replicate i true) (r, v))
    (f' := fun v => pw F (false :: List.replicate i true) (r, v)) (s := Icc (-δ) δ) (C := M₂)
    (fun v _ => (hasDerivAt_pv (hdiff i hi _)).hasDerivWithinAt)
    (fun v hv => by rw [Real.norm_eq_abs]; exact hb₂ r v hrδ' (abs_le.2 hv))
    (convex_Icc _ _) (x := 0) (y := u) ⟨by linarith, hδ⟩ (abs_le.1 hu)
  simp only [Real.norm_eq_abs, sub_zero] at hmv
  have h1 := hb r ⟨hr0, hrδ⟩
  have h2 : |pw F (List.replicate i true) (r, u)| ≤
      |pw F (List.replicate i true) (r, 0)| + M₂ * |u| := by
    have := abs_sub_abs_le_abs_sub (pw F (List.replicate i true) (r, u))
      (pw F (List.replicate i true) (r, 0))
    linarith
  have h3 : 0 ≤ r ^ (N + 1 - i) := pow_nonneg hr0 _
  nlinarith [mul_nonneg hM (abs_nonneg u), mul_nonneg hM₂ h3]

/-- **Growth from a derivative bound.** If `f' ≥ C` on `[−δ, δ]`, then
`C |u| ≤ |f u − f 0|` for `|u| ≤ δ`. -/
@[tmio T, powerlib_foundation] theorem growth_of_deriv_ge {f f' : ℝ → ℝ} {δ C : ℝ}
    (hf : ∀ v, |v| ≤ δ → HasDerivAt f (f' v) v) (hf' : ∀ v, |v| ≤ δ → C ≤ f' v)
    {u : ℝ} (hu : |u| ≤ δ) : C * |u| ≤ |f u - f 0| := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg u) hu
  have hin : ∀ v ∈ Icc (-δ) δ, |v| ≤ δ := fun v hv => abs_le.2 hv
  have hint : interior (Icc (-δ) δ) = Ioo (-δ) δ := interior_Icc
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-δ) δ) (f := f)
    (fun v hv => (hf v (hin v hv)).continuousAt.continuousWithinAt)
    (by rw [hint]; exact fun v hv =>
      (hf v (hin v (Ioo_subset_Icc_self hv))).differentiableAt.differentiableWithinAt)
    (C := C) (by
      rw [hint]; intro v hv
      rw [(hf v (hin v (Ioo_subset_Icc_self hv))).deriv]
      exact hf' v (hin v (Ioo_subset_Icc_self hv)))
  have hu' := abs_le.1 hu
  rcases le_total 0 u with h | h
  · have := key 0 ⟨by linarith, hδ⟩ u hu' h
    rw [abs_of_nonneg h]
    exact le_trans (by linarith) (le_abs_self _)
  · have := key u hu' 0 ⟨by linarith, hδ⟩ h
    rw [abs_of_nonpos h, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-! ### Affine relations over a parabolic base -/

@[tmio T, powerlib_foundation] private theorem contDiffOn_one_of_hasDerivAt {f f' : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s := by
  have : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f s := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun x hx => (hf x hx).deriv
  simpa using this

/-- **Decay along an affine relation.** If `q (R r) = B r + A r · q r` with `A ≥ 1 + c r²`,
`|B| ≤ M r^(e+2)` and `q` bounded, then `|q| ≤ (M / c) r^e`. -/
@[tmio T, powerlib_foundation] theorem affine_decay {R A B q : ℝ → ℝ} {η K c M Q : ℝ} (e : ℕ)
    (hc : 0 < c) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (hM : 0 ≤ M)
    (hRI : ∀ r ∈ Ioo 0 η, R r ∈ Ioo 0 η) (hRle : ∀ r ∈ Ioo 0 η, R r ≤ r)
    (hRlo : ∀ r ∈ Ioo 0 η, r - K * r ^ 3 ≤ R r)
    (hA : ∀ r ∈ Ioo 0 η, 1 + c * r ^ 2 ≤ A r) (hB : ∀ r ∈ Ioo 0 η, |B r| ≤ M * r ^ (e + 2))
    (hq : ∀ r ∈ Ioo 0 η, |q r| ≤ Q) (hinv : ∀ r ∈ Ioo 0 η, q (R r) = B r + A r * q r) :
    ∀ r ∈ Ioo 0 η, |q r| ≤ M / c * r ^ e := by
  refine decay_of_growth (h := q) (R := R) (B := Q) e hc hK hKη hM hRI hRle hRlo hq
    (fun r hr => ?_)
  have hA0 : 0 < A r := lt_of_lt_of_le (by positivity) (hA r hr)
  have h1 : A r * |q r| ≤ |q (R r)| + |B r| := by
    rw [hinv r hr]
    have := abs_sub (B r + A r * q r) (B r)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hA0] at this
    linarith
  have h2 : (1 + c * r ^ 2) * |q r| ≤ A r * |q r| :=
    mul_le_mul_of_nonneg_right (hA r hr) (abs_nonneg _)
  linarith [hB r hr]

set_option maxHeartbeats 1000000 in
/-- **One affine level.** Let `q (R r) = B r + A r · q r` on `(0, η)` over a parabolic base
(`R` maps `(0, η)` into itself, `r − K r³ ≤ R r ≤ r`, `1/2 ≤ R' ≤ 1`), with `C¹` data,
`1 + c r² ≤ A ≤ 2`, `|A'| ≤ M r`, `|B'| ≤ M r^(e+1)`, `q` continuous with `|q| ≤ M r^e`,
`e ≥ 2`. Then on some `(0, η')`, `q` has a continuous derivative `D` with
`|D| ≤ (M (1 + M) / c) r^(e−1)`. -/
@[tmio T, powerlib_foundation] theorem affine_level {R R' A A' B B' q : ℝ → ℝ}
    {η K c M : ℝ} {e : ℕ} (he : 2 ≤ e)
    (hη : 0 < η) (hη1 : η ≤ 1) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 4) (hc : 0 < c)
    (hM : 0 ≤ M)
    (hRI : ∀ r ∈ Ioo 0 η, R r ∈ Ioo 0 η) (hRle : ∀ r ∈ Ioo 0 η, R r ≤ r)
    (hRlo : ∀ r ∈ Ioo 0 η, r - K * r ^ 3 ≤ R r)
    (hRd : ∀ r ∈ Ioo 0 η, HasDerivAt R (R' r) r) (hR'c : ContinuousOn R' (Ioo 0 η))
    (hR' : ∀ r ∈ Ioo 0 η, 1 / 2 ≤ R' r ∧ R' r ≤ 1)
    (hAd : ∀ r ∈ Ioo 0 η, HasDerivAt A (A' r) r) (hA'c : ContinuousOn A' (Ioo 0 η))
    (hBd : ∀ r ∈ Ioo 0 η, HasDerivAt B (B' r) r) (hB'c : ContinuousOn B' (Ioo 0 η))
    (hA : ∀ r ∈ Ioo 0 η, 1 + c * r ^ 2 ≤ A r ∧ A r ≤ 2)
    (hA' : ∀ r ∈ Ioo 0 η, |A' r| ≤ M * r) (hB' : ∀ r ∈ Ioo 0 η, |B' r| ≤ M * r ^ (e + 1))
    (hqc : ContinuousOn q (Ioo 0 η)) (hq : ∀ r ∈ Ioo 0 η, |q r| ≤ M * r ^ e)
    (hinv : ∀ r ∈ Ioo 0 η, q (R r) = B r + A r * q r) :
    ∃ η', 0 < η' ∧ η' ≤ η ∧ ∃ D : ℝ → ℝ, ContinuousOn D (Ioo 0 η') ∧
      (∀ r ∈ Ioo 0 η', HasDerivAt q (D r) r) ∧
      ∀ r ∈ Ioo 0 η', |D r| ≤ M * (1 + M) / c * r ^ (e - 1) := by
  -- the radius
  set η' := min η (min (c / (10 * (1 + M) ^ 2)) (1 / (3 * (1 + M) + c))) with hη'
  have hη'0 : 0 < η' := lt_min hη (lt_min (by positivity) (by positivity))
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ 1 := le_trans hη'η hη1
  have hη'a : 10 * (1 + M) ^ 2 * η' ≤ c := by
    have : η' ≤ c / (10 * (1 + M) ^ 2) := le_trans (min_le_right _ _) (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hη'b : (3 * (1 + M) + c) * η' ≤ 1 := by
    have : η' ≤ 1 / (3 * (1 + M) + c) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMη : M * η' ≤ 1 / 3 := by nlinarith
  have hcη1 : c * η' ≤ 1 := by nlinarith
  have hcη : c * η' ^ 2 ≤ 1 := by nlinarith
  have hMMη : (M + M ^ 2) * η' ≤ c / 10 := by nlinarith
  have hsub : ∀ r ∈ Ioo 0 η', r ∈ Ioo 0 η := fun r hr => ⟨hr.1, lt_of_lt_of_le hr.2 hη'η⟩
  -- the chart
  set U := Ioo (0 : ℝ) η' ×ˢ Ioo (-1 : ℝ) 1 with hU
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hfst : MapsTo (fun p : ℝ × ℝ => p.1) U (Ioo 0 η) := fun p hp => hsub _ hp.1
  have hRC : ContDiffOn ℝ 1 R (Ioo 0 η) := contDiffOn_one_of_hasDerivAt isOpen_Ioo hRd hR'c
  have hAC : ContDiffOn ℝ 1 A (Ioo 0 η) := contDiffOn_one_of_hasDerivAt isOpen_Ioo hAd hA'c
  have hBC : ContDiffOn ℝ 1 B (Ioo 0 η) := contDiffOn_one_of_hasDerivAt isOpen_Ioo hBd hB'c
  set ρ : ℝ × ℝ → ℝ := fun p => R p.1 with hρ
  set Φ : ℝ × ℝ → ℝ := fun p => B p.1 + A p.1 * p.2 with hΦ
  have hρC : ContDiffOn ℝ 1 ρ U := hRC.comp contDiffOn_fst hfst
  have hΦC : ContDiffOn ℝ 1 Φ U :=
    (hBC.comp contDiffOn_fst hfst).add ((hAC.comp contDiffOn_fst hfst).mul contDiffOn_snd)
  have hpart : ∀ r ∈ Ioo 0 η', ∀ v : ℝ, |v| < 1 →
      pr ρ (r, v) = R' r ∧ pv ρ (r, v) = 0 ∧ pv Φ (r, v) = A r ∧
        pr Φ (r, v) = B' r + A' r * v := by
    intro r hr v hv
    have hmem : (r, v) ∈ U := ⟨hr, abs_lt.1 hv⟩
    have hρd : DifferentiableAt ℝ ρ (r, v) :=
      (hρC.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hmem)
    have hΦd : DifferentiableAt ℝ Φ (r, v) :=
      (hΦC.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hmem)
    refine ⟨(hasDerivAt_pr hρd).unique (hRd r (hsub r hr)),
      (hasDerivAt_pv hρd).unique (hasDerivAt_const v (R r)), (hasDerivAt_pv hΦd).unique ?_,
      (hasDerivAt_pr hΦd).unique ((hBd r (hsub r hr)).add ((hAd r (hsub r hr)).mul_const v))⟩
    exact (((hasDerivAt_id' v).const_mul (A r)).const_add (B r)).congr_deriv (mul_one _)
  -- the engine
  have hqs : ∀ r ∈ Ioo 0 η', |q r| ≤ M * η' * r := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans hr.2.le hη'1
    have : r ^ e ≤ r ^ 2 := pow_le_pow_of_le_one hr.1.le hr1 he
    calc |q r| ≤ M * r ^ e := hq r (hsub r hr)
      _ ≤ M * r ^ 2 := mul_le_mul_of_nonneg_left this hM
      _ = M * r * r := by ring
      _ ≤ M * η' * r := by
          apply mul_le_mul_of_nonneg_right _ hr.1.le
          exact mul_le_mul_of_nonneg_left hr.2.le hM
  have hκ0 : 0 ≤ M * η' := by positivity
  obtain ⟨D, hDc, hDs, hDb, hrel⟩ := graph_hasStrictDerivAt (ρ := ρ) (Φ := Φ) (q := q)
    (η := η') (κ := M * η') (K := K) (c := c) (ε := c / 10) hρC hΦC
    (hqc.mono fun r hr => hsub r hr) hqs hκ0 (by linarith) (by nlinarith) hK
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη'0.le hη'η 2) hK) hKη) hc hcη
    (by positivity) (by linarith) (by nlinarith)
    (fun p hp1 hp2 => by
      obtain ⟨r, v⟩ := p
      simp only at hp1 hp2 ⊢
      have hr1 : r ≤ 1 := le_trans hp1.2.le hη'1
      have hv1 : |v| < 1 := by
        have : M * η' * r ≤ 1 / 3 := le_trans (mul_le_of_le_one_right hκ0 hr1) hMη
        linarith
      obtain ⟨e1, e2, e3, e4⟩ := hpart r hp1 v hv1
      change 1 / 2 ≤ pr ρ (r, v) ∧ pr ρ (r, v) ≤ 1 ∧ |pv ρ (r, v)| ≤ c / 10 * r ^ 2 ∧
        1 + c * r ^ 2 ≤ pv Φ (r, v) ∧ pv Φ (r, v) ≤ 2 ∧ |pr Φ (r, v)| ≤ c / 10 * r ^ 2
      rw [e1, e2, e3, e4, abs_zero]
      obtain ⟨hR1, hR2⟩ := hR' r (hsub r hp1)
      obtain ⟨hA1, hA2⟩ := hA r (hsub r hp1)
      refine ⟨hR1, hR2, by positivity, hA1, hA2, ?_⟩
      have hb1 : |B' r| ≤ M * η' * r ^ 2 := by
        have h3 : r ^ (e + 1) ≤ r ^ 3 := pow_le_pow_of_le_one hp1.1.le hr1 (by omega)
        calc |B' r| ≤ M * r ^ (e + 1) := hB' r (hsub r hp1)
          _ ≤ M * r ^ 3 := mul_le_mul_of_nonneg_left h3 hM
          _ = M * r * r ^ 2 := by ring
          _ ≤ M * η' * r ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
              exact mul_le_mul_of_nonneg_left hp1.2.le hM
      have hb2 : |A' r * v| ≤ M ^ 2 * η' * r ^ 2 := by
        rw [abs_mul]
        calc |A' r| * |v| ≤ (M * r) * (M * η' * r) :=
              mul_le_mul (hA' r (hsub r hp1)) hp2 (abs_nonneg _) (mul_nonneg hM hp1.1.le)
          _ = M ^ 2 * η' * r ^ 2 := by ring
      have hsum := abs_add_le (B' r) (A' r * v)
      have : (M + M ^ 2) * η' * r ^ 2 ≤ c / 10 * r ^ 2 :=
        mul_le_mul_of_nonneg_right hMMη (sq_nonneg r)
      nlinarith)
    (fun r hr => ⟨⟨(hRI r (hsub r hr)).1, lt_of_le_of_lt (hRle r (hsub r hr)) hr.2⟩,
      hRle r (hsub r hr), hRlo r (hsub r hr)⟩)
    (fun r hr => hinv r (hsub r hr))
  -- the relation of `D`
  have hrel' : ∀ r ∈ Ioo 0 η', D (R r) * R' r = B' r + A' r * q r + A r * D r := by
    intro r hr
    have hv1 : |q r| < 1 := by
      have : M * η' * r ≤ 1 / 3 :=
        le_trans (mul_le_of_le_one_right hκ0 (le_trans hr.2.le hη'1)) hMη
      linarith [hqs r hr]
    obtain ⟨e1, e2, e3, e4⟩ := hpart r hr (q r) hv1
    have := hrel r hr
    change D (R r) * (pr ρ (r, q r) + pv ρ (r, q r) * D r) =
      pr Φ (r, q r) + pv Φ (r, q r) * D r at this
    rw [e1, e2, e3, e4, zero_mul, add_zero] at this
    exact this
  refine ⟨η', hη'0, hη'η, D, hDc, fun r hr => (hDs r hr).hasDerivAt, ?_⟩
  -- decay of `D`
  refine decay_of_growth (h := D) (R := R) (B := 1) (e - 1) hc hK
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη'0.le hη'η 2) hK) hKη)
    (by positivity)
    (fun r hr => ⟨(hRI r (hsub r hr)).1, lt_of_le_of_lt (hRle r (hsub r hr)) hr.2⟩)
    (fun r hr => hRle r (hsub r hr)) (fun r hr => hRlo r (hsub r hr)) hDb (fun r hr => ?_)
  have he' : e - 1 + 2 = e + 1 := by omega
  rw [he']
  obtain ⟨hR1, hR2⟩ := hR' r (hsub r hr)
  obtain ⟨hA1, -⟩ := hA r (hsub r hr)
  have hA0 : 0 < A r := lt_of_lt_of_le (by positivity) hA1
  have hlhs : |D (R r) * R' r| ≤ |D (R r)| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < R' r)]
    exact mul_le_of_le_one_right (abs_nonneg _) hR2
  have h1 : A r * |D r| ≤ |D (R r) * R' r| + |B' r| + |A' r| * |q r| := by
    rw [hrel' r hr]
    have t1 := abs_sub (B' r + A' r * q r + A r * D r) (B' r + A' r * q r)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hA0] at t1
    have t2 := abs_add_le (B' r) (A' r * q r)
    rw [abs_mul] at t2
    linarith
  have h2 : |A' r| * |q r| ≤ M * r * (M * r ^ e) :=
    mul_le_mul (hA' r (hsub r hr)) (hq r (hsub r hr)) (abs_nonneg _) (mul_nonneg hM hr.1.le)
  have h3 : M * r * (M * r ^ e) = M ^ 2 * r ^ (e + 1) := by ring
  have h4 : (1 + c * r ^ 2) * |D r| ≤ A r * |D r| :=
    mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
  have h5 := hB' r (hsub r hr)
  have h6 : M * (1 + M) * r ^ (e + 1) = M * r ^ (e + 1) + M ^ 2 * r ^ (e + 1) := by ring
  linarith

/-! ### The prolonged invariance relation -/

/-- The base map `R r = r + r³ α (r, φ r)`. -/
def exprR : JExpr := add var (mul (mul var (mul var var)) (pa []))

/-- `R' = 1 + 3 r² α + r³ (∂ᵣα + ∂ᵤα φ')` along the graph. -/
def exprRp : JExpr := D (const 0) exprR

/-- The coefficient `Q = 1 + r² ∂ᵤβ − φ' (R r) r³ ∂ᵤα` of the top derivative. -/
def exprQ : JExpr := add (add (const 1) (mul (mul var var) (pb [false])))
  (mul (const (-1)) (mul (phiR 1) (mul (mul var (mul var var)) (pa [false]))))

/-- The first inhomogeneous term `H₁ = 2 r β + r² ∂ᵣβ + φ' (R r) r³ ∂ᵤα φ'`. -/
def exprH1 : JExpr := add (add (mul (mul (const 2) var) (pb [])) (mul (mul var var) (pb [true])))
  (mul (mul (phiR 1) (mul (mul var (mul var var)) (pa [false]))) (phi 1))

/-- One differentiation of `φ⁽ˡ⁾ (R r) R'^ℓ = Q φ⁽ˡ⁾ + H`: the new inhomogeneous term
`D H + (D Q) φ⁽ˡ⁾ − φ⁽ˡ⁾ (R r) D (R'^ℓ)`. -/
def hstep (ℓ : ℕ) (H : JExpr) : JExpr :=
  add (add (D exprRp H) (mul (D exprRp exprQ) (phi ℓ)))
    (mul (const (-1)) (mul (phiR ℓ) (D exprRp (npow exprRp ℓ))))

/-- The inhomogeneous terms `Hₗ`; at `ℓ = 2` the cancelling atoms of order `2` are removed. -/
def exprH : ℕ → JExpr
  | 0 => const 0
  | 1 => exprH1
  | 2 => zeroTop 2 (hstep 1 exprH1)
  | n + 3 => hstep (n + 2) (exprH (n + 2))

@[tmio T, powerlib_foundation] theorem order_exprRp : order exprRp ≤ 1 := by decide

@[tmio T, powerlib_foundation] theorem depth_exprRp : depth exprRp ≤ 1 := by decide

@[tmio T, powerlib_foundation] theorem order_exprQ : order exprQ ≤ 1 := by decide

@[tmio T, powerlib_foundation] theorem depth_exprQ : depth exprQ ≤ 1 := by decide

/-- The weight of `D Q` is at least `1`. -/
@[tmio T, powerlib_foundation] theorem wt_DQ (N : ℕ) : 1 ≤ wt N (D exprRp exprQ) := by
  have h1 := wt_D N exprRp (mul (mul var var) (pb [false]))
  have h2 := wt_D N exprRp
    (mul (const (-1)) (mul (phiR 1) (mul (mul var (mul var var)) (pa [false]))))
  have e : D exprRp exprQ = add (add (const 0) (D exprRp (mul (mul var var) (pb [false]))))
      (D exprRp (mul (const (-1)) (mul (phiR 1) (mul (mul var (mul var var)) (pa [false]))))) :=
    rfl
  rw [e]
  simp [wt, wb] at h1 h2 ⊢
  omega

/-- The weight of `D R'` is at least `1`. -/
@[tmio T, powerlib_foundation] theorem wt_DRp (N : ℕ) : 1 ≤ wt N (D exprRp exprRp) := by
  have h1 := wt_D N (const 0) (mul (mul var (mul var var)) (pa []))
  have h2 := wt_D N exprRp (D (const 0) (mul (mul var (mul var var)) (pa [])))
  have e : D exprRp exprRp =
      add (const 0) (D exprRp (D (const 0) (mul (mul var (mul var var)) (pa [])))) := rfl
  rw [e]
  simp [wt] at h1 h2 ⊢
  omega

/-- Order, depth and weight of one differentiation step. -/
@[tmio T, powerlib_foundation] theorem hstep_props (N ℓ : ℕ) (H : JExpr) :
    order (hstep ℓ H) ≤ max (order H + 1) (max ℓ 2) ∧
      depth (hstep ℓ H) ≤ max (depth H + 1) 2 ∧
      min (wt N H - 1) (N + 2 - ℓ) ≤ wt N (hstep ℓ H) := by
  have o1 := order_D order_exprRp H
  have o2 : order (D exprRp exprQ) ≤ 2 :=
    le_trans (order_D order_exprRp _) (by have := order_exprQ; omega)
  have o3 : order (D exprRp (npow exprRp ℓ)) ≤ 2 :=
    le_trans (order_D order_exprRp _)
      (by have := order_npow exprRp ℓ; have := order_exprRp; omega)
  have d1 := depth_D depth_exprRp H
  have d2 : depth (D exprRp exprQ) ≤ 2 :=
    le_trans (depth_D depth_exprRp _) (by have := depth_exprQ; omega)
  have d3 : depth (D exprRp (npow exprRp ℓ)) ≤ 2 :=
    le_trans (depth_D depth_exprRp _)
      (by have := depth_npow exprRp ℓ; have := depth_exprRp; omega)
  have w1 := wt_D N exprRp H
  have w2 := wt_DQ N
  have w3 := wt_D_npow N (wt_DRp N) ℓ
  refine ⟨?_, ?_, ?_⟩
  · simp only [hstep, order]; omega
  · simp only [hstep, depth]; omega
  · simp only [hstep, wt]; split_ifs <;> omega

/-- Order, depth and weight of the inhomogeneous terms: for `ℓ ≥ 1`, `Hₗ` has depth `≤ ℓ`,
order `≤ ℓ` (`≤ ℓ − 1` for `ℓ ≥ 2`) and weight `≥ N + 3 − ℓ`. -/
@[tmio T, powerlib_foundation] theorem exprH_props (N : ℕ) :
    ∀ ℓ, 1 ≤ ℓ → depth (exprH ℓ) ≤ ℓ ∧ order (exprH ℓ) ≤ ℓ ∧
      (2 ≤ ℓ → order (exprH ℓ) ≤ ℓ - 1) ∧ N + 3 - ℓ ≤ wt N (exprH ℓ) := by
  intro ℓ hℓ
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    refine ⟨by decide, by decide, fun h => absurd h (by norm_num), ?_⟩
    simp [exprH, exprH1, wt, wb]
    omega
  | succ ℓ hℓ ih =>
    obtain ⟨hd, ho, ho', hw⟩ := ih
    rcases Nat.lt_or_ge ℓ 2 with h | h
    · obtain rfl : ℓ = 1 := by omega
      obtain ⟨o, d', w⟩ := hstep_props N 1 exprH1
      have hH : exprH (1 + 1) = zeroTop 2 (hstep 1 exprH1) := rfl
      rw [hH]
      have o' : order (zeroTop 2 (hstep 1 exprH1)) ≤ 2 - 1 :=
        order_zeroTop _ (le_trans o (by simp only [exprH] at ho; omega))
      have dz := depth_zeroTop 2 (hstep 1 exprH1)
      have wz := wt_zeroTop N 2 (hstep 1 exprH1)
      simp only [exprH] at hd ho hw
      refine ⟨by omega, by omega, fun _ => by omega, by omega⟩
    · obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
      have hH : exprH (n + 2 + 1) = hstep (n + 2) (exprH (n + 2)) := rfl
      rw [hH]
      obtain ⟨o, d', w⟩ := hstep_props N (n + 2) (exprH (n + 2))
      have := ho' h
      refine ⟨by omega, by omega, fun _ => by omega, by omega⟩

section Jet

variable {d : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {PA PB : List Bool → ℝ → ℝ}

local notation "𝔈" => eval d R PA PB

@[tmio T, powerlib_foundation] theorem eval_exprRp (r : ℝ) :
    𝔈 exprRp r = 1 + 3 * r ^ 2 * PA [] r + r ^ 3 * (PA [true] r + PA [false] r * d 1 r) := by
  simp only [exprRp, exprR, D, eval]
  push_cast
  ring

@[tmio T, powerlib_foundation] theorem eval_exprQ (r : ℝ) :
    𝔈 exprQ r = 1 + r ^ 2 * PB [false] r - d 1 (R r) * (r ^ 3 * PA [false] r) := by
  simp only [exprQ, eval]
  push_cast
  ring

@[tmio T, powerlib_foundation] theorem eval_exprH1 (r : ℝ) :
    𝔈 exprH1 r = 2 * r * PB [] r + r ^ 2 * PB [true] r +
      d 1 (R r) * (r ^ 3 * PA [false] r) * d 1 r := by
  simp only [exprH1, eval]
  push_cast
  ring

/-- The removed atoms of `H₂` cancel. -/
@[tmio T, powerlib_foundation] theorem eval_exprH2 (r : ℝ) :
    𝔈 (exprH 2) r = 𝔈 (hstep 1 exprH1) r := by
  simp only [exprH, hstep, zeroTop, exprH1, exprQ, exprRp, exprR, npow, D, eval,
    Nat.reduceEqDiff, ↓reduceIte, Nat.reduceAdd]
  push_cast
  ring

/-- **The first derivative of the invariance relation**:
`φ' (R r) R' = Q φ' + H₁` from `φ (R r) = φ r + r² β`. -/
@[tmio T, powerlib_foundation] theorem identity_one {s : Set ℝ} (hs : IsOpen s) {r : ℝ}
    (hr : r ∈ s) (h0 : ∀ x ∈ s, d 0 (R x) = d 0 x + x ^ 2 * PB [] x)
    (hd : HasDerivAt (d 0) (d 1 r) r) (hdR : HasDerivAt (d 0) (d 1 (R r)) (R r))
    (hR : HasDerivAt R (𝔈 exprRp r) r)
    (hB : HasDerivAt (PB []) (PB [true] r + PB [false] r * d 1 r) r) :
    d 1 (R r) * 𝔈 exprRp r ^ 1 = 𝔈 exprQ r * d 1 r + 𝔈 (exprH 1) r := by
  have h₁ : HasDerivAt (fun x => d 0 (R x)) (d 1 (R r) * 𝔈 exprRp r) r := hdR.comp r hR
  have h₂ : HasDerivAt (fun x => d 0 x + x ^ 2 * PB [] x)
      (d 1 r + (2 * r * PB [] r + r ^ 2 * (PB [true] r + PB [false] r * d 1 r))) r := by
    have := hd.add ((hasDerivAt_pow 2 r).mul hB)
    exact this.congr_deriv (by push_cast; ring)
  have heq : (fun x => d 0 (R x)) =ᶠ[𝓝 r] fun x => d 0 x + x ^ 2 * PB [] x := by
    filter_upwards [hs.mem_nhds hr] with x hx using h0 x hx
  have key := h₁.unique (h₂.congr_of_eventuallyEq heq)
  have hH : exprH 1 = exprH1 := rfl
  rw [eval_exprQ, hH, eval_exprH1, pow_one]
  linear_combination key

/-- **One differentiation of the level relation**: for `ℓ ≥ 1`,
`φ⁽ˡ⁾ (R r) R'^ℓ = Q φ⁽ˡ⁾ + Hₗ` near `r` gives the same at `ℓ + 1`. -/
@[tmio T, powerlib_foundation] theorem identity_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {s : Set ℝ}
    (hs : IsOpen s) {r : ℝ} (hr : r ∈ s)
    (hI : ∀ x ∈ s, d ℓ (R x) * 𝔈 exprRp x ^ ℓ = 𝔈 exprQ x * d ℓ x + 𝔈 (exprH ℓ) x)
    (hd : ∀ i ≤ ℓ, HasDerivAt (d i) (d (i + 1) r) r)
    (hdR : ∀ i ≤ ℓ, HasDerivAt (d i) (d (i + 1) (R r)) (R r))
    (hR : HasDerivAt R (𝔈 exprRp r) r)
    (hA : ∀ w : List Bool, w.length ≤ ℓ →
      HasDerivAt (PA w) (PA (true :: w) r + PA (false :: w) r * d 1 r) r)
    (hB : ∀ w : List Bool, w.length ≤ ℓ →
      HasDerivAt (PB w) (PB (true :: w) r + PB (false :: w) r * d 1 r) r) :
    d (ℓ + 1) (R r) * 𝔈 exprRp r ^ (ℓ + 1) =
      𝔈 exprQ r * d (ℓ + 1) r + 𝔈 (exprH (ℓ + 1)) r := by
  obtain ⟨hdep, hord, -, -⟩ := exprH_props 0 ℓ hℓ
  have hoP := le_trans (order_npow exprRp ℓ) order_exprRp
  have hdP := le_trans (depth_npow exprRp ℓ) depth_exprRp
  have hoQ := order_exprQ
  have hdQ := depth_exprQ
  have ho₁ : order (mul (phiR ℓ) (npow exprRp ℓ)) ≤ ℓ := by simp only [order]; omega
  have hd₁ : depth (mul (phiR ℓ) (npow exprRp ℓ)) ≤ ℓ := by simp only [depth]; omega
  have ho₂ : order (add (mul exprQ (phi ℓ)) (exprH ℓ)) ≤ ℓ := by simp only [order]; omega
  have hd₂ : depth (add (mul exprQ (phi ℓ)) (exprH ℓ)) ≤ ℓ := by simp only [depth]; omega
  have h₁ := hasDerivAt_eval (Rp := exprRp) (mul (phiR ℓ) (npow exprRp ℓ))
    (fun i hi => hd i (le_trans hi ho₁)) (fun i hi => hdR i (le_trans hi ho₁)) hR
    (fun w hw => hA w (le_trans hw hd₁)) (fun w hw => hB w (le_trans hw hd₁))
  have h₂ := hasDerivAt_eval (Rp := exprRp) (add (mul exprQ (phi ℓ)) (exprH ℓ))
    (fun i hi => hd i (le_trans hi ho₂)) (fun i hi => hdR i (le_trans hi ho₂)) hR
    (fun w hw => hA w (le_trans hw hd₂)) (fun w hw => hB w (le_trans hw hd₂))
  have heq : 𝔈 (mul (phiR ℓ) (npow exprRp ℓ)) =ᶠ[𝓝 r]
      𝔈 (add (mul exprQ (phi ℓ)) (exprH ℓ)) := by
    filter_upwards [hs.mem_nhds hr] with x hx
    simp only [eval, eval_npow]
    exact hI x hx
  have key := h₁.unique (h₂.congr_of_eventuallyEq heq)
  have hH : 𝔈 (exprH (ℓ + 1)) r = 𝔈 (hstep ℓ (exprH ℓ)) r := by
    rcases Nat.lt_or_ge ℓ 2 with h | h
    · obtain rfl : ℓ = 1 := by omega
      exact eval_exprH2 r
    · obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
      rfl
  rw [hH]
  simp only [D, eval, eval_npow] at key
  simp only [hstep, eval]
  push_cast at key ⊢
  linear_combination key

set_option maxHeartbeats 4000000 in
/-- **The level step.** On `(0, η)` let `R` be a parabolic base with `R' = eval exprRp`,
`1/2 ≤ R' ≤ 1`, `R' ≥ 1 − L r²`, `1 + c r² ≤ Q ≤ 3/2`, and let the chart words satisfy the chain
rule (length `< N`), be continuous and bounded with weights (length `≤ N`). If on `(0, η₀)` the
derivatives `d i` (`d (i+1) = (d i)'`) exist up to `d ℓ`, `d ℓ` is continuous,
`|d i| ≤ M r^(N+1−i)` for `i ≤ ℓ`, and the level-`ℓ` relation holds, `2 ≤ ℓ < N`, then the same
holds at level `ℓ + 1` on some `(0, η₁)`. -/
@[tmio T, powerlib_foundation] theorem level_step {N ℓ : ℕ} {η K L c : ℝ}
    (hℓ : 2 ≤ ℓ) (hℓN : ℓ + 1 ≤ N) (hη1 : η ≤ 1) (hK : 0 ≤ K)
    (hKη : K * η ^ 2 ≤ 1 / 4) (hL : 0 ≤ L) (hc : 0 < c)
    (hdsucc : ∀ i, d (i + 1) = deriv (d i))
    (hRI : ∀ r ∈ Ioo 0 η, R r ∈ Ioo 0 η) (hRle : ∀ r ∈ Ioo 0 η, R r ≤ r)
    (hRlo : ∀ r ∈ Ioo 0 η, r - K * r ^ 3 ≤ R r)
    (hRd : ∀ r ∈ Ioo 0 η, HasDerivAt R (𝔈 exprRp r) r)
    (hRp : ∀ r ∈ Ioo 0 η, 1 / 2 ≤ 𝔈 exprRp r ∧ 𝔈 exprRp r ≤ 1 ∧ 1 - L * r ^ 2 ≤ 𝔈 exprRp r)
    (hQ : ∀ r ∈ Ioo 0 η, 1 + c * r ^ 2 ≤ 𝔈 exprQ r ∧ 𝔈 exprQ r ≤ 3 / 2)
    (hAd : ∀ w : List Bool, w.length + 1 ≤ N → ∀ r ∈ Ioo 0 η,
      HasDerivAt (PA w) (PA (true :: w) r + PA (false :: w) r * d 1 r) r)
    (hBd : ∀ w : List Bool, w.length + 1 ≤ N → ∀ r ∈ Ioo 0 η,
      HasDerivAt (PB w) (PB (true :: w) r + PB (false :: w) r * d 1 r) r)
    (hAc : ∀ w : List Bool, w.length ≤ N → ContinuousOn (PA w) (Ioo 0 η))
    (hBc : ∀ w : List Bool, w.length ≤ N → ContinuousOn (PB w) (Ioo 0 η))
    (hAb : ∀ w : List Bool, w.length ≤ N → ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η, |PA w r| ≤ M)
    (hBb : ∀ w : List Bool, w.length ≤ N →
      ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η, |PB w r| ≤ M * r ^ wb N w)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀η : η₀ ≤ η)
    (ha : ∀ i < ℓ, ∀ r ∈ Ioo 0 η₀, HasDerivAt (d i) (d (i + 1) r) r)
    (hb : ContinuousOn (d ℓ) (Ioo 0 η₀))
    (hdec : ∀ i ≤ ℓ, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η₀, |d i r| ≤ M * r ^ (N + 1 - i))
    (hI : ∀ r ∈ Ioo 0 η₀, d ℓ (R r) * 𝔈 exprRp r ^ ℓ = 𝔈 exprQ r * d ℓ r + 𝔈 (exprH ℓ) r) :
    ∃ η₁, 0 < η₁ ∧ η₁ ≤ η₀ ∧ (∀ i < ℓ + 1, ∀ r ∈ Ioo 0 η₁, HasDerivAt (d i) (d (i + 1) r) r) ∧
      ContinuousOn (d (ℓ + 1)) (Ioo 0 η₁) ∧
      (∀ i ≤ ℓ + 1, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η₁, |d i r| ≤ M * r ^ (N + 1 - i)) ∧
      ∀ r ∈ Ioo 0 η₁, d (ℓ + 1) (R r) * 𝔈 exprRp r ^ (ℓ + 1) =
        𝔈 exprQ r * d (ℓ + 1) r + 𝔈 (exprH (ℓ + 1)) r := by
  obtain ⟨hdepH, -, hordH', hwH⟩ := exprH_props N ℓ (by omega)
  have hordH := hordH' hℓ
  -- the working interval, on which `R'^ℓ ≥ 3/4`
  set η₂ := min η₀ (1 / (4 * ((ℓ : ℝ) * L + 1))) with hη₂
  have hη₂0 : 0 < η₂ := lt_min hη₀ (by positivity)
  have hη₂η₀ : η₂ ≤ η₀ := min_le_left _ _
  have hη₂L : 4 * ((ℓ : ℝ) * L + 1) * η₂ ≤ 1 := by
    have : η₂ ≤ 1 / (4 * ((ℓ : ℝ) * L + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  set s := Ioo (0 : ℝ) η₂ with hs
  have hsη₀ : ∀ r ∈ s, r ∈ Ioo 0 η₀ := fun r hr => ⟨hr.1, lt_of_lt_of_le hr.2 hη₂η₀⟩
  have hsη : ∀ r ∈ s, r ∈ Ioo 0 η := fun r hr => ⟨hr.1, lt_of_lt_of_le (hsη₀ r hr).2 hη₀η⟩
  have hs1 : ∀ r ∈ s, 0 < r ∧ r ≤ 1 := fun r hr => ⟨hr.1, le_trans (hsη r hr).2.le hη1⟩
  have hRs : ∀ r ∈ s, R r ∈ s := fun r hr =>
    ⟨(hRI r (hsη r hr)).1, lt_of_le_of_lt (hRle r (hsη r hr)) hr.2⟩
  -- atoms, bounds, continuity, derivatives
  have hdd : ∀ i ≤ ℓ, ∃ M, 0 ≤ M ∧ ∀ r ∈ s,
      |d i r| ≤ M * r ^ (N + 1 - i) ∧ |d i (R r)| ≤ M * r ^ (N + 1 - i) := by
    intro i hi
    obtain ⟨M, hM, h⟩ := hdec i hi
    refine ⟨M, hM, fun r hr => ⟨h r (hsη₀ r hr), le_trans (h (R r) (hsη₀ _ (hRs r hr))) ?_⟩⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hRs r hr).1.le (hRle r (hsη r hr)) _) hM
  have bnd : ∀ e : JExpr, order e ≤ ℓ → depth e ≤ N → ∀ k, k ≤ wt N e →
      ∃ M, 0 ≤ M ∧ ∀ r ∈ s, |𝔈 e r| ≤ M * r ^ k := by
    intro e ho hdp k hk
    obtain ⟨M, hM, h⟩ := bound_eval N hs1 e (fun i hi => hdd i (le_trans hi ho))
      (fun w hw => by
        obtain ⟨M, hM, h⟩ := hAb w (le_trans hw hdp)
        exact ⟨M, hM, fun r hr => h r (hsη r hr)⟩)
      (fun w hw => by
        obtain ⟨M, hM, h⟩ := hBb w (le_trans hw hdp)
        exact ⟨M, hM, fun r hr => h r (hsη r hr)⟩)
    exact ⟨M, hM, fun r hr => le_trans (h r hr) (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (hs1 r hr).1.le (hs1 r hr).2 hk) hM)⟩
  have hRc : ContinuousOn R s := fun r hr =>
    (hRd r (hsη r hr)).continuousAt.continuousWithinAt
  have hdc : ∀ i ≤ ℓ, ContinuousOn (d i) s := by
    intro i hi
    rcases eq_or_lt_of_le hi with h | h
    · subst h; exact hb.mono fun r hr => hsη₀ r hr
    · exact fun r hr => (ha i h r (hsη₀ r hr)).continuousAt.continuousWithinAt
  have cnt : ∀ e : JExpr, order e ≤ ℓ → depth e ≤ N → ContinuousOn (𝔈 e) s :=
    fun e ho hdp => continuousOn_eval e
      (fun i hi => ⟨hdc i (le_trans hi ho), (hdc i (le_trans hi ho)).comp hRc hRs⟩)
      (fun w hw => (hAc w (le_trans hw hdp)).mono fun r hr => hsη r hr)
      (fun w hw => (hBc w (le_trans hw hdp)).mono fun r hr => hsη r hr)
  have der : ∀ e : JExpr, order e + 1 ≤ ℓ → depth e + 1 ≤ N → ∀ r ∈ s,
      HasDerivAt (𝔈 e) (𝔈 (D exprRp e) r) r := fun e ho hdp r hr =>
    hasDerivAt_eval e (fun i hi => ha i (by omega) r (hsη₀ r hr))
      (fun i hi => ha i (by omega) (R r) (hsη₀ _ (hRs r hr))) (hRd r (hsη r hr))
      (fun w hw => hAd w (by omega) r (hsη r hr)) (fun w hw => hBd w (by omega) r (hsη r hr))
  -- orders, depths, weights
  have hoRp := order_exprRp
  have hdRp := depth_exprRp
  have hoQ := order_exprQ
  have hdQ := depth_exprQ
  have hoP := le_trans (order_npow exprRp ℓ) hoRp
  have hdP := le_trans (depth_npow exprRp ℓ) hdRp
  have hoDQ := order_D hoRp exprQ
  have hdDQ := depth_D hdRp exprQ
  have hoDP := order_D hoRp (npow exprRp ℓ)
  have hdDP := depth_D hdRp (npow exprRp ℓ)
  have hoDH := order_D hoRp (exprH ℓ)
  have hdDH := depth_D hdRp (exprH ℓ)
  have hwDH := wt_D N exprRp (exprH ℓ)
  obtain ⟨MQ, hMQ, bQ⟩ := bnd exprQ (by omega) (by omega) 0 (Nat.zero_le _)
  obtain ⟨MQ', hMQ', bQ'⟩ := bnd (D exprRp exprQ) (by omega) (by omega) 1 (wt_DQ N)
  obtain ⟨MP', hMP', bP'⟩ := bnd (D exprRp (npow exprRp ℓ)) (by omega) (by omega) 1
    (wt_D_npow N (wt_DRp N) ℓ)
  obtain ⟨MH, hMH, bH⟩ := bnd (exprH ℓ) (by omega) (by omega) (N + 1 - ℓ + 2) (by omega)
  obtain ⟨MH', hMH', bH'⟩ := bnd (D exprRp (exprH ℓ)) (by omega) (by omega) (N + 1 - ℓ + 1)
    (by omega)
  obtain ⟨Mq, hMq, bq⟩ := hdec ℓ le_rfl
  -- the power `P = R'^ℓ`
  have hPv : ∀ r, 𝔈 (npow exprRp ℓ) r = 𝔈 exprRp r ^ ℓ := fun r => eval_npow _ _ _
  have hPb : ∀ r ∈ s, 3 / 4 ≤ 𝔈 (npow exprRp ℓ) r ∧ 𝔈 (npow exprRp ℓ) r ≤ 1 := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hRp r (hsη r hr)
    obtain ⟨hr0, hr1⟩ := hs1 r hr
    rw [hPv]
    have hr2 : r ^ 2 ≤ η₂ := le_trans (by nlinarith) hr.2.le
    have hℓL : (0 : ℝ) ≤ ℓ * L := by positivity
    have hLr : (ℓ : ℝ) * (L * r ^ 2) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hr2 hℓL
      nlinarith
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hLr2 : L * r ^ 2 ≤ 1 / 8 := by nlinarith [mul_nonneg hL (sq_nonneg r)]
    have hBer := one_add_mul_le_pow (a := -(L * r ^ 2)) (by nlinarith) ℓ
    have hmono : (1 + -(L * r ^ 2)) ^ ℓ ≤ 𝔈 exprRp r ^ ℓ :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) ℓ
    exact ⟨by nlinarith, pow_le_one₀ (by linarith) h2⟩
  have hP0 : ∀ r ∈ s, 𝔈 (npow exprRp ℓ) r ≠ 0 := fun r hr => by linarith [(hPb r hr).1]
  -- the affine data
  set e := N + 1 - ℓ with he
  have he2 : 2 ≤ e := by omega
  set M := 2 * (MQ' + MQ * MP') + 2 * (MH' + MH * MP') + Mq with hMdef
  have hM : 0 ≤ M := by positivity
  have hden : ∀ r ∈ s, 1 / 𝔈 (npow exprRp ℓ) r ^ 2 ≤ 2 := by
    intro r hr
    have h1 := (hPb r hr).1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hA'b : ∀ r ∈ s, |(𝔈 (D exprRp exprQ) r * 𝔈 (npow exprRp ℓ) r -
      𝔈 exprQ r * 𝔈 (D exprRp (npow exprRp ℓ)) r) / 𝔈 (npow exprRp ℓ) r ^ 2| ≤ M * r := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hs1 r hr
    obtain ⟨hP1, hP2⟩ := hPb r hr
    have e1 := bQ' r hr
    have e2 := bQ r hr
    have e3 := bP' r hr
    rw [pow_one] at e1 e3
    rw [pow_zero, mul_one] at e2
    have hnum : |𝔈 (D exprRp exprQ) r * 𝔈 (npow exprRp ℓ) r -
        𝔈 exprQ r * 𝔈 (D exprRp (npow exprRp ℓ)) r| ≤ (MQ' + MQ * MP') * r := by
      have t1 : |𝔈 (D exprRp exprQ) r * 𝔈 (npow exprRp ℓ) r| ≤ MQ' * r := by
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 𝔈 (npow exprRp ℓ) r)]
        nlinarith [abs_nonneg (𝔈 (D exprRp exprQ) r)]
      have t2 : |𝔈 exprQ r * 𝔈 (D exprRp (npow exprRp ℓ)) r| ≤ MQ * (MP' * r) := by
        rw [abs_mul]; exact mul_le_mul e2 e3 (abs_nonneg _) hMQ
      have := abs_sub _ _ |>.trans (add_le_add t1 t2)
      nlinarith
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 𝔈 (npow exprRp ℓ) r ^ 2), div_eq_mul_one_div]
    have := hden r hr
    have hpos : (0 : ℝ) ≤ (MQ' + MQ * MP') * r := by positivity
    calc _ ≤ (MQ' + MQ * MP') * r * 2 :=
          mul_le_mul hnum this (by positivity) hpos
      _ = ((MQ' + MQ * MP') * 2) * r := by ring
      _ ≤ M * r := mul_le_mul_of_nonneg_right
          (by rw [hMdef]; nlinarith [mul_nonneg hMH hMP']) hr0.le
  have hB'b : ∀ r ∈ s, |(𝔈 (D exprRp (exprH ℓ)) r * 𝔈 (npow exprRp ℓ) r -
      𝔈 (exprH ℓ) r * 𝔈 (D exprRp (npow exprRp ℓ)) r) / 𝔈 (npow exprRp ℓ) r ^ 2| ≤
        M * r ^ (e + 1) := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hs1 r hr
    obtain ⟨hP1, hP2⟩ := hPb r hr
    have e1 := bH' r hr
    have e2 := bH r hr
    have e3 := bP' r hr
    rw [pow_one] at e3
    have hre : r ^ (e + 2) * r ≤ r ^ (e + 1) := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
    have hnum : |𝔈 (D exprRp (exprH ℓ)) r * 𝔈 (npow exprRp ℓ) r -
        𝔈 (exprH ℓ) r * 𝔈 (D exprRp (npow exprRp ℓ)) r| ≤ (MH' + MH * MP') * r ^ (e + 1) := by
      have t1 : |𝔈 (D exprRp (exprH ℓ)) r * 𝔈 (npow exprRp ℓ) r| ≤ MH' * r ^ (e + 1) := by
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 𝔈 (npow exprRp ℓ) r)]
        nlinarith [abs_nonneg (𝔈 (D exprRp (exprH ℓ)) r), pow_nonneg hr0.le (e + 1)]
      have t2 : |𝔈 (exprH ℓ) r * 𝔈 (D exprRp (npow exprRp ℓ)) r| ≤
          MH * MP' * r ^ (e + 1) := by
        rw [abs_mul]
        calc |𝔈 (exprH ℓ) r| * |𝔈 (D exprRp (npow exprRp ℓ)) r| ≤
            (MH * r ^ (e + 2)) * (MP' * r) := mul_le_mul e2 e3 (abs_nonneg _) (by positivity)
          _ = MH * MP' * (r ^ (e + 2) * r) := by ring
          _ ≤ MH * MP' * r ^ (e + 1) := mul_le_mul_of_nonneg_left hre (by positivity)
      have := abs_sub _ _ |>.trans (add_le_add t1 t2)
      nlinarith
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 𝔈 (npow exprRp ℓ) r ^ 2), div_eq_mul_one_div]
    have := hden r hr
    have hpos : (0 : ℝ) ≤ (MH' + MH * MP') * r ^ (e + 1) := by positivity
    calc _ ≤ (MH' + MH * MP') * r ^ (e + 1) * 2 :=
          mul_le_mul hnum this (by positivity) hpos
      _ = ((MH' + MH * MP') * 2) * r ^ (e + 1) := by ring
      _ ≤ M * r ^ (e + 1) := mul_le_mul_of_nonneg_right
          (by rw [hMdef]; nlinarith [mul_nonneg hMQ hMP']) (pow_nonneg hr0.le _)
  -- the affine level
  obtain ⟨η', hη'0, hη'η₂, Dq, hDc, hDd, hDdec⟩ := affine_level (R := R) (R' := 𝔈 exprRp)
    (A := fun r => 𝔈 exprQ r / 𝔈 (npow exprRp ℓ) r)
    (A' := fun r => (𝔈 (D exprRp exprQ) r * 𝔈 (npow exprRp ℓ) r -
      𝔈 exprQ r * 𝔈 (D exprRp (npow exprRp ℓ)) r) / 𝔈 (npow exprRp ℓ) r ^ 2)
    (B := fun r => 𝔈 (exprH ℓ) r / 𝔈 (npow exprRp ℓ) r)
    (B' := fun r => (𝔈 (D exprRp (exprH ℓ)) r * 𝔈 (npow exprRp ℓ) r -
      𝔈 (exprH ℓ) r * 𝔈 (D exprRp (npow exprRp ℓ)) r) / 𝔈 (npow exprRp ℓ) r ^ 2)
    (q := d ℓ) (η := η₂) (K := K) (c := c) (M := M) (e := e) he2 hη₂0
    (le_trans hη₂η₀ (le_trans hη₀η hη1)) hK
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη₂0.le
      (le_trans hη₂η₀ hη₀η) 2) hK) hKη) hc hM hRs
    (fun r hr => hRle r (hsη r hr)) (fun r hr => hRlo r (hsη r hr))
    (fun r hr => hRd r (hsη r hr)) (cnt exprRp (by omega) (by omega))
    (fun r hr => ⟨(hRp r (hsη r hr)).1, (hRp r (hsη r hr)).2.1⟩)
    (fun r hr => (der exprQ (by omega) (by omega) r hr).div
      (der (npow exprRp ℓ) (by omega) (by omega) r hr) (hP0 r hr))
    (((((cnt (D exprRp exprQ) (by omega) (by omega)).mul
      (cnt (npow exprRp ℓ) (by omega) (by omega))).sub
      ((cnt exprQ (by omega) (by omega)).mul
        (cnt (D exprRp (npow exprRp ℓ)) (by omega) (by omega)))).div
      ((cnt (npow exprRp ℓ) (by omega) (by omega)).pow 2)
        fun r hr => pow_ne_zero 2 (hP0 r hr)))
    (fun r hr => (der (exprH ℓ) (by omega) (by omega) r hr).div
      (der (npow exprRp ℓ) (by omega) (by omega) r hr) (hP0 r hr))
    (((((cnt (D exprRp (exprH ℓ)) (by omega) (by omega)).mul
      (cnt (npow exprRp ℓ) (by omega) (by omega))).sub
      ((cnt (exprH ℓ) (by omega) (by omega)).mul
        (cnt (D exprRp (npow exprRp ℓ)) (by omega) (by omega)))).div
      ((cnt (npow exprRp ℓ) (by omega) (by omega)).pow 2)
        fun r hr => pow_ne_zero 2 (hP0 r hr)))
    (fun r hr => by
      show 1 + c * r ^ 2 ≤ 𝔈 exprQ r / 𝔈 (npow exprRp ℓ) r ∧
        𝔈 exprQ r / 𝔈 (npow exprRp ℓ) r ≤ 2
      obtain ⟨h1, h2⟩ := hQ r (hsη r hr)
      obtain ⟨hP1, hP2⟩ := hPb r hr
      have hP : 0 < 𝔈 (npow exprRp ℓ) r := by linarith
      have hQ0 : 0 < 𝔈 exprQ r := lt_of_lt_of_le (by positivity) h1
      refine ⟨le_trans h1 ?_, ?_⟩
      · rw [le_div_iff₀ hP]; nlinarith
      · rw [div_le_iff₀ hP]; linarith)
    hA'b hB'b ((hdc ℓ le_rfl))
    (fun r hr => by
      have := bq r (hsη₀ r hr)
      refine le_trans this (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr.1.le _))
      rw [hMdef]
      nlinarith [mul_nonneg hMQ hMP', mul_nonneg hMH hMP'])
    (fun r hr => by
      have h := hI r (hsη₀ r hr)
      rw [← hPv] at h
      have hP := hP0 r hr
      field_simp
      linarith)
  -- level `ℓ + 1`
  have hsub : ∀ r ∈ Ioo 0 η', r ∈ s := fun r hr => ⟨hr.1, lt_of_lt_of_le hr.2 hη'η₂⟩
  have hdl : ∀ r ∈ Ioo 0 η', d (ℓ + 1) r = Dq r := fun r hr => by
    rw [hdsucc ℓ]; exact (hDd r hr).deriv
  have hda : ∀ i ≤ ℓ, ∀ r ∈ Ioo 0 η', HasDerivAt (d i) (d (i + 1) r) r := by
    intro i hi r hr
    rcases eq_or_lt_of_le hi with h | h
    · subst h; rw [hdl r hr]; exact hDd r hr
    · exact ha i h r (hsη₀ r (hsub r hr))
  have hRs' : ∀ r ∈ Ioo 0 η', R r ∈ Ioo 0 η' := fun r hr =>
    ⟨(hRs r (hsub r hr)).1, lt_of_le_of_lt (hRle r (hsη r (hsub r hr))) hr.2⟩
  refine ⟨η', hη'0, le_trans hη'η₂ hη₂η₀, fun i hi r hr => hda i (by omega) r hr,
    hDc.congr fun r hr => hdl r hr, ?_, ?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with h | h
    · subst h
      refine ⟨M * (1 + M) / c, by positivity, fun r hr => ?_⟩
      rw [hdl r hr, show N + 1 - (ℓ + 1) = e - 1 by omega]
      exact hDdec r hr
    · obtain ⟨M₁, hM₁, h₁⟩ := hdec i (by omega)
      exact ⟨M₁, hM₁, fun r hr => h₁ r (hsη₀ r (hsub r hr))⟩
  · intro r hr
    exact identity_step (by omega) isOpen_Ioo hr (fun x hx => hI x (hsη₀ x (hsub x hx)))
      (fun i hi => hda i hi r hr) (fun i hi => hda i hi (R r) (hRs' r hr))
      (hRd r (hsη r (hsub r hr))) (fun w hw => hAd w (by omega) r (hsη r (hsub r hr)))
      (fun w hw => hBd w (by omega) r (hsη r (hsub r hr)))

end Jet

/-- **`Cᴺ` up to `0` from interior derivatives with polynomial decay.** If the iterated
derivatives of `φ` exist on `(0, η)` up to order `N`, the top one is continuous, and
`|φ⁽ⁱ⁾ r| ≤ M r^(N+1−i)`, then `φ` (with `φ 0 = 0`) is `Cᴺ` on `[0, η)` with zero `N`-jet. -/
@[tmio T, powerlib_foundation] theorem contDiffOn_of_levels {φ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (N : ℕ) (hφ0 : φ 0 = 0)
    (ha : ∀ i < N, ∀ r ∈ Ioo 0 η,
      HasDerivAt (iteratedDeriv i φ) (iteratedDeriv (i + 1) φ r) r)
    (hb : ContinuousOn (iteratedDeriv N φ) (Ioo 0 η))
    (hdec : ∀ i ≤ N, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η, |iteratedDeriv i φ r| ≤ M * r ^ (N + 1 - i)) :
    ContDiffOn ℝ N φ (Ico 0 η) ∧ ∀ i ≤ N, iteratedDerivWithin i φ (Ici 0) 0 = 0 := by
  set d' : ℕ → ℝ → ℝ := fun j r => if r = 0 then 0 else iteratedDeriv j φ r with hd'
  have h0 : d' 0 = φ := by
    funext r
    by_cases h : r = 0
    · simp [hd', h, hφ0]
    · simp [hd', h]
  have hne : ∀ j, ∀ r : ℝ, r ≠ 0 → d' j r = iteratedDeriv j φ r := fun j r hr => by
    simp [hd', hr]
  obtain ⟨hcd, hjet⟩ := contDiffOn_Ico_of_tendsto hη d' N
    (fun j hj r hr => by
      rw [hne (j + 1) r hr.1.ne']
      refine (ha j hj r hr).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr.1] with x hx using hne j x (ne_of_gt hx))
    (hb.congr fun r hr => hne N r hr.1.ne')
    (fun j hj => by
      obtain ⟨M, -, h⟩ := hdec j hj
      have hlim : Tendsto (fun r : ℝ => M * r ^ (N + 1 - j)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => M * r ^ (N + 1 - j)) (𝓝 0) (𝓝 (M * 0 ^ (N + 1 - j))) :=
          ((continuous_pow _).const_mul M).tendsto 0
        rw [zero_pow (by omega), mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [Ioo_mem_nhdsGT hη] with r hr
      rw [Real.norm_eq_abs, hne j r hr.1.ne']
      exact h r hr)
    (fun j _ => by simp [hd'])
  rw [h0] at hcd hjet
  exact ⟨hcd, hjet⟩

set_option maxHeartbeats 4000000 in
/-- **The invariant graph is `Cᴺ` up to the fixed point.** Let `N ≥ 2`, `α`, `β` of class
`Cᴺ⁺¹` with `α (0,0) < 0 < ∂ᵤβ (0,0)` and `β (·, 0)` vanishing to order `N` at `0`, and let `φ` be
continuous on `[0, r₁)`, `φ 0 = 0`, with `φ (r + r³ α (r, φ r)) = φ r + r² β (r, φ r)` on
`(0, r₁)`. Then `φ` is `Cᴺ` on some `[0, η)`, `η ≤ r₁`, with zero `N`-jet within `[0, ∞)` at
`0`. -/
@[tmio T, powerlib_foundation] theorem parabolic_graph_contDiff_normalized (N : ℕ)
    (hN : 2 ≤ N) {α β : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {r₁ : ℝ} (hα : ContDiff ℝ (N + 1) α)
    (hβ : ContDiff ℝ (N + 1) β) (ha : α (0, 0) < 0) (hb : 0 < deriv (fun u => β (0, u)) 0)
    (hβ0 : ∀ i ≤ N, iteratedDeriv i (fun r => β (r, 0)) 0 = 0)
    (hr₁ : 0 < r₁) (hφc : ContinuousOn φ (Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Ioo 0 r₁, φ (r + r ^ 3 * α (r, φ r)) = φ r + r ^ 2 * β (r, φ r)) :
    ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ N φ (Ico 0 η) ∧
      ∀ i ≤ N, iteratedDerivWithin i φ (Ici 0) 0 = 0 := by
  have hαN : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) α := by exact_mod_cast hα
  have hβN : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) β := by exact_mod_cast hβ
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hα3 : ContDiff ℝ 3 α := by exact_mod_cast hαN.of_le h3
  have hβ3 : ContDiff ℝ 3 β := by exact_mod_cast hβN.of_le h3
  have hβd : Differentiable ℝ β := hβ3.differentiable (by norm_num)
  have hβ02 : ∀ i ≤ 2, iteratedDeriv i (fun r => β (r, 0)) 0 = 0 := fun i hi => hβ0 i (by omega)
  obtain ⟨η₀, hη₀, hη₀r₁, hC2, -, -⟩ :=
    parabolic_graph_contDiff_two_normalized hα3 hβ3 ha hb hβ02 hr₁ hφc hφ0 hinv
  obtain ⟨a, b, δ₀, A, ha0, hb0, hδ₀, hδ₀1, hA1, hbox⟩ := normalized_box hα3 hβ3 ha hb hβ02
  -- the derivatives `d i = φ⁽ⁱ⁾`
  set d : ℕ → ℝ → ℝ := fun i => iteratedDeriv i φ with hd
  have hd0 : d 0 = φ := iteratedDeriv_zero
  have hdsucc : ∀ i, d (i + 1) = deriv (d i) := fun i => iteratedDeriv_succ
  have hC2o : ContDiffOn ℝ 2 φ (Ioo 0 η₀) := hC2.mono Ioo_subset_Ico_self
  have hdiff : ∀ i < 2, ∀ r ∈ Ioo 0 η₀, HasDerivAt (d i) (d (i + 1) r) r := by
    intro i hi r hr
    have h1 := hC2o.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi)
      (uniqueDiffOn_Ioo 0 η₀)
    have h2 : DifferentiableAt ℝ (d i) r := by
      refine ((h1 r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
    rw [hdsucc i]
    exact h2.hasDerivAt
  have hd2c : ContinuousOn (d 2) (Ioo 0 η₀) :=
    (hC2o.continuousOn_iteratedDerivWithin (m := 2) (by norm_num)
      (uniqueDiffOn_Ioo 0 η₀)).congr
      (fun x hx => (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)
  have hφd : ∀ r ∈ Ioo 0 η₀, HasDerivAt φ (d 1 r) r := fun r hr => by
    have := hdiff 0 (by norm_num) r hr
    rwa [hd0] at this
  -- bounds of `φ'`, `φ''` near `0`
  have hbd : ∀ i ≤ 2, ∃ C, ∀ r ∈ Ioo 0 (η₀ / 2), |d i r| ≤ C := by
    intro i hi
    have hcont := hC2.continuousOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi)
      (uniqueDiffOn_Ico 0 η₀)
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc 0 (η₀ / 2))).exists_bound_of_continuousOn
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    refine ⟨C, fun r hr => ?_⟩
    have hrI : r ∈ Ico 0 η₀ := ⟨hr.1.le, by linarith [hr.2]⟩
    have hca : ContDiffAt ℝ i φ r :=
      (hC2.contDiffAt (Ico_mem_nhds hr.1 (by linarith [hr.2]))).of_le (by exact_mod_cast hi)
    have := hC r ⟨hr.1.le, hr.2.le⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 η₀) hca hrI,
      Real.norm_eq_abs] at this
    exact this
  obtain ⟨C₁, hC₁⟩ := hbd 1 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := hbd 2 (by norm_num)
  set B₁ := 1 + |C₁| + |C₂| with hB₁
  have hB₁1 : 1 ≤ B₁ := by have := abs_nonneg C₁; have := abs_nonneg C₂; linarith
  have hd1b : ∀ r ∈ Ioo 0 (η₀ / 2), |d 1 r| ≤ B₁ := fun r hr => by
    have := hC₁ r hr; have := le_abs_self C₁; have := abs_nonneg C₂; linarith
  have hd2b : ∀ r ∈ Ioo 0 (η₀ / 2), |d 2 r| ≤ B₁ := fun r hr => by
    have := hC₂ r hr; have := le_abs_self C₂; have := abs_nonneg C₁; linarith
  -- continuity of `φ` at `0`
  obtain ⟨t₀, ht₀, hφδ⟩ : ∃ t₀ > 0, ∀ r ∈ Ico 0 r₁, r < t₀ → |φ r| < δ₀ := by
    have := hφc 0 ⟨le_rfl, hr₁⟩
    rw [Metric.continuousWithinAt_iff] at this
    obtain ⟨t, ht, h⟩ := this δ₀ hδ₀
    refine ⟨t, ht, fun r hr hrt => ?_⟩
    have := h hr (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hrt)
    rwa [Real.dist_eq, hφ0, sub_zero] at this
  -- the radius
  set W := A * (1 + B₁) with hW
  have hW0 : 0 < W := by positivity
  have hAW : A ≤ W := by nlinarith
  have hWAB : W = A + A * B₁ := by rw [hW]; ring
  set η₁ := min (min (min δ₀ (η₀ / 2)) (min t₀ 1))
    (min (min (a / W) (b / (2 * W))) (1 / (32 * W))) with hη₁
  have hη₁0 : 0 < η₁ := lt_min (lt_min (lt_min hδ₀ (by positivity)) (lt_min ht₀ one_pos))
    (lt_min (lt_min (div_pos ha0 hW0) (div_pos hb0 (by positivity))) (by positivity))
  have hη₁δ : η₁ ≤ δ₀ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη₁η₀ : η₁ ≤ η₀ / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη₁t : η₁ ≤ t₀ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη₁1 : η₁ ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hWa : W * η₁ ≤ a := by
    have : η₁ ≤ a / W :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    rwa [le_div_iff₀ hW0, mul_comm] at this
  have hWb : 2 * W * η₁ ≤ b := by
    have : η₁ ≤ b / (2 * W) :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hW32 : 32 * W * η₁ ≤ 1 := by
    have : η₁ ≤ 1 / (32 * W) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hI : ∀ r ∈ Ioo 0 η₁, 0 < r ∧ r ≤ 1 ∧ |r| ≤ δ₀ ∧ r ∈ Ioo 0 r₁ ∧ |φ r| ≤ δ₀ ∧
      r ∈ Ioo 0 (η₀ / 2) ∧ W * r ≤ a ∧ 2 * W * r ≤ b ∧ 32 * W * r ≤ 1 := by
    intro r hr
    have hr0 := hr.1
    have hrη := hr.2
    have hrr₁ : r < r₁ := by linarith
    refine ⟨hr0, by linarith, by rw [abs_of_pos hr0]; linarith, ⟨hr0, hrr₁⟩,
      (hφδ r ⟨hr0.le, hrr₁⟩ (by linarith)).le, ⟨hr0, by linarith⟩, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  have hI0 : ∀ r ∈ Ioo 0 η₁, r ∈ Ioo 0 η₀ := fun r hr =>
    ⟨hr.1, by linarith [(hI r hr).2.2.2.2.2.1.2]⟩
  have hKη : A * η₁ ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hAW (sq_nonneg η₁),
      mul_le_mul_of_nonneg_left hη₁1 (mul_nonneg hW0.le hη₁0.le)]
  -- the base map
  set R : ℝ → ℝ := fun r => r + r ^ 3 * α (r, φ r) with hR
  have hRb : ∀ r ∈ Ioo 0 η₁, R r ∈ Ioo 0 η₁ ∧ R r ≤ r ∧ r - A * r ^ 3 ≤ R r := by
    intro r hr
    obtain ⟨hr0, hr1, hrδ, -, hφr, -, -, -, hW32r⟩ := hI r hr
    obtain ⟨hαa, -, hαA, -⟩ := hbox r (φ r) hrδ hφr
    rw [abs_le] at hαA
    have e1 : A * r ^ 2 ≤ W * r ^ 2 := mul_le_mul_of_nonneg_right hAW (sq_nonneg r)
    have e2 : W * r ^ 2 ≤ W * r := mul_le_mul_of_nonneg_left (by nlinarith) hW0.le
    have hAr2 : A * r ^ 2 ≤ 1 / 32 := by linarith
    have hr3 : 0 < r ^ 3 := by positivity
    have h1 : r ^ 3 * α (r, φ r) ≤ 0 := by nlinarith
    have h2 : -(A * r ^ 3) ≤ r ^ 3 * α (r, φ r) := by nlinarith
    have h3 : A * r ^ 3 ≤ r / 32 := by nlinarith
    have hs : R r = r + r ^ 3 * α (r, φ r) := rfl
    refine ⟨⟨by rw [hs]; linarith, by rw [hs]; linarith [hr.2]⟩, by rw [hs]; linarith,
      by rw [hs]; linarith⟩
  -- decay of `φ`
  obtain ⟨M₀, hM₀, hβb⟩ := pure_word_bound hβN hβ0 δ₀ 0 (Nat.zero_le _)
  have hβ0b : ∀ r ∈ Ioo 0 η₁, |β (r, 0)| ≤ M₀ * r ^ (N + 1) := by
    intro r hr
    have := hβb r 0 (hI r hr).1.le (by linarith [hr.2]) (by simp [hδ₀.le])
    simpa [pw] using this
  have hφdec : ∀ r ∈ Ioo 0 η₁, |φ r| ≤ M₀ / b * r ^ (N + 1) := by
    refine decay_of_growth (h := φ) (R := R) (K := A) (B := δ₀) (N + 1) hb0 (by linarith) hKη
      hM₀ (fun r hr => (hRb r hr).1) (fun r hr => (hRb r hr).2.1) (fun r hr => (hRb r hr).2.2)
      (fun r hr => (hI r hr).2.2.2.2.1) (fun r hr => ?_)
    obtain ⟨hr0, hr1, hrδ, hrr₁, hφr, -⟩ := hI r hr
    have hg := growth_of_deriv_ge (f := fun u => u + r ^ 2 * β (r, u))
      (f' := fun u => 1 + r ^ 2 * pv β (r, u)) (δ := δ₀) (C := 1 + b * r ^ 2)
      (fun v _ => ((hasDerivAt_id' v).add ((hasDerivAt_pv (hβd _)).const_mul (r ^ 2))))
      (fun v hv => by
        show 1 + b * r ^ 2 ≤ 1 + r ^ 2 * pv β (r, v)
        have := mul_le_mul_of_nonneg_left (hbox r v hrδ hv).2.1 (sq_nonneg r)
        linarith) hφr
    have hR' : φ (R r) = φ r + r ^ 2 * β (r, φ r) := hinv r hrr₁
    simp only [zero_add] at hg
    rw [← hR'] at hg
    have t1 := abs_sub (φ (R r)) (r ^ 2 * β (r, 0))
    have t2 : |r ^ 2 * β (r, 0)| ≤ M₀ * r ^ (N + 1 + 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r ^ 2 * |β (r, 0)| ≤ r ^ 2 * (M₀ * r ^ (N + 1)) :=
            mul_le_mul_of_nonneg_left (hβ0b r hr) (sq_nonneg r)
        _ = M₀ * r ^ (N + 1 + 2) := by ring
    linarith
  -- the chart words along the graph
  set PA : List Bool → ℝ → ℝ := fun w r => pw α w (r, φ r) with hPA
  set PB : List Bool → ℝ → ℝ := fun w r => pw β w (r, φ r) with hPB
  have hφc1 : ContinuousOn φ (Ioo 0 η₁) := hφc.mono fun r hr => ⟨hr.1.le, (hI r hr).2.2.2.1.2⟩
  have hPAd : ∀ w : List Bool, w.length + 1 ≤ N → ∀ r ∈ Ioo 0 η₁,
      HasDerivAt (PA w) (PA (true :: w) r + PA (false :: w) r * d 1 r) r :=
    fun w hw r hr => hasDerivAt_pw_graph hαN (by omega) (hφd r (hI0 r hr))
  have hPBd : ∀ w : List Bool, w.length + 1 ≤ N → ∀ r ∈ Ioo 0 η₁,
      HasDerivAt (PB w) (PB (true :: w) r + PB (false :: w) r * d 1 r) r :=
    fun w hw r hr => hasDerivAt_pw_graph hβN (by omega) (hφd r (hI0 r hr))
  have hPAc : ∀ w : List Bool, w.length ≤ N → ContinuousOn (PA w) (Ioo 0 η₁) := fun w hw =>
    (continuous_pw hαN (by omega)).comp_continuousOn (continuousOn_id.prodMk hφc1)
  have hPBc : ∀ w : List Bool, w.length ≤ N → ContinuousOn (PB w) (Ioo 0 η₁) := fun w hw =>
    (continuous_pw hβN (by omega)).comp_continuousOn (continuousOn_id.prodMk hφc1)
  have hPAb : ∀ w : List Bool, w.length ≤ N → ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η₁, |PA w r| ≤ M := by
    intro w hw
    obtain ⟨M, hM, h⟩ := pw_bound_box hαN (w := w) (by omega) δ₀
    exact ⟨M, hM, fun r hr => h r (φ r) (hI r hr).2.2.1 (hI r hr).2.2.2.2.1⟩
  have hPBb : ∀ w : List Bool, w.length ≤ N →
      ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η₁, |PB w r| ≤ M * r ^ wb N w := by
    intro w hw
    by_cases hall : w.all id = true
    · have hrep : w = List.replicate w.length true :=
        List.eq_replicate_iff.2 ⟨rfl, fun x hx => by simpa using List.all_eq_true.1 hall x hx⟩
      obtain ⟨M, hM, h⟩ := pure_word_bound hβN hβ0 δ₀ w.length hw
      have hwb : wb N w = N + 1 - w.length := ite_eq_left_iff.2 fun h => absurd hall h
      refine ⟨M * (1 + M₀ / b), by positivity, fun r hr => ?_⟩
      obtain ⟨hr0, hr1, hrδ, -, hφr, -⟩ := hI r hr
      rw [hwb]
      have hpw : PB w r = pw β (List.replicate w.length true) (r, φ r) :=
        congrArg (fun w' => pw β w' (r, φ r)) hrep
      rw [hpw]
      have h1 := h r (φ r) hr0.le (le_trans (le_abs_self r) hrδ) hφr
      have h2 : |φ r| ≤ M₀ / b * r ^ (N + 1 - w.length) :=
        le_trans (hφdec r hr) (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0.le hr1 (by omega)) (by positivity))
      calc _ ≤ M * (r ^ (N + 1 - w.length) + |φ r|) := h1
        _ ≤ M * (r ^ (N + 1 - w.length) + M₀ / b * r ^ (N + 1 - w.length)) := by gcongr
        _ = M * (1 + M₀ / b) * r ^ (N + 1 - w.length) := by ring
    · have hwb : wb N w = 0 := ite_eq_right_iff.2 fun h => absurd h hall
      obtain ⟨M, hM, h⟩ := pw_bound_box hβN (w := w) (by omega) δ₀
      refine ⟨M, hM, fun r hr => ?_⟩
      rw [hwb, pow_zero, mul_one]
      exact h r (φ r) (hI r hr).2.2.1 (hI r hr).2.2.2.2.1
  -- `R'` and `Q`
  have hRd : ∀ r ∈ Ioo 0 η₁, HasDerivAt R (eval d R PA PB exprRp r) r := by
    intro r hr
    have h1 := hPAd [] (by simp only [List.length_nil]; omega) r hr
    have := (hasDerivAt_id' r).add ((hasDerivAt_pow 3 r).mul h1)
    rw [eval_exprRp]
    exact this.congr_deriv (by push_cast; ring)
  have hRpb : ∀ r ∈ Ioo 0 η₁, 1 / 2 ≤ eval d R PA PB exprRp r ∧ eval d R PA PB exprRp r ≤ 1 ∧
      1 - 4 * W * r ^ 2 ≤ eval d R PA PB exprRp r := by
    intro r hr
    obtain ⟨hr0, hr1, hrδ, -, hφr, hrη, hWr, -, hW32r⟩ := hI r hr
    obtain ⟨hαa, -, hαA, hprα, hpvα, -⟩ := hbox r (φ r) hrδ hφr
    have hd1 := hd1b r hrη
    rw [eval_exprRp]
    have e0 : PA [] r = α (r, φ r) := rfl
    have e1 : PA [true] r = pr α (r, φ r) := rfl
    have e2 : PA [false] r = pv α (r, φ r) := rfl
    rw [e0, e1, e2]
    have hX : |pr α (r, φ r) + pv α (r, φ r) * d 1 r| ≤ W := by
      have t1 := abs_add_le (pr α (r, φ r)) (pv α (r, φ r) * d 1 r)
      rw [abs_mul] at t1
      have t2 : |pv α (r, φ r)| * |d 1 r| ≤ A * B₁ :=
        mul_le_mul hpvα hd1 (abs_nonneg _) (by linarith)
      linarith
    rw [abs_le] at hX hαA
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have k1 := mul_le_mul_of_nonneg_left hX.2 hr3
    have k2 := mul_le_mul_of_nonneg_left hX.1 hr3
    have k3 : 3 * r ^ 2 * α (r, φ r) ≤ 3 * r ^ 2 * (-a) :=
      mul_le_mul_of_nonneg_left hαa (by positivity)
    have k4 : 3 * r ^ 2 * (-A) ≤ 3 * r ^ 2 * α (r, φ r) :=
      mul_le_mul_of_nonneg_left hαA.1 (by positivity)
    have k5 : r ^ 3 * W ≤ a * r ^ 2 := by
      have : r ^ 3 * W = (W * r) * r ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hWr (sq_nonneg r)
    have k6 : r ^ 3 * W ≤ W * r ^ 2 := by
      have : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
      nlinarith
    have k7 : 4 * W * r ^ 2 ≤ 1 / 8 := by
      have : r ^ 2 ≤ r := by nlinarith
      nlinarith
    have k8 : 3 * r ^ 2 * A ≤ 3 * W * r ^ 2 := by nlinarith [sq_nonneg r]
    have ha2 : 0 ≤ a * r ^ 2 := by positivity
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hQb : ∀ r ∈ Ioo 0 η₁, 1 + b / 2 * r ^ 2 ≤ eval d R PA PB exprQ r ∧
      eval d R PA PB exprQ r ≤ 3 / 2 := by
    intro r hr
    obtain ⟨hr0, hr1, hrδ, -, hφr, hrη, -, hWbr, hW32r⟩ := hI r hr
    obtain ⟨-, hpvβ, -, -, hpvα, -, -, -, -, hpvβA, -⟩ := hbox r (φ r) hrδ hφr
    have hRη := (hI (R r) (hRb r hr).1).2.2.2.2.2.1
    have hd1R := hd1b (R r) hRη
    rw [eval_exprQ]
    have e1 : PB [false] r = pv β (r, φ r) := rfl
    have e2 : PA [false] r = pv α (r, φ r) := rfl
    rw [e1, e2]
    have hY : |d 1 (R r) * (r ^ 3 * pv α (r, φ r))| ≤ W * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 3)]
      have t1 : |d 1 (R r)| * (r ^ 3 * |pv α (r, φ r)|) ≤ B₁ * (r ^ 3 * A) :=
        mul_le_mul hd1R (mul_le_mul_of_nonneg_left hpvα (by positivity)) (by positivity)
          (by linarith)
      have t2 : B₁ * (r ^ 3 * A) ≤ W * r ^ 3 := by
        rw [hWAB]
        have : 0 ≤ A * r ^ 3 := by positivity
        nlinarith
      linarith
    rw [abs_le] at hY hpvβA
    have k1 : W * r ^ 3 ≤ b / 2 * r ^ 2 := by
      have : W * r ^ 3 = (2 * W * r) * r ^ 2 / 2 := by ring
      rw [this]; nlinarith [sq_nonneg r]
    have k2 : W * r ^ 3 ≤ W * r ^ 2 := by
      have : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
      nlinarith
    have k3 : r ^ 2 * b ≤ r ^ 2 * pv β (r, φ r) := mul_le_mul_of_nonneg_left hpvβ (sq_nonneg r)
    have k4 : r ^ 2 * pv β (r, φ r) ≤ r ^ 2 * A :=
      mul_le_mul_of_nonneg_left hpvβA.2 (sq_nonneg r)
    have k5 : W * r ^ 2 ≤ 1 / 32 := by
      have : r ^ 2 ≤ r := by nlinarith
      nlinarith
    have k6 : r ^ 2 * A ≤ W * r ^ 2 := by nlinarith [sq_nonneg r]
    refine ⟨by nlinarith, by nlinarith⟩
  -- the first relation and the decay of `φ'`
  have hI1 : ∀ r ∈ Ioo 0 η₁, d 1 (R r) * eval d R PA PB exprRp r ^ 1 =
      eval d R PA PB exprQ r * d 1 r + eval d R PA PB (exprH 1) r := fun r hr =>
    identity_one isOpen_Ioo hr
      (fun x hx => by rw [hd0]; exact hinv x (hI x hx).2.2.2.1)
      (by rw [hd0]; exact hφd r (hI0 r hr))
      (by rw [hd0]; exact hφd (R r) (hI0 _ (hRb r hr).1)) (hRd r hr)
      (hPBd [] (by simp only [List.length_nil]; omega) r hr)
  obtain ⟨Mb0, hMb0, hb0b⟩ := hPBb [] (by simp only [List.length_nil]; omega)
  obtain ⟨Mb1, hMb1, hb1b⟩ := hPBb [true] (by simp only [List.length_cons, List.length_nil]; omega)
  have hwb0 : wb N [] = N + 1 := by simp [wb]
  have hwb1 : wb N [true] = N := by simp [wb]
  rw [hwb0] at hb0b
  rw [hwb1] at hb1b
  have hd1dec : ∀ r ∈ Ioo 0 η₁, |d 1 r| ≤ (2 * Mb0 + Mb1) / b * r ^ N := by
    refine decay_of_growth (h := d 1) (R := R) (K := A) (B := B₁) N hb0 (by linarith) hKη
      (by positivity) (fun r hr => (hRb r hr).1) (fun r hr => (hRb r hr).2.1)
      (fun r hr => (hRb r hr).2.2) (fun r hr => hd1b r (hI r hr).2.2.2.2.2.1) (fun r hr => ?_)
    obtain ⟨hr0, hr1, hrδ, -, hφr, -⟩ := hI r hr
    have hrel := hI1 r hr
    have hH1 : exprH 1 = exprH1 := rfl
    rw [eval_exprQ, hH1, eval_exprH1, pow_one] at hrel
    obtain ⟨-, hRp2, hRp3⟩ := hRpb r hr
    have hRp0 : 0 ≤ eval d R PA PB exprRp r := by
      have := (hRpb r hr).1; linarith
    have hpvβ : b ≤ PB [false] r := (hbox r (φ r) hrδ hφr).2.1
    have hrel' : (1 + r ^ 2 * PB [false] r) * d 1 r =
        d 1 (R r) * eval d R PA PB exprRp r - (2 * r * PB [] r + r ^ 2 * PB [true] r) := by
      linear_combination -hrel
    have hF : |2 * r * PB [] r + r ^ 2 * PB [true] r| ≤ (2 * Mb0 + Mb1) * r ^ (N + 2) := by
      have t1 := abs_add_le (2 * r * PB [] r) (r ^ 2 * PB [true] r)
      have t2 : |2 * r * PB [] r| ≤ 2 * r * (Mb0 * r ^ (N + 1)) := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * r)]
        exact mul_le_mul_of_nonneg_left (hb0b r hr) (by positivity)
      have t3 : |r ^ 2 * PB [true] r| ≤ r ^ 2 * (Mb1 * r ^ N) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_mul_of_nonneg_left (hb1b r hr) (sq_nonneg r)
      have e : 2 * r * (Mb0 * r ^ (N + 1)) + r ^ 2 * (Mb1 * r ^ N) =
          (2 * Mb0 + Mb1) * r ^ (N + 2) := by ring
      linarith
    have hlhs : |d 1 (R r) * eval d R PA PB exprRp r| ≤ |d 1 (R r)| := by
      rw [abs_mul, abs_of_nonneg hRp0]
      exact mul_le_of_le_one_right (abs_nonneg _) hRp2
    have hpos : 0 < 1 + r ^ 2 * PB [false] r := by
      have := mul_le_mul_of_nonneg_left hpvβ (sq_nonneg r); nlinarith [sq_nonneg r]
    have h1 : (1 + r ^ 2 * PB [false] r) * |d 1 r| ≤
        |d 1 (R r)| + (2 * Mb0 + Mb1) * r ^ (N + 2) := by
      rw [← abs_of_pos hpos, ← abs_mul, hrel']
      have := abs_sub (d 1 (R r) * eval d R PA PB exprRp r)
        (2 * r * PB [] r + r ^ 2 * PB [true] r)
      linarith
    have h2 : (1 + b * r ^ 2) * |d 1 r| ≤ (1 + r ^ 2 * PB [false] r) * |d 1 r| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hpvβ (sq_nonneg r); linarith
    linarith
  -- the second relation and the decay of `φ''`
  have hI2 : ∀ r ∈ Ioo 0 η₁, d 2 (R r) * eval d R PA PB exprRp r ^ 2 =
      eval d R PA PB exprQ r * d 2 r + eval d R PA PB (exprH 2) r := fun r hr =>
    identity_step (ℓ := 1) le_rfl isOpen_Ioo hr hI1
      (fun i hi => hdiff i (by omega) r (hI0 r hr))
      (fun i hi => hdiff i (by omega) (R r) (hI0 _ (hRb r hr).1)) (hRd r hr)
      (fun w hw => hPAd w (by omega) r hr) (fun w hw => hPBd w (by omega) r hr)
  have hdd01 : ∀ i ≤ 1, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η₁,
      |d i r| ≤ M * r ^ (N + 1 - i) ∧ |d i (R r)| ≤ M * r ^ (N + 1 - i) := by
    have hpw : ∀ r ∈ Ioo 0 η₁, ∀ k : ℕ, (R r) ^ k ≤ r ^ k := fun r hr k =>
      pow_le_pow_left₀ (hRb r hr).1.1.le (hRb r hr).2.1 k
    intro i hi
    interval_cases i
    · refine ⟨M₀ / b, by positivity, fun r hr => ?_⟩
      rw [Nat.sub_zero, hd0]
      exact ⟨hφdec r hr, le_trans (hφdec (R r) (hRb r hr).1)
        (mul_le_mul_of_nonneg_left (hpw r hr _) (by positivity))⟩
    · refine ⟨(2 * Mb0 + Mb1) / b, by positivity, fun r hr => ?_⟩
      rw [show N + 1 - 1 = N by omega]
      exact ⟨hd1dec r hr, le_trans (hd1dec (R r) (hRb r hr).1)
        (mul_le_mul_of_nonneg_left (hpw r hr _) (by positivity))⟩
  obtain ⟨hdH2, -, hoH2, hwH2⟩ := exprH_props N 2 (by norm_num)
  have hoH2'' := hoH2 le_rfl
  have hs1 : ∀ r ∈ Ioo 0 η₁, 0 < r ∧ r ≤ 1 := fun r hr => ⟨hr.1, (hI r hr).2.1⟩
  obtain ⟨MH2, hMH2, hH2⟩ := bound_eval N hs1 (exprH 2)
    (fun i hi => hdd01 i (by omega))
    (fun w hw => hPAb w (by omega)) (fun w hw => hPBb w (by omega))
  have hd2dec : ∀ r ∈ Ioo 0 η₁, |d 2 r| ≤ 4 * MH2 / (b / 2) * r ^ (N - 1) := by
    refine affine_decay (R := R)
      (A := fun r => eval d R PA PB exprQ r / eval d R PA PB exprRp r ^ 2)
      (B := fun r => eval d R PA PB (exprH 2) r / eval d R PA PB exprRp r ^ 2) (q := d 2)
      (Q := B₁) (N - 1) (by positivity) (by linarith) hKη (by positivity)
      (fun r hr => (hRb r hr).1) (fun r hr => (hRb r hr).2.1) (fun r hr => (hRb r hr).2.2)
      (fun r hr => ?_) (fun r hr => ?_) (fun r hr => hd2b r (hI r hr).2.2.2.2.2.1)
      (fun r hr => ?_)
    · obtain ⟨h1, h2, -⟩ := hRpb r hr
      obtain ⟨q1, -⟩ := hQb r hr
      show 1 + b / 2 * r ^ 2 ≤ eval d R PA PB exprQ r / eval d R PA PB exprRp r ^ 2
      have hP : 0 < eval d R PA PB exprRp r ^ 2 := by positivity
      have hP1 : eval d R PA PB exprRp r ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h2
      have hQ0 : 0 < eval d R PA PB exprQ r := lt_of_lt_of_le (by positivity) q1
      rw [le_div_iff₀ hP]
      nlinarith
    · obtain ⟨h1, -, -⟩ := hRpb r hr
      show |eval d R PA PB (exprH 2) r / eval d R PA PB exprRp r ^ 2| ≤
        4 * MH2 * r ^ (N - 1 + 2)
      have hP : 1 / 4 ≤ eval d R PA PB exprRp r ^ 2 := by nlinarith
      rw [show N - 1 + 2 = N + 1 by omega, abs_div,
        abs_of_pos (by linarith : (0:ℝ) < eval d R PA PB exprRp r ^ 2),
        div_le_iff₀ (by linarith)]
      have := hH2 r hr
      have hw : r ^ wt N (exprH 2) ≤ r ^ (N + 1) :=
        pow_le_pow_of_le_one hr.1.le (hs1 r hr).2 (by omega)
      have : |eval d R PA PB (exprH 2) r| ≤ MH2 * r ^ (N + 1) :=
        le_trans this (mul_le_mul_of_nonneg_left hw hMH2)
      nlinarith [mul_nonneg hMH2 (pow_nonneg hr.1.le (N + 1))]
    · have h := hI2 r hr
      have hP : eval d R PA PB exprRp r ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ne_of_gt (by linarith [(hRpb r hr).1]))
      show d 2 (R r) = eval d R PA PB (exprH 2) r / eval d R PA PB exprRp r ^ 2 +
        eval d R PA PB exprQ r / eval d R PA PB exprRp r ^ 2 * d 2 r
      rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hP]
      linarith
  -- level `2`
  have hP2 : ∃ η, 0 < η ∧ η ≤ η₁ ∧ (∀ i < 2, ∀ r ∈ Ioo 0 η, HasDerivAt (d i) (d (i + 1) r) r) ∧
      ContinuousOn (d 2) (Ioo 0 η) ∧
      (∀ i ≤ 2, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η, |d i r| ≤ M * r ^ (N + 1 - i)) ∧
      ∀ r ∈ Ioo 0 η, d 2 (R r) * eval d R PA PB exprRp r ^ 2 =
        eval d R PA PB exprQ r * d 2 r + eval d R PA PB (exprH 2) r := by
    refine ⟨η₁, hη₁0, le_rfl, fun i hi r hr => hdiff i hi r (hI0 r hr),
      hd2c.mono fun r hr => hI0 r hr, ?_, hI2⟩
    intro i hi
    interval_cases i
    · obtain ⟨M, hM, h⟩ := hdd01 0 (by norm_num)
      exact ⟨M, hM, fun r hr => (h r hr).1⟩
    · obtain ⟨M, hM, h⟩ := hdd01 1 le_rfl
      exact ⟨M, hM, fun r hr => (h r hr).1⟩
    · refine ⟨4 * MH2 / (b / 2), by positivity, fun r hr => ?_⟩
      rw [show N + 1 - 2 = N - 1 by omega]
      exact hd2dec r hr
  -- the induction on the level
  have key : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ N → ∃ η, 0 < η ∧ η ≤ η₁ ∧
      (∀ i < ℓ, ∀ r ∈ Ioo 0 η, HasDerivAt (d i) (d (i + 1) r) r) ∧
      ContinuousOn (d ℓ) (Ioo 0 η) ∧
      (∀ i ≤ ℓ, ∃ M, 0 ≤ M ∧ ∀ r ∈ Ioo 0 η, |d i r| ≤ M * r ^ (N + 1 - i)) ∧
      ∀ r ∈ Ioo 0 η, d ℓ (R r) * eval d R PA PB exprRp r ^ ℓ =
        eval d R PA PB exprQ r * d ℓ r + eval d R PA PB (exprH ℓ) r := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base => intro _; exact hP2
    | succ ℓ hℓ ih =>
      intro hℓN
      obtain ⟨η, hη, hηη₁, ha', hb', hdec', hI'⟩ := ih (by omega)
      obtain ⟨η', hη', hη'η, h1, h2, h3, h4⟩ := level_step (N := N) (ℓ := ℓ) (η := η₁)
        (K := A) (L := 4 * W) (c := b / 2) hℓ hℓN hη₁1 (by linarith) hKη
        (by positivity) (by positivity) hdsucc (fun r hr => (hRb r hr).1)
        (fun r hr => (hRb r hr).2.1) (fun r hr => (hRb r hr).2.2) hRd hRpb hQb hPAd hPBd
        hPAc hPBc hPAb hPBb hη hηη₁ ha' hb' hdec' hI'
      exact ⟨η', hη', le_trans hη'η hηη₁, h1, h2, h3, h4⟩
  obtain ⟨η, hη, hηη₁, ha', hb', hdec', -⟩ := key N hN le_rfl
  obtain ⟨hcd, hjet⟩ := contDiffOn_of_levels hη N hφ0 ha' hb' hdec'
  exact ⟨η, hη, by linarith, hcd, hjet⟩

/-- **The `C^∞` version.** For `C^∞` data with `β (·, 0)` flat at `0`, the invariant graph is
`Cᵏ` on some `[0, η_k)` for every `k`, has zero jet at `0`, and is `C^∞` within `[0, ∞)` at
`0`. -/
@[tmio T, powerlib_foundation] theorem parabolic_graph_smooth_normalized
    {α β : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {r₁ : ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (ha : α (0, 0) < 0) (hb : 0 < deriv (fun u => β (0, u)) 0)
    (hβ0 : ∀ i, iteratedDeriv i (fun r => β (r, 0)) 0 = 0)
    (hr₁ : 0 < r₁) (hφc : ContinuousOn φ (Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Ioo 0 r₁, φ (r + r ^ 3 * α (r, φ r)) = φ r + r ^ 2 * β (r, φ r)) :
    (∀ k : ℕ, ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ k φ (Ico 0 η)) ∧
      (∀ i : ℕ, iteratedDerivWithin i φ (Ici 0) 0 = 0) ∧ ContDiffWithinAt ℝ ∞ φ (Ici 0) 0 := by
  have main : ∀ k : ℕ, ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ (k + 2 : ℕ) φ (Ico 0 η) ∧
      ∀ i ≤ k + 2, iteratedDerivWithin i φ (Ici 0) 0 = 0 := fun k =>
    parabolic_graph_contDiff_normalized (k + 2) (by omega)
      (by exact_mod_cast contDiff_infty.1 hα (k + 2 + 1))
      (by exact_mod_cast contDiff_infty.1 hβ (k + 2 + 1)) ha hb (fun i _ => hβ0 i) hr₁ hφc hφ0
      hinv
  refine ⟨fun k => ?_, fun i => ?_, ?_⟩
  · obtain ⟨η, hη, hηr, hcd, -⟩ := main k
    exact ⟨η, hη, hηr, hcd.of_le (by exact_mod_cast (show k ≤ k + 2 by omega))⟩
  · obtain ⟨η, -, -, -, hjet⟩ := main i
    exact hjet i (by omega)
  · rw [contDiffWithinAt_infty]
    intro n
    obtain ⟨η, hη, -, hcd, -⟩ := main n
    have h1 : ContDiffWithinAt ℝ (n + 2 : ℕ) φ (Ico 0 η) 0 := hcd 0 ⟨le_rfl, hη⟩
    rw [← Ici_inter_Iio] at h1
    exact ((contDiffWithinAt_inter (Iio_mem_nhds hη)).1 h1).of_le
      (by exact_mod_cast (show n ≤ n + 2 by omega))

end powerlib.Map.ParabolicInvariantGraphHigher
