import theorem.Flow.Defs
import theorem.Map.AlgebraicRate
import Mathlib.Analysis.ODE.Gronwall

/-! # From the returns to continuous time: algebraic rates between returns

The rate theorems at a periodic orbit (`theorem/Periodic/NeimarkSackerRateReduction.lean`,
`theorem/Periodic/NeimarkSackerCyclesRate.lean`) are stated for the successive returns
`x(t_k)` of a solution to the section, `k ‖x(t_k) − p‖^m ≍ 1`. This module carries such a rate
to continuous time.

* **Two-sided Grönwall** (`norm_sub_le_exp_of_hasDerivAt`): two solutions of a `K`-Lipschitz
  autonomous field satisfy `e^{−K(b−a)} ‖x(a) − y(a)‖ ≤ ‖x(b) − y(b)‖ ≤ e^{K(b−a)} ‖x(a) − y(a)‖`
  (Mathlib `dist_le_of_trajectories_ODE`, forward and along the reversed field).
* **The rate between returns** (`rate_between_returns`): let `x` and `x_*` be solutions on `ℝ`
  and `t_k` return times with flight times `τ ≤ t_{k+1} − t_k ≤ T` (`τ > 0`). If
  `a ≤ k ‖x(t_k) − x_*(0)‖^m ≤ b` for large `k` (`a > 0`), then the deviation from the
  re-phased orbit, `d(s) = ‖x(s) − x_*(s − t_k)‖` for `s ∈ [t_k, t_{k+1}]`, satisfies
  `A ≤ s d(s)^m ≤ B` for large `k`, with `A = (τ/2) a e^{−m K T} > 0` and
  `B = (|t_0| + 2T) e^{m K T} b` (uniform when `a`, `b` are), and the distance of `x(s)` to the
  orbit `x_*(ℝ)` is at most `d(s)`: the algebraic rate `‖x(t_k) − p‖ ≍ k^{−1/m}` of the returns
  becomes `d(s) ≍ s^{−1/m}` in continuous time, and `dist(x(s), x_*(ℝ)) = O(s^{−1/m})`.
* **Geometric returns** (`geom_between_returns`): if `‖x(t_k) − x_*(0)‖ ≤ C ϑᵏ` (`ϑ < 1`) and
  the flight times are at most `T`, then `d(s)` and `dist(x(s), x_*(ℝ))` are `O(e^{−λ s})`,
  `λ > 0`, between the returns.
* **No uniform threshold** (`tendsto_threshold_between_returns`): if the returns of the starts
  `p + e` of a map `P` continuous at its fixed point `p` come at times `t_k(e)` with bounded
  flight times, a lower rate `A ≤ s ‖x_e(s) − x_*(s − t_k(e))‖^m` on `[t_k(e), t_{k+1}(e)]` for
  `k ≥ κ(e)` forces `κ(e) → ∞` and `t_{κ(e)}(e) → ∞` as `e → 0`, and no `K₀` serves every start
  of a punctured ball (`Map.AlgebraicRate.tendsto_threshold_of_lower_rate` at the returns).

Scope.
* A globally Lipschitz autonomous field on a normed space and solutions on all of `ℝ` (as the
  flow of `FlowDerivative.flow`, or the solutions of a cut-off field, `LocalField.localField`).
  The return times and the rate of the returns are hypotheses; the flight times are bounded
  below and above (near a periodic orbit they tend to the period, `PoincareSection`'s
  `exists_poincareMap`: `τ(ξ) → T`).
* The two constants `A`, `B` are not sharp: only the factors `e^{±m K T}` and the ratio of the
  flight-time bounds are lost; the limit `s d(s)^m` itself need not exist (the deviation inside
  one flight is only comparable, not equal, to the deviation at the return).
* The rate of the returns is assumed for the full deviation `‖x(t_k) − x_*(0)‖`; the returns of
  `NeimarkSackerRateReduction.ns_rate_of_jet` give it for the transverse coordinate
  `W(x(t_k) − p)`, which is comparable on the invariant surface. For the flow `nsField` the
  comparison is made on the invariant plane and, off it, through the geometric attraction of
  the returns to the surface (`ns_rate_of_jet`), and the theorem is applied in
  `NeimarkSackerCyclesRate.nsField_rate` (`c < 0`). At the strong resonances the rate of the
  returns is two-sided from the invariant surface of the Poincaré map, and the theorem is applied
  in `StrongResonanceReduction.flow_rate_of_poincareMap` and
  `StrongResonanceReduction.flow_rate_of_surface`.
* Generic; nothing here describes a physical system (foundation).

Source: Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems, and an Introduction
to Chaos*, §17.3 (Grönwall's inequality) and Ch. 10 (Poincaré maps); Mathlib
`dist_le_of_trajectories_ODE`; the open item of `theorem/Periodic/NeimarkSackerRateReduction.lean`
(Scope: "converting it to continuous time (the return times tend to the period) is not done
here"); wave-14 briefs H5c, item 2, and H5f, item 1 (geometric returns).

Results.
* `norm_sub_le_exp_of_hasDerivAt` — the two-sided Grönwall bound.
* **`rate_between_returns`** — the algebraic rate of the returns in continuous time.
* **`geom_between_returns`** — geometric convergence of the returns in continuous time.
* **`tendsto_threshold_between_returns`** — the threshold of a continuous-time lower rate tends
  to infinity as the start tends to the orbit.

Corrections.
None: closes the open item named above.

Family and connection conclusions.
None: static evidence on autonomous ODEs.
-/

noncomputable section

open Set Filter Topology

namespace powerlib.Periodic.ReturnRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-sided Grönwall bound.** Two solutions `x`, `y` of `ż = f(z)`, `f` `K`-Lipschitz, on
`[a, b]` satisfy `‖x(b) − y(b)‖ ≤ e^{K(b−a)} ‖x(a) − y(a)‖` and
`‖x(a) − y(a)‖ ≤ e^{K(b−a)} ‖x(b) − y(b)‖`. -/
@[tmio T, powerlib_foundation] theorem norm_sub_le_exp_of_hasDerivAt {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {x y : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t) :
    ‖x b - y b‖ ≤ Real.exp (K * (b - a)) * ‖x a - y a‖ ∧
      ‖x a - y a‖ ≤ Real.exp (K * (b - a)) * ‖x b - y b‖ := by
  constructor
  · have h := dist_le_of_trajectories_ODE (v := fun _ => f) (K := K) (fun _ => hf)
      (fun t _ => (hx t).continuousAt.continuousWithinAt) (fun t _ => (hx t).hasDerivWithinAt)
      (fun t _ => (hy t).continuousAt.continuousWithinAt) (fun t _ => (hy t).hasDerivWithinAt)
      le_rfl b ⟨hab, le_rfl⟩
    rw [dist_eq_norm, dist_eq_norm] at h
    linarith
  · -- the reversed solutions `s ↦ x(−s)` of `ż = −f(z)` on `[−b, −a]`
    have hneg : ∀ (z : ℝ → E), (∀ t, HasDerivAt z (f (z t)) t) →
        ∀ s, HasDerivAt (fun s => z (-s)) ((-f) (z (-s))) s := fun z hz s => by
      have := (hz (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this
    have h := dist_le_of_trajectories_ODE (v := fun _ => -f) (K := K) (fun _ => hf.neg)
      (a := -b) (b := -a)
      (fun t _ => (hneg x hx t).continuousAt.continuousWithinAt)
      (fun t _ => (hneg x hx t).hasDerivWithinAt)
      (fun t _ => (hneg y hy t).continuousAt.continuousWithinAt)
      (fun t _ => (hneg y hy t).hasDerivWithinAt) le_rfl (-a) ⟨neg_le_neg hab, le_rfl⟩
    simp only [neg_neg, dist_eq_norm] at h
    rw [show -a - -b = b - a by ring] at h
    linarith

/-- Steps `t (k + 1) − t k ≥ c` make `t` grow at least linearly: `t 0 + k c ≤ t k`. -/
@[tmio T, powerlib_foundation] private theorem add_mul_le_of_step {t : ℕ → ℝ} {c : ℝ}
    (h : ∀ k, c ≤ t (k + 1) - t k) (k : ℕ) : t 0 + k * c ≤ t k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; linarith [h k]

/-- Steps `t (k + 1) − t k ≤ c` make `t` grow at most linearly: `t k ≤ t 0 + k c`. -/
@[tmio T, powerlib_foundation] private theorem le_add_mul_of_step {t : ℕ → ℝ} {c : ℝ}
    (h : ∀ k, t (k + 1) - t k ≤ c) (k : ℕ) : t k ≤ t 0 + k * c := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; linarith [h k]

/-- **The algebraic rate of the returns in continuous time.** Let `x`, `x_*` be solutions on `ℝ`
of `ż = f(z)` (`f` `K`-Lipschitz) and `t_k` return times with flight times
`τ ≤ t_{k+1} − t_k ≤ T`, `τ > 0`. If `a ≤ k ‖x(t_k) − x_*(0)‖^m ≤ b` for all large `k`
(`a > 0`), then for all large `k` and `s ∈ [t_k, t_{k+1}]` the deviation
`d(s) = ‖x(s) − x_*(s − t_k)‖` from the orbit re-phased at the last return satisfies
`A ≤ s d(s)^m ≤ B`, and `s · dist(x(s), x_*(ℝ))^m ≤ B`, with the explicit constants
`A = (τ/2) a e^{−m K T}` and `B = (|t_0| + 2T) e^{m K T} b`: they depend only on `a`, `b`, the
flight-time bounds, `t_0`, `K` and `m`, so constants of the returns that are uniform over a set
of starts stay uniform in continuous time (only the threshold in `k` depends on the start). -/
@[tmio T, powerlib_foundation] theorem rate_between_returns {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {x xs : ℝ → E} (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {t : ℕ → ℝ} {τ T : ℝ} (hτ : 0 < τ)
    (hfl : ∀ k, τ ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ T) {m : ℕ} {a b : ℝ} (ha : 0 < a)
    (hrate : ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖x (t k) - xs 0‖ ^ m ∧ (k : ℝ) * ‖x (t k) - xs 0‖ ^ m ≤ b) :
    ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (t k) (t (k + 1)),
      τ / 2 * (a / Real.exp (K * T) ^ m) ≤ s * ‖x s - xs (s - t k)‖ ^ m ∧
      s * ‖x s - xs (s - t k)‖ ^ m ≤ (|t 0| + 2 * T) * (Real.exp (K * T) ^ m * b) ∧
      s * Metric.infDist (x s) (range xs) ^ m ≤ (|t 0| + 2 * T) * (Real.exp (K * T) ^ m * b) := by
  have hT : τ ≤ T := (hfl 0).1.trans (hfl 0).2
  have hT0 : 0 ≤ T := hτ.le.trans hT
  set G := Real.exp (K * T) ^ m with hG
  have hG1 : 1 ≤ G := one_le_pow₀ (Real.one_le_exp (by positivity))
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG1
  -- the return times grow linearly
  have hlow : ∀ k : ℕ, t 0 + k * τ ≤ t k := add_mul_le_of_step fun k => (hfl k).1
  have hup : ∀ k : ℕ, t k ≤ t 0 + k * T := le_add_mul_of_step fun k => (hfl k).2
  have hb0 : 0 ≤ b := by
    obtain ⟨k, hk⟩ := hrate.exists
    exact ha.le.trans (hk.1.trans hk.2)
  set A := τ / 2 * (a / G) with hA
  set B := (|t 0| + 2 * T) * (G * b) with hB
  filter_upwards [hrate, eventually_ge_atTop 1,
    eventually_ge_atTop (⌈2 * |t 0| / τ⌉₊)] with k hk hk1 hk2 s hs
  set e := ‖x (t k) - xs 0‖ with he
  set d := ‖x s - xs (s - t k)‖ with hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- the re-phased orbit is a solution through `x_*(0)` at `t_k`
  have hxs' : ∀ u, HasDerivAt (fun u => xs (u - t k)) (f (xs (u - t k))) u := fun u => by
    have := (hxs (u - t k)).scomp u ((hasDerivAt_id u).sub_const (t k))
    simpa [Function.comp_def] using this
  have hfk : s - t k ≤ T := by linarith [hs.2, (hfl k).2]
  obtain ⟨hd1, hd2⟩ := norm_sub_le_exp_of_hasDerivAt hf hs.1 hx hxs'
  simp only [sub_self] at hd1 hd2
  have hexp : Real.exp (K * (s - t k)) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hfk K.2)
  have hdu : d ^ m ≤ G * e ^ m := by
    rw [hG, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd1.trans (mul_le_mul_of_nonneg_right hexp
      (norm_nonneg _))) m
  have hdl : e ^ m ≤ G * d ^ m := by
    rw [hG, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd2.trans (mul_le_mul_of_nonneg_right hexp
      (norm_nonneg _))) m
  -- the time `s` is comparable to `k`
  have hsup : s ≤ (|t 0| + 2 * T) * k := by
    have := hup (k + 1)
    push_cast at this
    nlinarith [hs.2, le_abs_self (t 0), abs_nonneg (t 0)]
  have hslow : τ / 2 * k ≤ s := by
    have h1 := hlow k
    have h2 : 2 * |t 0| / τ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk2)
    rw [div_le_iff₀ hτ] at h2
    nlinarith [hs.1, neg_abs_le (t 0)]
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ τ / 2 * k).trans hslow
  have hke : (k : ℝ) * e ^ m ≤ b := hk.2
  have hke' : a ≤ (k : ℝ) * e ^ m := hk.1
  have hupper : s * d ^ m ≤ B := by
    calc s * d ^ m ≤ ((|t 0| + 2 * T) * k) * (G * e ^ m) :=
          mul_le_mul hsup hdu (by positivity) (by positivity)
      _ = (|t 0| + 2 * T) * (G * (k * e ^ m)) := by ring
      _ ≤ B := by rw [hB]; gcongr
  refine ⟨?_, hupper, ?_⟩
  · calc A = τ / 2 * (a / G) := rfl
      _ ≤ τ / 2 * ((k * e ^ m) / G) := by gcongr
      _ ≤ τ / 2 * (k * d ^ m) := by
          gcongr
          rw [div_le_iff₀ hG0]
          nlinarith [hdl]
      _ = (τ / 2 * k) * d ^ m := by ring
      _ ≤ s * d ^ m := mul_le_mul_of_nonneg_right hslow (by positivity)
  · have hinf : Metric.infDist (x s) (range xs) ≤ d := by
      rw [hd, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (mem_range_self _)
    calc s * Metric.infDist (x s) (range xs) ^ m ≤ s * d ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hinf m) hs0
      _ ≤ B := hupper

/-- **Geometric convergence of the returns in continuous time.** Let `x`, `x_*` be solutions on
`ℝ` of `ż = f(z)` (`f` `K`-Lipschitz) and `t_k` return times with flight times
`t_{k+1} − t_k ≤ T` (`T > 0`). If `‖x(t_k) − x_*(0)‖ ≤ C ϑᵏ` (`0 ≤ ϑ < 1`), there are `C'` and
`λ > 0` such that for every `k` and `s ∈ [t_k, t_{k+1}]` the deviation from the re-phased orbit
and the distance to the orbit decay exponentially in `s`:
`‖x(s) − x_*(s − t_k)‖ ≤ C' e^{−λ s}` and `dist(x(s), x_*(ℝ)) ≤ C' e^{−λ s}`. -/
@[tmio T, powerlib_foundation] theorem geom_between_returns {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {x xs : ℝ → E} (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {t : ℕ → ℝ} {T : ℝ} (hT : 0 < T)
    (hfl : ∀ k, t (k + 1) - t k ≤ T) {C ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hgeo : ∀ k, ‖x (t k) - xs 0‖ ≤ C * ϑ ^ k) :
    ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ, ∀ s ∈ Icc (t k) (t (k + 1)),
      ‖x s - xs (s - t k)‖ ≤ C' * Real.exp (-(l * s)) ∧
      Metric.infDist (x s) (range xs) ≤ C' * Real.exp (-(l * s)) := by
  set θ := max ϑ (1 / 2) with hθ
  have hθ0 : 0 < θ := lt_max_of_lt_right (by norm_num)
  have hθ1 : θ < 1 := max_lt hϑ1 (by norm_num)
  have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  set l := -Real.log θ / T with hl
  have hl0 : 0 < l := div_pos (by linarith) hT
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgeo 0)
  have hup : ∀ k : ℕ, t k ≤ t 0 + k * T := le_add_mul_of_step hfl
  refine ⟨Real.exp (K * T) * C * Real.exp (l * (t 0 + T)), l, hl0, fun k s hs => ?_⟩
  have hxs' : ∀ u, HasDerivAt (fun u => xs (u - t k)) (f (xs (u - t k))) u := fun u => by
    have := (hxs (u - t k)).scomp u ((hasDerivAt_id u).sub_const (t k))
    simpa [Function.comp_def] using this
  obtain ⟨hd1, -⟩ := norm_sub_le_exp_of_hasDerivAt hf hs.1 hx hxs'
  simp only [sub_self] at hd1
  have hfk : s - t k ≤ T := by linarith [hs.2, hfl k]
  have hexp : Real.exp (K * (s - t k)) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hfk K.2)
  -- `ϑᵏ ≤ θᵏ = e^{k log θ} ≤ e^{−l (s − t₀ − T)}`
  have hpow : ϑ ^ k ≤ Real.exp (l * (t 0 + T)) * Real.exp (-(l * s)) := by
    have h1 : ϑ ^ k ≤ θ ^ k := pow_le_pow_left₀ hϑ0 (le_max_left _ _) k
    have h2 : θ ^ k = Real.exp (k * Real.log θ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, mul_comm]
    have hks : s - t 0 - T ≤ k * T := by
      have h := hup (k + 1)
      push_cast at h
      linarith [hs.2]
    have h3 : (k : ℝ) * Real.log θ ≤ l * (t 0 + T) + -(l * s) := by
      have : -(l * (s - t 0 - T)) = (s - t 0 - T) / T * Real.log θ := by
        rw [hl]; field_simp
      have h4 : (s - t 0 - T) / T ≤ k := by rw [div_le_iff₀ hT]; exact hks
      nlinarith [mul_le_mul_of_nonpos_right h4 hlog.le]
    rw [← Real.exp_add]
    exact h1.trans (h2 ▸ Real.exp_le_exp.2 h3)
  have hmain : ‖x s - xs (s - t k)‖ ≤
      Real.exp (K * T) * C * Real.exp (l * (t 0 + T)) * Real.exp (-(l * s)) := by
    calc ‖x s - xs (s - t k)‖ ≤ Real.exp (K * (s - t k)) * ‖x (t k) - xs 0‖ := hd1
      _ ≤ Real.exp (K * T) * (C * ϑ ^ k) :=
          mul_le_mul hexp (hgeo k) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (K * T) * (C * (Real.exp (l * (t 0 + T)) * Real.exp (-(l * s)))) := by
          gcongr
      _ = _ := by ring
  refine ⟨hmain, le_trans ?_ hmain⟩
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (mem_range_self _)

/-- **The continuous-time threshold of a lower rate is not uniform in the start.** Let `P` fix
`p` and be continuous at `p` (e.g. a Poincaré map), and for every start `p + e`, `‖e‖ < ρ`, let
`X e` be a curve (the solution from `p + e`) whose returns `X e (t e k) = Pᵏ(p + e)` come at times
`t e 0 = 0`, `τ ≤ t e (k + 1) − t e k ≤ T` (`τ > 0`), and let `x_*` be a curve with
`x_*(0) = p`; `m > 0`, `A > 0`. If every start `e ∈ S` keeps the continuous-time lower rate
`A ≤ σ ‖X e σ − x_*(σ − t e k)‖^m` on `[t e k, t e (k + 1)]` for every `k ≥ κ(e)` (the form of
`rate_between_returns`), then the threshold blows up as `e → 0` in `S`: `κ(e) → ∞`, and so does
the threshold time `t e (κ e) ≥ τ κ(e)`. On a space `E ≠ 0`, for every `K₀` and `δ > 0` some
`0 < ‖e‖ < δ` violates that lower rate from `K₀` on. At the return `σ = t e k ≤ T k` the rate
reads `A/T ≤ k ‖Pᵏ(p + e) − p‖^m`, and `Map.AlgebraicRate.tendsto_threshold_of_lower_rate`
applies; the constant `A` may be uniform (`rate_between_returns`), its threshold may not. -/
@[tmio T, powerlib_foundation] theorem tendsto_threshold_between_returns [Nontrivial E]
    {P : E → E} {p : E} (hP : ContinuousAt P p) (hPp : P p = p) {xs : ℝ → E} (hxs0 : xs 0 = p)
    {X : E → ℝ → E} {t : E → ℕ → ℝ} {ρ τ T : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (ht0 : ∀ e : E, ‖e‖ < ρ → t e 0 = 0)
    (hfl : ∀ e : E, ‖e‖ < ρ → ∀ k : ℕ, τ ≤ t e (k + 1) - t e k ∧ t e (k + 1) - t e k ≤ T)
    (hret : ∀ e : E, ‖e‖ < ρ → ∀ k : ℕ, P^[k] (p + e) = X e (t e k)) {m : ℕ} (hm : 0 < m)
    {A : ℝ} (hA : 0 < A) :
    (∀ (S : Set E) (κ : E → ℕ), (∀ e ∈ S, ∀ k : ℕ, κ e ≤ k →
        ∀ σ ∈ Icc (t e k) (t e (k + 1)), A ≤ σ * ‖X e σ - xs (σ - t e k)‖ ^ m) →
      Tendsto κ (𝓝[S] 0) atTop ∧ Tendsto (fun e => t e (κ e)) (𝓝[S] 0) atTop) ∧
    ∀ K₀ : ℕ, ∀ δ > 0, ∃ e : E, 0 < ‖e‖ ∧ ‖e‖ < δ ∧
      ¬ ∀ k : ℕ, K₀ ≤ k → ∀ σ ∈ Icc (t e k) (t e (k + 1)),
        A ≤ σ * ‖X e σ - xs (σ - t e k)‖ ^ m := by
  have hT : 0 < T := by
    obtain ⟨h1, h2⟩ := hfl 0 (by simpa using hρ) 0
    linarith
  -- the return times grow linearly
  have hlin : ∀ e : E, ‖e‖ < ρ → ∀ k : ℕ, τ * k ≤ t e k ∧ t e k ≤ T * k := fun e he k => by
    have h1 := add_mul_le_of_step (fun k => (hfl e he k).1) k
    have h2 := le_add_mul_of_step (fun k => (hfl e he k).2) k
    rw [ht0 e he] at h1 h2
    constructor <;> linarith
  -- a continuous-time lower rate from `K` on gives the lower rate `A/T` of the returns
  have hmap : ∀ e : E, ‖e‖ < ρ → ∀ K : ℕ, (∀ k : ℕ, K ≤ k → ∀ σ ∈ Icc (t e k) (t e (k + 1)),
      A ≤ σ * ‖X e σ - xs (σ - t e k)‖ ^ m) →
      ∀ k : ℕ, K ≤ k → A / T ≤ k * ‖P^[k] (p + e) - p‖ ^ m := by
    intro e he K h k hk
    have h1 := h k hk (t e k) ⟨le_rfl, by linarith [(hfl e he k).1]⟩
    rw [sub_self, hxs0, ← hret e he k] at h1
    rw [div_le_iff₀ hT]
    nlinarith [(hlin e he k).2, pow_nonneg (norm_nonneg (P^[k] (p + e) - p)) m]
  obtain ⟨-, h2, h3⟩ := Map.AlgebraicRate.tendsto_threshold_of_lower_rate hP hPp hm
    (div_pos hA hT)
  have hball : Metric.ball (0 : E) ρ ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 hρ
  refine ⟨fun S κ hκ => ?_, fun K₀ δ hδ => ?_⟩
  · have hS : 𝓝[S ∩ Metric.ball 0 ρ] (0 : E) = 𝓝[S] 0 :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hball)
    have hκ' : Tendsto κ (𝓝[S] 0) atTop := by
      rw [← hS]
      refine h2 _ κ fun e he k hk => hmap e ?_ (κ e) (hκ e he.1) k hk
      simpa using he.2
    refine ⟨hκ', tendsto_atTop_mono' _ ?_
      ((tendsto_natCast_atTop_atTop.comp hκ').const_mul_atTop hτ)⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball] with e he
    exact (hlin e (by simpa using he) (κ e)).1
  · obtain ⟨e, he0, he, hno⟩ := h3 K₀ (min δ ρ) (lt_min hδ hρ)
    exact ⟨e, he0, he.trans_le (min_le_left _ _), fun h =>
      hno (hmap e (he.trans_le (min_le_right _ _)) K₀ h)⟩

end powerlib.Periodic.ReturnRate
