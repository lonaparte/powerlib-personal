import theorem.Flow.Defs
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
  `A ≤ s d(s)^m ≤ B` for large `k` (`A > 0`), and the distance of `x(s)` to the orbit
  `x_*(ℝ)` is at most `d(s)`: the algebraic rate `‖x(t_k) − p‖ ≍ k^{−1/m}` of the returns becomes
  `d(s) ≍ s^{−1/m}` in continuous time, and `dist(x(s), x_*(ℝ)) = O(s^{−1/m})`.

Scope.
* A globally Lipschitz autonomous field on a normed space and solutions on all of `ℝ` (as the
  flow of `PoincareSection.flow`, or the solutions of a cut-off field, `LocalField.localField`).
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
here"); wave-14 brief H5c, item 2.

Results.
* `norm_sub_le_exp_of_hasDerivAt` — the two-sided Grönwall bound.
* **`rate_between_returns`** — the algebraic rate of the returns in continuous time.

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

/-- **The algebraic rate of the returns in continuous time.** Let `x`, `x_*` be solutions on `ℝ`
of `ż = f(z)` (`f` `K`-Lipschitz) and `t_k` return times with flight times
`τ ≤ t_{k+1} − t_k ≤ T`, `τ > 0`. If `a ≤ k ‖x(t_k) − x_*(0)‖^m ≤ b` for all large `k`
(`a > 0`), there are `A > 0` and `B` such that for all large `k` and `s ∈ [t_k, t_{k+1}]` the
deviation `d(s) = ‖x(s) − x_*(s − t_k)‖` from the orbit re-phased at the last return satisfies
`A ≤ s d(s)^m ≤ B`, and `s · dist(x(s), x_*(ℝ))^m ≤ B`. -/
@[tmio T, powerlib_foundation] theorem rate_between_returns {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) {x xs : ℝ → E} (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {t : ℕ → ℝ} {τ T : ℝ} (hτ : 0 < τ)
    (hfl : ∀ k, τ ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ T) {m : ℕ} {a b : ℝ} (ha : 0 < a)
    (hrate : ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖x (t k) - xs 0‖ ^ m ∧ (k : ℝ) * ‖x (t k) - xs 0‖ ^ m ≤ b) :
    ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (t k) (t (k + 1)),
      A ≤ s * ‖x s - xs (s - t k)‖ ^ m ∧ s * ‖x s - xs (s - t k)‖ ^ m ≤ B ∧
      s * Metric.infDist (x s) (range xs) ^ m ≤ B := by
  have hT : τ ≤ T := (hfl 0).1.trans (hfl 0).2
  have hT0 : 0 ≤ T := hτ.le.trans hT
  set G := Real.exp (K * T) ^ m with hG
  have hG1 : 1 ≤ G := one_le_pow₀ (Real.one_le_exp (by positivity))
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG1
  -- the return times grow linearly
  have hlow : ∀ k : ℕ, t 0 + k * τ ≤ t k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [(hfl k).1]
  have hup : ∀ k : ℕ, t k ≤ t 0 + k * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [(hfl k).2]
  have hb0 : 0 ≤ b := by
    obtain ⟨k, hk⟩ := hrate.exists
    exact ha.le.trans (hk.1.trans hk.2)
  set A := τ / 2 * (a / G) with hA
  set B := (|t 0| + 2 * T) * (G * b) with hB
  refine ⟨A, B, by positivity, ?_⟩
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

end powerlib.Periodic.ReturnRate
