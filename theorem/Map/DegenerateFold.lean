import theorem.Map.DegenerateFlip

/-! # A multiplier `+1` at any order: the first nonvanishing coefficient decides

At a fixed point of a scalar map with multiplier `+1`, `r(x) = x + c₂ x² + c₃ x³ + …`, the
fold coefficient `c₂` and, when it vanishes, the cubic coefficient `c₃` decide stability
(`Map.quadratic_unstable`, `Map.cubic_localAsymptoticStable`, `Map.cubic_unstable`). When both
vanish the decision moves to the first nonvanishing coefficient: if
`r(x) = x + c x^k + O(x^{k+1})` with `k ≥ 2` and `c ≠ 0`, then

* `k` even: `0` is unstable (on the side `c x > 0` the orbit moves away, `V(x) = sgn(c) x`
  grows by `(|c|/2) V^k` per step);
* `k` odd, `c > 0`: unstable (both sides move away, `V(x) = x`);
* `k` odd, `c < 0`: locally asymptotically, never exponentially, stable (slow contraction
  `|r(x)| ≤ |x| − (|c|/2)|x|^k`, `Map.oddPow_localAsymptoticStable`).

So a multiplier `+1` is decided by the parity and the sign of the first nonvanishing coefficient
of the map restricted to a centre manifold, and only a flat jet leaves it open (as for the flip,
`Map.flat_jet_undecided`).

Scope.
* Maps `F : ℝ¹ → ℝ¹` (`ℝ¹ = EuclideanSpace ℝ (Fin 1)`) with an explicit remainder hypothesis
  `|F y 0 − (y 0 + c (y 0)^k)| ≤ K |y 0|^{k+1}` on `‖y‖ ≤ ρ`, as in
  `theorem/Periodic/CriticalMultiplier.lean`; the map semantics of `theorem/Map/Defs.lean`.
* The reduction of a fixed point of a map on `ℝⁿ` (a period or Poincaré map) to these scalar maps
  is `theorem/Periodic/DegenerateFoldReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), Ch. 4 (the fold of fixed
points of maps) and Ch. 9 (degenerate folds of maps, the normal forms `η ↦ η + c ηᵏ`); Whitley,
"Discrete dynamical systems in dimensions one and two", Bull. London Math. Soc. 15 (1983)
(stability of a fixed point with multiplier `+1` from the first nonvanishing coefficient); the
open item of `theorem/Periodic/FoldReduction.lean` (Scope: "`a = b = 0` is not decided").

Results.
* `jet_unstable`: a first coefficient `c x^k` with a growing side (`c s^{k+1} > 0` for a sign
  `|s| = 1`) gives instability.
* **`firstCoeff_decides`**: `F(y) = y + c y^k + O(y^{k+1})`, `k ≥ 2`, `c ≠ 0`: `k` even ⇒ unstable;
  `k` odd, `c > 0` ⇒ unstable; `k` odd, `c < 0` ⇒ locally asymptotically, not exponentially,
  stable.

Corrections.
None: an extension (the degenerate fold `a = b = 0`, which `theorem/Periodic/FoldReduction.lean`
left undecided).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map

open Filter Topology

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- **A first coefficient with a growing side gives instability.** If
`F(y) = y + c y^k + O(y^{k+1})` near `0` and `c s^{k+1} > 0` for a sign `|s| = 1`,
the fixed point `0` is unstable: `V(y) = s y 0` satisfies `V(F y) ≥ V + (c s^{k+1}/2) V^k`
where `V > 0` is small (`Map.unstable_of_add_pow_le`). -/
@[tmio T, powerlib_foundation] theorem jet_unstable {F : ℝ¹ → ℝ¹} {c K ρ s : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hs : |s| = 1) (hcs : 0 < c * s ^ (k + 1))
    (hF : ∀ y : ℝ¹, ‖y‖ ≤ ρ → |F y 0 - (y 0 + c * y 0 ^ k)| ≤ K * |y 0| ^ (k + 1)) :
    Unstable F 0 := by
  set a := c * s ^ (k + 1) with ha
  have hs2 : s * s = 1 := by
    have := sq_abs s; rw [hs, one_pow] at this; nlinarith
  set r := min ρ (a / (2 * (|K| + 1))) with hrdef
  have hr : 0 < r := lt_min hρ (by positivity)
  refine unstable_of_add_pow_le (V := fun y : ℝ¹ => s * y 0) (B := r) (c := a / 2) (m := k) hr
    (by positivity) (fun y hy => ?_) (fun y hy hV => ?_) fun δ hδ => ?_
  · rw [sub_zero, NormalForm.norm_state1] at hy
    calc s * y 0 ≤ |s * y 0| := le_abs_self _
      _ = |y 0| := by rw [abs_mul, hs, one_mul]
      _ ≤ r := hy.le
  · rw [sub_zero, NormalForm.norm_state1] at hy
    simp only at hV ⊢
    set u := y 0 with hu
    set V := s * u with hVdef
    have hXV : |u| = V := by
      have h1 : |V| = |u| := by rw [hVdef, abs_mul, hs, one_mul]
      rw [← h1, abs_of_pos hV]
    have huV : u = s * V := by rw [hVdef, ← mul_assoc, hs2, one_mul]
    have hXK : V ≤ a / (2 * (|K| + 1)) := by rw [← hXV]; exact hy.le.trans (min_le_right _ _)
    have hXρ : |u| ≤ ρ := hy.le.trans (min_le_left _ _)
    have h := hF y (by rw [NormalForm.norm_state1]; exact hXρ)
    rw [← hu, hXV] at h
    have hlow : s * (u + c * u ^ k) - K * V ^ (k + 1) ≤ s * F y 0 := by
      have h1 : |s * F y 0 - s * (u + c * u ^ k)| ≤ K * V ^ (k + 1) := by
        rw [← mul_sub, abs_mul, hs, one_mul]; exact h
      linarith [(abs_le.mp h1).1]
    have hsk : s * (u + c * u ^ k) = V + a * V ^ k := by
      rw [huV, mul_pow, ha, hVdef, ← huV]
      ring
    have hKV : K * V ^ (k + 1) ≤ a / 2 * V ^ k := by
      have hKX : |K| * V ≤ a / 2 := by
        have := mul_le_mul_of_nonneg_left hXK (abs_nonneg K)
        have h' : |K| * (a / (2 * (|K| + 1))) ≤ a / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg K]
        linarith
      have h3 : 0 ≤ V ^ k := pow_nonneg hV.le _
      calc K * V ^ (k + 1) ≤ |K| * V ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ = (|K| * V) * V ^ k := by ring
        _ ≤ a / 2 * V ^ k := mul_le_mul_of_nonneg_right hKX h3
    rw [hsk] at hlow
    linarith
  · refine ⟨EuclideanSpace.single 0 (s * (δ / 2)), ?_, ?_⟩
    · rw [sub_zero, NormalForm.norm_state1]
      simp only [PiLp.single_apply, ite_true]
      rw [abs_mul, hs, one_mul, abs_of_pos (half_pos hδ)]
      linarith
    · simp only [PiLp.single_apply, ite_true]
      rw [← mul_assoc, hs2, one_mul]
      exact half_pos hδ

/-- **The first nonvanishing coefficient at a multiplier `+1` decides.** Let
`F(y) = y + c y^k + O(y^{k+1})` near `0` (`|F y 0 − (y 0 + c (y 0)^k)| ≤ K |y 0|^{k+1}` on
`‖y‖ ≤ ρ`) with `k ≥ 2` and `c ≠ 0`. If `k` is even, `0` is unstable; if `k` is odd and `c > 0`,
unstable; if `k` is odd and `c < 0`, locally asymptotically stable and not exponentially stable.
The quadratic and cubic normal forms of `theorem/Periodic/CriticalMultiplier.lean` are the cases
`k = 2, 3`. -/
@[tmio T, powerlib_foundation] theorem firstCoeff_decides {F : ℝ¹ → ℝ¹} {c K ρ : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hk : 2 ≤ k) (hc : c ≠ 0)
    (hF : ∀ y : ℝ¹, ‖y‖ ≤ ρ → |F y 0 - (y 0 + c * y 0 ^ k)| ≤ K * |y 0| ^ (k + 1)) :
    (Even k → Unstable F 0) ∧ (Odd k → 0 < c → Unstable F 0) ∧
      (Odd k → c < 0 → LocalAsymptoticStable F 0 ∧ ¬ LocallyExponentiallyStable F 0) := by
  refine ⟨fun hev => ?_, fun hodd hpos => ?_, fun hodd hneg => ⟨?_, ?_⟩⟩
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine jet_unstable (s := -1) hρ (by norm_num) ?_ hF
      rw [(hev.add_one).neg_one_pow]; linarith
    · exact jet_unstable (s := 1) hρ (by norm_num) (by rw [one_pow, mul_one]; exact hpos) hF
  · exact jet_unstable (s := 1) hρ (by norm_num) (by rw [one_pow, mul_one]; exact hpos) hF
  · obtain ⟨m, rfl⟩ := hodd
    have hm : 0 < m := by omega
    refine oddPow_localAsymptoticStable (κ := -c) (K := K) hm hρ (by linarith) fun y hy => ?_
    have h := hF y hy
    have e : y 0 - -c * y 0 ^ (2 * m + 1) = y 0 + c * y 0 ^ (2 * m + 1) := by ring
    rw [e, show 2 * m + 2 = 2 * m + 1 + 1 by omega]
    exact h
  · refine critical_not_locallyExponentiallyStable (μ := 1) (K := |c| + |K|) (lt_min hρ one_pos)
      (by norm_num) fun y hy => ?_
    have hy1 : |y 0| ≤ 1 := by
      rw [← NormalForm.norm_state1]; exact hy.trans (min_le_right _ _)
    have h := hF y (hy.trans (min_le_left _ _))
    have hk2 : |y 0| ^ k ≤ |y 0| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hy1 hk
    have hk3 : |y 0| ^ (k + 1) ≤ |y 0| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hy1 (by omega)
    have e : F y 0 - 1 * y 0 = (F y 0 - (y 0 + c * y 0 ^ k)) + c * y 0 ^ k := by ring
    rw [e]
    calc |(F y 0 - (y 0 + c * y 0 ^ k)) + c * y 0 ^ k|
        ≤ |F y 0 - (y 0 + c * y 0 ^ k)| + |c * y 0 ^ k| := abs_add_le _ _
      _ ≤ |K| * |y 0| ^ 2 + |c| * |y 0| ^ 2 := by
          gcongr
          · exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
              (mul_le_mul_of_nonneg_left hk3 (abs_nonneg K)))
          · rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left hk2 (abs_nonneg c)
      _ = (|c| + |K|) * |y 0| ^ 2 := by ring

end powerlib.Map
