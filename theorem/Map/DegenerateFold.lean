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
* **`firstCoeff_decides`**: `F(y) = y + c y^k + O(y^{k+1})`, `k ≥ 2`, `c ≠ 0`: `k` even ⇒ unstable;
  `k` odd, `c > 0` ⇒ unstable; `k` odd, `c < 0` ⇒ locally asymptotically, not exponentially,
  stable. The unstable cases read `Map.jet_unstable` (`theorem/Map/DegenerateFlip.lean`: a first
  coefficient with a growing side) on the side `s = ±1`.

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
