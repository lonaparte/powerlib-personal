import theorem.Dynamics.Calculus

/-! # Explicit thresholds: first hitting times and small parameters (foundation)

Three ways of turning a qualitative statement into an explicit threshold, used by the transfer of
averaging theorems to models (`theorem/PowerSystem/Synchronous/SubharmonicOrbit.lean` and its
loaded and constant-power variants, `theorem/PowerSystem/Synchronous/FluxDecayPumped.lean`).
A continuous function that starts below a level and reaches it has a first hitting time, before
which it stays at most the level. A property that holds eventually as `ε → 0⁺` holds on an
explicit interval `(0, ε₀)`, and on a closed one `(0, ε₁]`. The smallness choice
`σ ≤ 1/(2(x + 1))` gives `σ x ≤ 1/2`.

Scope.
* Generic real analysis; no model family and no behavioural sentence.

Source: elementary real analysis; the first-crossing primitive `exists_first_le` and the closure
step `forall_Icc_of_forall_Ico` of `theorem/Dynamics/Calculus.lean`; the basis `nhdsGT_basis` of
Mathlib.

Results.
* `exists_first_hit` — a continuous `g` with `g a < c ≤ g t` (`a ≤ t`) reaches `c` at a first
  time `s ∈ [a, t]`: `c ≤ g s` and `g ≤ c` on `[a, s]`.
* `exists_forall_of_eventually_nhdsGT_zero` — an eventual property on the right of `0` holds on
  some interval `(0, ε₀)`.
* `exists_forall_le_of_eventually_nhdsGT_zero` — the same on a closed interval `(0, ε₁]`.
* `one_div_two_mul_add_one_mul_le_half` — `x/(2(x + 1)) ≤ 1/2` for `x ≥ 0`.

Corrections.
None.

Family and connection conclusions.
None: static real analysis.
-/

namespace powerlib.Dynamics

open Set Filter Topology

/-- **The first time a continuous function reaches a level.** If `g` is continuous, `a ≤ t`,
`g a < c` and `c ≤ g t`, there is `s ∈ [a, t]` with `c ≤ g s` and `g ≤ c` on `[a, s]`
(`exists_first_le` for `−g`, closed at `s` by `forall_Icc_of_forall_Ico`). -/
@[tmio T, powerlib_foundation] theorem exists_first_hit {g : ℝ → ℝ} (hg : Continuous g)
    {a t c : ℝ} (hat : a ≤ t) (ha : g a < c) (ht : c ≤ g t) :
    ∃ s ∈ Icc a t, c ≤ g s ∧ ∀ u ∈ Icc a s, g u ≤ c := by
  obtain ⟨s, hs, hsc, hfirst⟩ := exists_first_le (g := fun u => -g u) (c := -c)
    hg.neg.continuousOn ⟨t, ⟨hat, le_rfl⟩, neg_le_neg ht⟩
  have hcs : c ≤ g s := neg_le_neg_iff.mp hsc
  have has : a < s := lt_of_le_of_ne hs.1 fun he => by rw [← he] at hcs; linarith
  exact ⟨s, hs, hcs, forall_Icc_of_forall_Ico has hg.continuousOn
    fun u hu => (neg_lt_neg_iff.mp (hfirst u hu)).le⟩

/-- **An explicit threshold from an eventual property** as `ε → 0⁺`: it holds for every
`ε ∈ (0, ε₀)`. -/
@[tmio T, powerlib_foundation] theorem exists_forall_of_eventually_nhdsGT_zero {Q : ℝ → Prop}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → Q ε := by
  obtain ⟨ε₀, hε₀, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h
  exact ⟨ε₀, hε₀, fun ε hε hlt => h ⟨hε, hlt⟩⟩

/-- **A closed threshold from an eventual property** as `ε → 0⁺`: it holds for every
`ε ∈ (0, ε₁]` (half the open threshold of `exists_forall_of_eventually_nhdsGT_zero`). -/
@[tmio T, powerlib_foundation] theorem exists_forall_le_of_eventually_nhdsGT_zero {Q : ℝ → Prop}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → Q ε := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_of_eventually_nhdsGT_zero h
  exact ⟨ε₀ / 2, by positivity, fun ε hε hle => h ε hε (by linarith)⟩

/-- **The smallness choice `σ = 1/(2(x + 1))`**: `σ x ≤ 1/2` for `x ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem one_div_two_mul_add_one_mul_le_half {x : ℝ}
    (hx : 0 ≤ x) : 1 / (2 * (x + 1)) * x ≤ 1 / 2 := by
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end powerlib.Dynamics
