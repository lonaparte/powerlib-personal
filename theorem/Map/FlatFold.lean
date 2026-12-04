import theorem.Map.NeimarkSackerHigher

/-! # A multiplier `+1` with a flat jet: no finite order decides

`theorem/Map/DegenerateFold.lean` decides a fixed point of a scalar map with multiplier `+1` by
the first nonvanishing coefficient `c` of `r(y) = y + c yᵏ + O(y^{k+1})` (`k` even ⇒ unstable,
`k` odd ⇒ the sign of `c`), and `theorem/Periodic/AndronovWittDegenerateField.lean` states it for
a periodic orbit from the field at every order (`orbit_of_firstCoeff_field`). This module shows
that the rule cannot be completed: the smooth maps `y ↦ (1 + σ e^{−1/‖y‖²}) y` have the jet of
the identity to every order (every coefficient `0`) and opposite verdicts for `σ = −1` and
`σ = 1` — the fold analog of `Map.flat_jet_undecided` (the flip) and
`Map.NeimarkSackerHigher.flat_ns_undecided` (the complex pair).

Scope.
* Scalar maps `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, the map semantics of `theorem/Map/Defs.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Cauchy's flat function `e^{−1/s}` (Mathlib `expNegInvGlue`); Kuznetsov, *Elements of
Applied Bifurcation Theory* (3rd ed.), Ch. 9 (degenerate folds of maps); the residual of
`theorem/Periodic/AndronovWittDegenerate.lean` (Scope: "A vanishing coefficient at the order of
the expansion is not decided").

Results.
* `flatFold`, `flatFold_apply`, `norm_flatFold`, `contDiff_flatFold`, `flatFold_jet`.
* **`flat_fold_undecided`**: the jet of the identity to every order, `σ = −1` locally
  asymptotically stable, `σ = 1` unstable.

Corrections.
None: a counterexample (the flat case of the multiplier `+1`).
-/

noncomputable section

namespace powerlib.Map

open Filter Topology

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The flat perturbations of the identity, `y ↦ (1 + σ e^{−1/‖y‖²}) y`. -/
def flatFold (σ : ℝ) (y : ℝ¹) : ℝ¹ := (1 + σ * expNegInvGlue (‖y‖ ^ 2)) • y

@[tmio T, powerlib_foundation] theorem flatFold_apply (σ : ℝ) (y : ℝ¹) :
    flatFold σ y 0 = (1 + σ * expNegInvGlue (‖y‖ ^ 2)) * y 0 := by
  simp [flatFold]

@[tmio T, powerlib_foundation] theorem norm_flatFold {σ : ℝ} (hσ : |σ| ≤ 1) (y : ℝ¹) :
    ‖flatFold σ y‖ = (1 + σ * expNegInvGlue (‖y‖ ^ 2)) * ‖y‖ := by
  have h0 := expNegInvGlue.nonneg (‖y‖ ^ 2)
  have h1 := NeimarkSackerHigher.expNegInvGlue_lt_one' (‖y‖ ^ 2)
  have hpos : 0 ≤ 1 + σ * expNegInvGlue (‖y‖ ^ 2) := by
    have : -1 ≤ σ := (abs_le.mp hσ).1
    nlinarith
  rw [flatFold, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]

/-- The flat perturbations are smooth. -/
@[tmio T, powerlib_foundation] theorem contDiff_flatFold (σ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (flatFold σ) := by
  have h1 : ContDiff ℝ n (fun y : ℝ¹ => expNegInvGlue (‖y‖ ^ 2)) :=
    expNegInvGlue.contDiff.comp (contDiff_norm_sq ℝ)
  exact (contDiff_const.add (contDiff_const.mul h1)).smul contDiff_id

/-- **The jet of the identity to every order.** `|r_σ(y) − y| ≤ |σ| N! |y|^N` on `‖y‖ ≤ 1`:
`r_σ(y) = y + O(|y|^N)` for every `N`, every nonlinear coefficient `0`. -/
@[tmio T, powerlib_foundation] theorem flatFold_jet (σ : ℝ) (N : ℕ) (y : ℝ¹) (hy : ‖y‖ ≤ 1) :
    |flatFold σ y 0 - y 0| ≤ |σ| * N.factorial * |y 0| ^ N := by
  rw [flatFold_apply]
  have hyu : ‖y‖ = |y 0| := NormalForm.norm_state1 y
  have hu1 : |y 0| ≤ 1 := by rw [← hyu]; exact hy
  have hψ0 : 0 ≤ expNegInvGlue (‖y‖ ^ 2) := expNegInvGlue.nonneg _
  have hψb := NeimarkSackerHigher.expNegInvGlue_le_pow N (sq_nonneg ‖y‖)
  rw [hyu, ← pow_mul] at hψb
  have e : (1 + σ * expNegInvGlue (‖y‖ ^ 2)) * y 0 - y 0 = σ * expNegInvGlue (‖y‖ ^ 2) * y 0 := by
    ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg hψ0]
  have hpow : |y 0| ^ (2 * N) * |y 0| ≤ |y 0| ^ N := by
    rw [← pow_succ]; exact pow_le_pow_of_le_one (abs_nonneg _) hu1 (by omega)
  rw [hyu] at hψ0 ⊢
  calc |σ| * expNegInvGlue (|y 0| ^ 2) * |y 0| ≤ |σ| * (N.factorial * |y 0| ^ (2 * N)) * |y 0| := by
        gcongr
    _ = |σ| * N.factorial * (|y 0| ^ (2 * N) * |y 0|) := by ring
    _ ≤ |σ| * N.factorial * |y 0| ^ N := by gcongr

/-- **A flat jet at the multiplier `+1` decides nothing.** The smooth maps
`r_σ(y) = (1 + σ e^{−1/‖y‖²}) y` have the jet of the identity to every order (so the first
nonvanishing coefficient of `Map.firstCoeff_decides` does not exist), and `r₋₁` is locally
asymptotically stable while `r₁` is unstable. -/
@[tmio T, powerlib_foundation] theorem flat_fold_undecided :
    (∀ (σ : ℝ) (n : ℕ∞), ContDiff ℝ n (flatFold σ)) ∧
    (∀ (σ : ℝ) (N : ℕ) (y : ℝ¹), ‖y‖ ≤ 1 →
      |flatFold σ y 0 - y 0| ≤ |σ| * N.factorial * |y 0| ^ N) ∧
    LocalAsymptoticStable (flatFold (-1)) 0 ∧ Unstable (flatFold 1) 0 := by
  refine ⟨contDiff_flatFold, flatFold_jet, ?_, ?_⟩
  · have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    refine localAsymptoticStable_of_norm_le_sub (r := 1)
      (ω := fun t => t * expNegInvGlue (t ^ 2)) one_pos
      (continuous_id.mul (hc.comp (continuous_pow 2)))
      (fun t ht => mul_nonneg ht (expNegInvGlue.nonneg _))
      (fun t ht => mul_pos ht (expNegInvGlue.pos_of_pos (by positivity))) fun y _ => ?_
    rw [sub_zero, sub_zero, norm_flatFold (by norm_num)]
    apply le_of_eq
    ring
  · intro hLS
    obtain ⟨δ, hδ, hb⟩ := hLS 1 one_pos
    set s₀ := min δ 1 / 2 with hs₀
    have hs₀0 : 0 < s₀ := by positivity
    have hs₀δ : s₀ < δ := by
      have := min_le_left δ 1; rw [hs₀]; linarith
    set y₀ : ℝ¹ := NormalForm.embed s₀ with hy₀
    have hy₀n : ‖y₀‖ = s₀ := by rw [hy₀, NormalForm.norm_embed, abs_of_pos hs₀0]
    set ψ₀ := expNegInvGlue (s₀ ^ 2) with hψ₀
    have hψ₀0 : 0 < ψ₀ := expNegInvGlue.pos_of_pos (by positivity)
    have hgrow : ∀ k : ℕ, (1 + ψ₀) ^ k * s₀ ≤ ‖(flatFold 1)^[k] y₀‖ := by
      intro k
      induction k with
      | zero => simp [hy₀n]
      | succ k ih =>
        rw [Function.iterate_succ_apply', norm_flatFold (by norm_num)]
        set z := (flatFold 1)^[k] y₀
        have hz : s₀ ≤ ‖z‖ := le_trans (le_mul_of_one_le_left hs₀0.le
          (one_le_pow₀ (by linarith))) ih
        have hψ : ψ₀ ≤ expNegInvGlue (‖z‖ ^ 2) :=
          expNegInvGlue.monotone (pow_le_pow_left₀ hs₀0.le hz 2)
        calc (1 + ψ₀) ^ (k + 1) * s₀ = (1 + ψ₀) * ((1 + ψ₀) ^ k * s₀) := by ring
          _ ≤ (1 + ψ₀) * ‖z‖ := by gcongr
          _ ≤ (1 + 1 * expNegInvGlue (‖z‖ ^ 2)) * ‖z‖ := by
              gcongr; linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / s₀) (by linarith : (1 : ℝ) < 1 + ψ₀)
    have h1 := hb y₀ (by rw [sub_zero, hy₀n]; exact hs₀δ) k
    rw [sub_zero] at h1
    have h2 := hgrow k
    rw [div_lt_iff₀ hs₀0] at hk
    linarith

end powerlib.Map
