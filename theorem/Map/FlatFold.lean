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
* `flatFold`, `flatFold_apply`, `norm_flatFold`, `contDiff_flatFold`, `flatFold_jet` (with
  `Map.expNegInvGlue_le_pow`).
* **`flat_fold_undecided`**: the jet of the identity to every order, `σ = −1` locally asymptotically
  stable, `σ = 1` unstable (the flat laws `Map.localAsymptoticStable_of_norm_eq_flat`,
  `Map.unstable_of_norm_eq_flat` of `theorem/Map/DegenerateFlip.lean`).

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
  rw [flatFold, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (one_add_mul_expNegInvGlue_nonneg hσ _)]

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
  have hψb := expNegInvGlue_le_pow N (sq_nonneg ‖y‖)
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
asymptotically stable while `r₁` is unstable (`Map.localAsymptoticStable_of_norm_eq_flat`,
`Map.unstable_of_norm_eq_flat`). -/
@[tmio T, powerlib_foundation] theorem flat_fold_undecided :
    (∀ (σ : ℝ) (n : ℕ∞), ContDiff ℝ n (flatFold σ)) ∧
    (∀ (σ : ℝ) (N : ℕ) (y : ℝ¹), ‖y‖ ≤ 1 →
      |flatFold σ y 0 - y 0| ≤ |σ| * N.factorial * |y 0| ^ N) ∧
    LocalAsymptoticStable (flatFold (-1)) 0 ∧ Unstable (flatFold 1) 0 := by
  refine ⟨contDiff_flatFold, flatFold_jet,
    localAsymptoticStable_of_norm_eq_flat fun y => ?_,
    unstable_of_norm_eq_flat one_pos fun y => ?_⟩
  · rw [norm_flatFold (by norm_num)]; ring
  · rw [norm_flatFold (by norm_num)]; ring

end powerlib.Map
