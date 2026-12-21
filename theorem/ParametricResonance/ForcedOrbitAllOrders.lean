import theorem.ParametricResonance.BlockAllOrders
import theorem.ParametricResonance.BlockRemainderThird
import theorem.ParametricResonance.ForcedOrbitSecond

/-! # The forced orbit at every order: monodromies of power series in `ε`

`ForcedOrbitThird.orbit_boundary_third` decides the forced orbit on the degenerate first-order
boundary `Δ = 0` by the sign of `Δ₃`; `Δ = Δ₃ = 0` needs the next order, and an order-by-order chain
never ends. `CriticalBranch.branch_verdict` closes such chains for block monodromies analytic in
`ε`, and `theorem/ParametricResonance/BlockAllOrders.lean` supplies the analyticity when the
standard form is linear in `ε` (`ż = εF(t) z`). The variational equation along a forced orbit is
not linear in `ε`: for an analytic field and an analytic orbit its coefficient is a power series
`A + ε A₁(t) + ε² A₂(t) + ⋯`. This file proves that the monodromy of such a system is analytic and
carries the every-order verdict to the forced orbit at level L1.

* Power series (`seriesCoeff`, `seriesDeriv`, `seriesCoeff_regular`, `norm_seriesCoeff_le`,
  `transition_series`, `monodromy_series_analytic`): for `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`, `Fₙ` continuous,
  `‖Fₙ(t)‖ ≤ C rⁿ`, the coefficients `Z₀ = I`, `Zₙ₊₁(t) = ∑_{k ≤ n} ∫₀ᵗ F_k Z_{n−k}` satisfy
  `‖Zₙ(t)‖ ≤ ‖I‖ qⁿ` for `|t| ≤ T + 1`, `q = r + C(T + 1) + 1`; for `|ε| q < 1` the series
  `∑ εⁿ Zₙ(t)` is differentiable termwise, solves the equation (Cauchy product) and is the
  transition matrix (uniqueness, LeanForControl `stateTransitionMatrix_mul_unique`); every entry
  of the monodromy is analytic at `ε = 0` with Taylor coefficients `Zₙ(T)` (`tc_of_tsum_local`,
  `CriticalBranch.tc_of_tsum` for a finite radius).
* Frames (`seriesFrameCoeff`, `seriesKappa`, `series_frame_family`, `seriesKappa_low`,
  `frame_series_all_orders`, `frame_series_flat`): `diag(−I, E) Φ_ε(T)` is analytic with
  coefficients `diag(−I, E) Zₙ(T)`, `Z₁ = ∫₀ᵀ F₀`, `Z₂ = RemainderThird.secondData F₀ F₁ T`,
  `Z₃ = RemainderThird.thirdData F₀ F₁ F₂ T`; on the first-order boundary the first nonvanishing
  `κₖ` decides (`κₖ < 0` all multipliers inside the unit circle, `κₖ > 0` one outside), a flat `κ`
  gives the exact multiplier `−1`; `κ₁ = mixedDet(F̄₀₁₁, effSecond F₀ T E + (∫₀ᵀ F₁)₁₁)/tr F̄₀₁₁`
  and, if it vanishes, `κ₂ = frameThirdR F₀ F₁ F₂ T E/(T tr F̄₀₁₁)`.
* Physical coordinates and the forced orbit (`physSeries`, `physical_series_frame`,
  `physical_series_all_orders`, `physSeries_kappa_low`, `orbit_all_orders`): the variational
  matrix `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` in modal coordinates is the frame
  monodromy of `∑ₙ εⁿ⁺¹ Fₙ` with `F₀ = BlockAveraging.Fzc …`, `Fₙ₊₁ = Ψ⁻¹(Q Rₙ P)Ψ`; on the
  boundary `|λ₁| = |g/2|`, `Re λ₁ < 0` the first nonvanishing `κₖ` decides for every forced orbit
  whose variational matrix is this series, with `κ₁ = −Δ/(2σ)` and, on `Δ = 0`,
  `κ₂ = −Δ₃/(2σT)` (`σ = −Re λ₁`, `Δ = ForcedOrbitSecond.orbitMixed … R₀`,
  `Δ₃ = RemainderThird.physThird … R₀ R₁`): the verdicts of
  `ForcedOrbitSecond.orbit_boundary_floquet` and `ForcedOrbitThird.orbit_boundary_third` are the
  first two steps, and `Δ = Δ₃ = 0` is decided by the next nonvanishing coefficient.

Scope.
* Generic: matrices on a finite index type with the operator `L∞` norm; coefficient series with a
  geometric bound `‖Fₙ(t)‖ ≤ C rⁿ` uniform in `t` (convergence for `|ε| < 1/q`); frame and physical
  statements under the hypotheses of `BlockAllOrders.frame_all_orders` and
  `ForcedOrbitThird.orbit_boundary_third` (real modal coordinates, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`,
  the first-order boundary); verdicts for all sufficiently small `ε > 0`.
* Level L1: the hypothesis is the expansion of the variational matrix along the forced orbits
  (data analytic in `ε`). For a field analytic at the equilibrium it holds
  (`ForcedOrbitAnalytic.jacobian_series`, the analytic implicit function theorem on bounded
  continuous functions), and the level L0 statement is `SmoothAllOrders.smooth_orbit_all_orders`;
  for merely smooth data the Taylor coefficients do not decide
  (`CriticalBranch.smooth_flat_counterexample`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/ForcedOrbitThirdOrder.lean` (Scope:
"`Δ = Δ₃ = 0` (fourth order)") and of `theorem/ParametricResonance/SmoothForcedOrbitThird.lean`
("`Δ₃ = 0` is not decided"); the wave-10 report of this library; analytic dependence of the
monodromy on a parameter (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*), the reduction process (Kato, *Perturbation Theory for Linear Operators*, Ch. II);
`CriticalBranch.branch_verdict`, `CriticalBranch.branch_flat`, `CriticalBranch.kappaCoeff_low`,
`CriticalBranch.effCoeff_one`, `CriticalBranch.effCoeff_two`, `BlockAllOrders.frame_family`,
`BlockAveraging.transition_fullN`, `BlockAveraging.transition_conj`, Mathlib
`hasDerivAt_tsum_of_isPreconnected`, `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`,
`FormalMultilinearSeries.hasFPowerSeriesOnBall`, `eq_of_has_deriv_right_eq`.

Results.
* `seriesCoeff`, `seriesDeriv`, `seriesCoeff_zero`, `seriesCoeff_succ`, `seriesCoeff_regular`,
  `picard_entry`, `geom_sum_le`, `norm_seriesCoeff_le`, `transition_series`, `tc_of_tsum_local`,
  `monodromy_series_analytic` — the transition matrix of a power series in `ε`.
* `seriesFrameCoeff`, `seriesKappa`, `series_frame_family`, `seriesKappa_low`,
  `frame_series_all_orders`, `frame_series_flat` — frame monodromies at every order;
  `eff_empty`, `seriesDeriv_empty` — without a stable block (`Fₘ = Zₘ₊₁(T)`, `Zₙ₊₁'` entrywise).
* `physSeries`, `physSeries_regular`, `physical_series_frame`, `physical_series_all_orders`,
  `physSeries_kappa_low`, `orbit_all_orders` — physical coordinates and the forced orbit (level L1).

Corrections.
None: an extension (every order of `ForcedOrbitSecond.orbit_boundary_floquet` and
`ForcedOrbitThird.orbit_boundary_third`, and of `BlockAllOrders.frame_all_orders` to standard
forms that are power series in `ε`).

Family and connection conclusions.
None: static evidence on linear periodic systems and periodically forced ODEs (Floquet
multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.SeriesAllOrders

open Matrix Filter Topology Set Finset
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open CriticalBranch

/-! ## The transition matrix of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z` is a power series in `ε` -/

section Series

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Taylor coefficients of the transition matrix of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`:
`Z₀ = I`, `Zₙ₊₁(t) = ∑_{k ≤ n} ∫₀ᵗ F_k Z_{n−k}`. -/
def seriesCoeff (F : ℕ → ℝ → Matrix X X ℝ) : ℕ → ℝ → Matrix X X ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => ∑ k : Fin (n + 1), ∫ s in (0 : ℝ)..t, F k s * seriesCoeff F (n - k) s
termination_by n => n
decreasing_by all_goals (have := k.isLt; omega)

/-- Their derivatives: `Z₀' = 0`, `Zₙ₊₁'(t) = ∑_{k ≤ n} F_k(t) Z_{n−k}(t)`. -/
def seriesDeriv (F : ℕ → ℝ → Matrix X X ℝ) : ℕ → ℝ → Matrix X X ℝ
  | 0 => fun _ => 0
  | n + 1 => fun t => ∑ k : Fin (n + 1), F k t * seriesCoeff F (n - k) t

@[tmio T, powerlib_foundation] theorem seriesCoeff_zero (F : ℕ → ℝ → Matrix X X ℝ) (t : ℝ) :
    seriesCoeff F 0 t = 1 := by
  rw [seriesCoeff]

@[tmio T, powerlib_foundation] theorem seriesCoeff_succ (F : ℕ → ℝ → Matrix X X ℝ) (n : ℕ)
    (t : ℝ) : seriesCoeff F (n + 1) t =
      ∑ k : Fin (n + 1), ∫ s in (0 : ℝ)..t, F k s * seriesCoeff F (n - k) s := by
  rw [seriesCoeff]

/-- The coefficients are continuous and differentiable, `Zₙ' = seriesDeriv`. -/
@[tmio T, powerlib_foundation] theorem seriesCoeff_regular {F : ℕ → ℝ → Matrix X X ℝ}
    (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (seriesCoeff F n) ∧ ∀ t, HasDerivAt (seriesCoeff F n) (seriesDeriv F n t) t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · refine ⟨?_, fun t => ?_⟩
      · have e : seriesCoeff F 0 = fun _ => 1 := funext (seriesCoeff_zero F)
        rw [e]; exact continuous_const
      · have e : seriesCoeff F 0 = fun _ => 1 := funext (seriesCoeff_zero F)
        rw [e, seriesDeriv]; exact hasDerivAt_const t _
    · have hc : ∀ k : Fin (n + 1), Continuous (fun s => F k s * seriesCoeff F (n - k) s) :=
        fun k => (hF k).mul (ih (n - k) (by omega)).1
      have e : seriesCoeff F (n + 1) = fun t =>
          ∑ k : Fin (n + 1), ∫ s in (0 : ℝ)..t, F k s * seriesCoeff F (n - k) s :=
        funext (seriesCoeff_succ F n)
      have hd : ∀ t, HasDerivAt (seriesCoeff F (n + 1)) (seriesDeriv F (n + 1) t) t := by
        intro t
        rw [e, seriesDeriv]
        exact HasDerivAt.fun_sum fun k _ => ((hc k).integral_hasStrictDerivAt 0 t).hasDerivAt
      exact ⟨continuous_iff_continuousAt.2 fun t => (hd t).continuousAt, hd⟩

/-- One step of the Picard recursion, entrywise: a function with the derivative of the entry of
`Zₙ₊₁` on `[0, T]` that vanishes at `0` is that entry on `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem picard_entry {F : ℕ → ℝ → Matrix X X ℝ}
    (hF : ∀ n, Continuous (F n)) (n : ℕ) {T : ℝ}
    (i j : X) {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hg' : ∀ s ∈ Icc 0 T, seriesDeriv F (n + 1) s i j = g' s) :
    ∀ t ∈ Icc 0 T, seriesCoeff F (n + 1) t i j = g t := by
  set φ : Matrix X X ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j) with hφ
  obtain ⟨-, hd⟩ := seriesCoeff_regular hF (n + 1)
  have hf : ∀ s, HasDerivAt (fun t => seriesCoeff F (n + 1) t i j)
      (seriesDeriv F (n + 1) s i j) s := fun s => φ.hasFDerivAt.comp_hasDerivAt s (hd s)
  have hf0 : seriesCoeff F (n + 1) 0 i j = 0 := by
    rw [seriesCoeff_succ]
    simp
  have hfc : Continuous fun t => seriesCoeff F (n + 1) t i j :=
    continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  exact eq_of_has_deriv_right_eq (fun s _ => (hf s).hasDerivWithinAt)
    (fun s hs => by rw [hg' s (Ico_subset_Icc_self hs)]; exact (hg s).hasDerivWithinAt)
    hfc.continuousOn hgc.continuousOn (by rw [hf0, h0])

/-- `Σ_{k ≤ n} r^k q^{n−k} ≤ q^{n+1}` for `0 ≤ r`, `r + 1 ≤ q`. -/
@[tmio T, powerlib_foundation] theorem geom_sum_le {r q : ℝ} (hr : 0 ≤ r) (hq : r + 1 ≤ q)
    (n : ℕ) : ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k) ≤ q ^ (n + 1) := by
  have h := geom_sum₂_mul r q (n + 1)
  have hq0 : 0 ≤ q := by linarith
  have hs : 0 ≤ ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k) :=
    Finset.sum_nonneg fun k _ => by positivity
  have e : ∀ k ∈ range (n + 1), r ^ k * q ^ (n + 1 - 1 - k) = r ^ k * q ^ (n - k) :=
    fun k _ => by rw [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl e] at h
  have hr1 : 0 ≤ r ^ (n + 1) := by positivity
  nlinarith

/-- **The coefficients grow at most geometrically.** If `‖Fₙ(t)‖ ≤ C rⁿ` for all `n`, `t`, then
`‖Zₙ(t)‖ ≤ ‖I‖ qⁿ` for `|t| ≤ L`, `q = r + C L + 1`, and `‖Zₙ₊₁'(t)‖ ≤ ‖I‖ C qⁿ⁺¹` there. -/
@[tmio T, powerlib_foundation] theorem norm_seriesCoeff_le {F : ℕ → ℝ → Matrix X X ℝ}
    {C r L : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) :
    (∀ n t, |t| ≤ L → ‖seriesCoeff F n t‖ ≤ ‖(1 : Matrix X X ℝ)‖ * (r + C * L + 1) ^ n) ∧
      ∀ n t, |t| ≤ L → ‖seriesDeriv F (n + 1) t‖ ≤
        ‖(1 : Matrix X X ℝ)‖ * C * (r + C * L + 1) ^ (n + 1) := by
  set q := r + C * L + 1 with hq
  have hq1 : r + 1 ≤ q := by rw [hq]; nlinarith
  have hq0 : 0 ≤ q := by linarith
  have hI := norm_nonneg (1 : Matrix X X ℝ)
  have hZ : ∀ n t, |t| ≤ L → ‖seriesCoeff F n t‖ ≤ ‖(1 : Matrix X X ℝ)‖ * q ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      rcases n with _ | n
      · rw [seriesCoeff_zero, pow_zero, mul_one]
      · rw [seriesCoeff_succ]
        have hk : ∀ k : Fin (n + 1), ‖∫ s in (0 : ℝ)..t, F k s * seriesCoeff F (n - k) s‖ ≤
            L * (C * (r ^ (k : ℕ) * q ^ (n - k))) * ‖(1 : Matrix X X ℝ)‖ := by
          intro k
          have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖F k s * seriesCoeff F (n - k) s‖ ≤
              C * r ^ (k : ℕ) * (‖(1 : Matrix X X ℝ)‖ * q ^ (n - k)) := by
            intro s hs
            have hsL : |s| ≤ L := by
              have h1 := Set.uIoc_subset_uIcc hs
              rw [Set.mem_uIcc] at h1
              rcases h1 with h1 | h1 <;>
                · rw [abs_le] at ht ⊢; constructor <;> linarith [h1.1, h1.2, ht.1, ht.2]
            refine (norm_mul_le _ _).trans (mul_le_mul (hFb k s) (ih (n - k) (by omega) s hsL)
              (norm_nonneg _) (by positivity))
          refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
          rw [sub_zero]
          have : C * r ^ (k : ℕ) * (‖(1 : Matrix X X ℝ)‖ * q ^ (n - k)) * |t| ≤
              C * r ^ (k : ℕ) * (‖(1 : Matrix X X ℝ)‖ * q ^ (n - k)) * L :=
            mul_le_mul_of_nonneg_left ht (by positivity)
          nlinarith
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
        have hsum : ∑ k : Fin (n + 1), L * (C * (r ^ (k : ℕ) * q ^ (n - k))) *
            ‖(1 : Matrix X X ℝ)‖ = L * C * ‖(1 : Matrix X X ℝ)‖ *
              ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => L * (C * (r ^ k * q ^ (n - k))) *
            ‖(1 : Matrix X X ℝ)‖), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]
        have hs0 : 0 ≤ ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k) :=
          Finset.sum_nonneg fun k _ => by positivity
        have hgeo : (q - r) * ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k) ≤ q ^ (n + 1) := by
          have h := geom_sum₂_mul r q (n + 1)
          have e : ∀ k ∈ range (n + 1), r ^ k * q ^ (n + 1 - 1 - k) = r ^ k * q ^ (n - k) :=
            fun k _ => by rw [Nat.add_sub_cancel]
          rw [Finset.sum_congr rfl e] at h
          have hr1 : 0 ≤ r ^ (n + 1) := by positivity
          nlinarith
        have hLCr : L * C ≤ q - r := by rw [hq]; linarith
        calc L * C * ‖(1 : Matrix X X ℝ)‖ * ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k)
            = ‖(1 : Matrix X X ℝ)‖ * (L * C * ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k)) := by
              ring
          _ ≤ ‖(1 : Matrix X X ℝ)‖ * ((q - r) * ∑ k ∈ range (n + 1), r ^ k * q ^ (n - k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLCr hs0) hI
          _ ≤ ‖(1 : Matrix X X ℝ)‖ * q ^ (n + 1) := mul_le_mul_of_nonneg_left hgeo hI
  refine ⟨hZ, fun n t ht => ?_⟩
  rw [seriesDeriv]
  have hk : ∀ k : Fin (n + 1), ‖F k t * seriesCoeff F (n - k) t‖ ≤
      ‖(1 : Matrix X X ℝ)‖ * C * (r ^ (k : ℕ) * q ^ (n - k)) := fun k =>
    (norm_mul_le _ _).trans ((mul_le_mul (hFb k t) (hZ (n - k) t ht) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖(1 : Matrix X X ℝ)‖ * C * (r ^ k * q ^ (n - k))),
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_sum_le hr hq1 n) (by positivity)

/-- **The transition matrix of a power series in `ε`.** Let `Fₙ` be continuous with
`‖Fₙ(t)‖ ≤ C rⁿ` (`C, r ≥ 0`), `T ≥ 0`, `q = r + C(T + 1) + 1` and `|ε| q < 1`. Then the coefficient
`A_ε(t) = ∑ₙ εⁿ⁺¹ Fₙ(t)` converges and the transition matrix of `ż = A_ε(t) z` over `[0, T]` is
`Φ_ε(T) = ∑ₙ εⁿ Zₙ(T)` (`Zₙ = seriesCoeff F n`): the series `S(t) = ∑ εⁿ Zₙ(t)` is differentiable
termwise with `S' = A_ε S` (Cauchy product), `S(0) = I`, and solutions are unique. -/
@[tmio T, powerlib_foundation] theorem transition_series {F : ℕ → ℝ → Matrix X X ℝ}
    (hF : ∀ n, Continuous (F n)) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ}
    (hε : |ε| * (r + C * (T + 1) + 1) < 1) :
    Periodic.transition (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0 =
      ∑' n, ε ^ n • seriesCoeff F n T := by
  set q := r + C * (T + 1) + 1 with hq
  set L := T + 1 with hL
  have hL0 : 0 ≤ L := by linarith
  have hq1 : r + 1 ≤ q := by rw [hq]; nlinarith
  set x := |ε| * q with hx
  have hx0 : 0 ≤ x := by positivity
  have hrq : |ε| * r ≤ x := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
  obtain ⟨hZ, hZ'⟩ := norm_seriesCoeff_le (L := L) hC hr hL0 hFb
  have hI := norm_nonneg (1 : Matrix X X ℝ)
  have hgeo : Summable fun n : ℕ => x ^ n := summable_geometric_of_lt_one hx0 hε
  -- the coefficient
  have hAb : ∀ n t, ‖ε ^ (n + 1) • F n t‖ ≤ C * |ε| * x ^ n := fun n t => by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    calc |ε| ^ (n + 1) * ‖F n t‖ ≤ |ε| ^ (n + 1) * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hFb n t) (by positivity)
      _ = C * |ε| * (|ε| * r) ^ n := by ring
      _ ≤ C * |ε| * x ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrq n) (by positivity)
  have hAs : Summable fun n : ℕ => C * |ε| * x ^ n := hgeo.mul_left _
  have hFc : ∀ n, Continuous (fun t => ε ^ (n + 1) • F n t) := fun n =>
    (hF n).const_smul (ε ^ (n + 1))
  have hAc : Continuous (fun t => ∑' n, ε ^ (n + 1) • F n t) := continuous_tsum hFc hAs hAb
  have hAM : ∀ t, ‖∑' n, ε ^ (n + 1) • F n t‖ ≤ ∑' n, C * |ε| * x ^ n := fun t =>
    tsum_of_norm_bounded hAs.hasSum (hAb · t)
  -- the series of the coefficients and of their derivatives
  have hSb : ∀ n t, |t| ≤ L → ‖ε ^ n • seriesCoeff F n t‖ ≤ ‖(1 : Matrix X X ℝ)‖ * x ^ n :=
    fun n t ht => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, hx, mul_pow]
      calc |ε| ^ n * ‖seriesCoeff F n t‖ ≤ |ε| ^ n * (‖(1 : Matrix X X ℝ)‖ * q ^ n) :=
            mul_le_mul_of_nonneg_left (hZ n t ht) (by positivity)
        _ = ‖(1 : Matrix X X ℝ)‖ * (|ε| ^ n * q ^ n) := by ring
  have hDb : ∀ n t, |t| ≤ L → ‖ε ^ n • seriesDeriv F n t‖ ≤ ‖(1 : Matrix X X ℝ)‖ * C * x ^ n :=
    fun n t ht => by
      rcases n with _ | n
      · rw [seriesDeriv]; simp; positivity
      · rw [norm_smul, norm_pow, Real.norm_eq_abs, hx, mul_pow]
        calc |ε| ^ (n + 1) * ‖seriesDeriv F (n + 1) t‖ ≤
              |ε| ^ (n + 1) * (‖(1 : Matrix X X ℝ)‖ * C * q ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (hZ' n t ht) (by positivity)
          _ = ‖(1 : Matrix X X ℝ)‖ * C * (|ε| ^ (n + 1) * q ^ (n + 1)) := by ring
  set U : Set ℝ := Set.Ioo (-1) (T + 1) with hU
  have hUL : ∀ t ∈ U, |t| ≤ L := fun t ht => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hS : ∀ t ∈ U, HasDerivAt (fun t => ∑' n, ε ^ n • seriesCoeff F n t)
      (∑' n, ε ^ n • seriesDeriv F n t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected (u := fun n => ‖(1 : Matrix X X ℝ)‖ * C * x ^ n)
      (hgeo.mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ((seriesCoeff_regular hF n).2 y).const_smul (ε ^ n))
      (fun n y hy => hDb n y (hUL y hy)) (y₀ := 0) (by constructor <;> linarith)
      (Summable.of_norm_bounded (hgeo.mul_left ‖(1 : Matrix X X ℝ)‖)
        fun n => hSb n 0 (by rw [abs_zero]; exact hL0)) ht
  -- the derivative of the series is `A_ε S` (Cauchy product)
  have hprod : ∀ t, |t| ≤ L → (∑' n, ε ^ n • seriesDeriv F n t) =
      (∑' n, ε ^ (n + 1) • F n t) * ∑' n, ε ^ n • seriesCoeff F n t := by
    intro t ht
    have hs1 : Summable fun n => ‖ε ^ (n + 1) • F n t‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hAb · t) hAs
    have hs2 : Summable fun n => ‖ε ^ n • seriesCoeff F n t‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hSb · t ht)
        (hgeo.mul_left ‖(1 : Matrix X X ℝ)‖)
    have hcp : (∑' n, ε ^ (n + 1) • F n t) * (∑' n, ε ^ n • seriesCoeff F n t) =
        ∑' n, ∑ kl ∈ antidiagonal n,
          (ε ^ (kl.1 + 1) • F kl.1 t) * (ε ^ kl.2 • seriesCoeff F kl.2 t) :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
    rw [hcp]
    have hsD : Summable fun n => ε ^ n • seriesDeriv F n t :=
      Summable.of_norm_bounded ((hgeo.mul_left ‖(1 : Matrix X X ℝ)‖).mul_left C |>.congr
        fun n => by ring) (hDb · t ht)
    rw [hsD.tsum_eq_zero_add]
    rw [seriesDeriv, smul_zero, zero_add]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, seriesDeriv, Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range (fun k => (ε ^ ((k, n - k).1 + 1) • F (k, n - k).1 t) *
        (ε ^ (k, n - k).2 • seriesCoeff F (k, n - k).2 t))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    have hk := k.isLt
    congr 2
    omega
  -- the series solves the equation on `[0, T]` and starts at `I`
  have hcurve : IsIntegralCurveOn (fun t => ∑' n, ε ^ n • seriesCoeff F n t)
      (Periodic.matField (fun t => ∑' n, ε ^ (n + 1) • F n t)) (Set.uIcc 0 T) := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have htU : t ∈ U := by rw [hU]; constructor <;> linarith [ht.1, ht.2]
    have h := (hS t htU).hasDerivWithinAt (s := Set.uIcc 0 T)
    rw [hprod t (hUL t htU)] at h
    exact h
  have hS0 : (∑' n, ε ^ n • seriesCoeff F n 0) = 1 := by
    rw [tsum_eq_single 0]
    · rw [pow_zero, one_smul, seriesCoeff_zero]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [seriesCoeff_succ]
      simp
  have hcont : ContinuousOn (fun t => ∑' n, ε ^ n • seriesCoeff F n t) (Set.uIcc 0 T) :=
    fun t ht => by
      rw [Set.uIcc_of_le hT] at ht
      have htU : t ∈ U := by rw [hU]; constructor <;> linarith [ht.1, ht.2]
      exact (hS t htU).continuousAt.continuousWithinAt
  have huniq := LinearSystems.stateTransitionMatrix_mul_unique hAc (fun s _ => hAM s)
    (∑' n, ε ^ n • seriesCoeff F n 0)
    (hcurve.isIntegralSolution (hAc.continuousOn.mul hcont)) hcont T Set.right_mem_uIcc
  rw [hS0, Matrix.mul_one] at huniq
  exact huniq.symm

/-- **A power series with a positive radius is analytic with these Taylor coefficients.** If
`∑ |cₙ| rⁿ < ∞` for `0 ≤ r < ρ` and `g(ε) = ∑ cₙ εⁿ` for `|ε| < ρ`, then `g` is analytic at `0`
and `tc g n = cₙ` (`CriticalBranch.tc_of_tsum` for a finite radius). -/
@[tmio T, powerlib_foundation] theorem tc_of_tsum_local {c : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ r : ℝ, 0 ≤ r → r < ρ → Summable fun n => |c n| * r ^ n) {g : ℝ → ℝ}
    (hg : ∀ ε, |ε| < ρ → g ε = ∑' n, c n * ε ^ n) : AnalyticAt ℝ g 0 ∧ ∀ n, tc g n = c n := by
  set p := FormalMultilinearSeries.ofScalars ℝ c with hpdef
  have hr2 : (ρ / 2).toNNReal ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    have h := hc (ρ / 2) (by positivity) (by linarith)
    simpa [hpdef, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ (by positivity :
      (0 : ℝ) ≤ ρ / 2)] using h
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simp; positivity) hr2
  have hball := p.hasFPowerSeriesOnBall hpos
  have hev : p.sum =ᶠ[𝓝 0] g := by
    have hmem : Metric.ball (0 : ℝ) ρ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hρ
    filter_upwards [hmem] with ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    rw [hg ε hε, FormalMultilinearSeries.sum]
    refine tsum_congr fun n => ?_
    rw [hpdef, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hp : HasFPowerSeriesAt g p 0 := hball.hasFPowerSeriesAt.congr hev
  refine ⟨⟨p, hp⟩, fun n => ?_⟩
  have h2 := (AnalyticAt.hasFPowerSeriesAt ⟨p, hp⟩ : HasFPowerSeriesAt g
    (FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n g 0 / n.factorial)) 0)
  have h3 := hp.eq_formalMultilinearSeries h2
  rw [hpdef] at h3
  have h4 := FormalMultilinearSeries.ofScalars_series_injective ℝ (E := ℝ) h3
  exact (congrFun h4 n).symm

/-- **The monodromy of a power series in `ε` is analytic.** Under the hypotheses of
`transition_series`, every entry of `ε ↦ Φ_ε(T)`, the monodromy of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`, is
analytic at `ε = 0`, with Taylor coefficients the entries of `Zₙ(T) = seriesCoeff F n T`
(radius at least `1/q`, `q = r + C(T + 1) + 1`). -/
@[tmio T, powerlib_foundation] theorem monodromy_series_analytic {F : ℕ → ℝ → Matrix X X ℝ}
    (hF : ∀ n, Continuous (F n)) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) {T : ℝ} (hT : 0 ≤ T) (i j : X) :
    AnalyticAt ℝ (fun ε : ℝ => Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0 i j)
        0 ∧
      ∀ n, tc (fun ε : ℝ => Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0 i j) n =
        seriesCoeff F n T i j := by
  set q := r + C * (T + 1) + 1 with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith
  obtain ⟨hZ, -⟩ := norm_seriesCoeff_le (L := T + 1) hC hr (by linarith) hFb
  have hTL : |T| ≤ T + 1 := by rw [abs_of_nonneg hT]; linarith
  have hcb : ∀ n, |seriesCoeff F n T i j| ≤ ‖(1 : Matrix X X ℝ)‖ * q ^ n := fun n =>
    (LTI.abs_entry_le_norm _ i j).trans (hZ n T hTL)
  refine tc_of_tsum_local (ρ := q⁻¹) (inv_pos.mpr hq0) (fun ρ' h0 h1 => ?_) (fun ε hε => ?_)
  · have hx : ρ' * q < 1 := by
      have := mul_lt_mul_of_pos_right h1 hq0
      rwa [inv_mul_cancel₀ hq0.ne'] at this
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hx).mul_left ‖(1 : Matrix X X ℝ)‖)
    calc |seriesCoeff F n T i j| * ρ' ^ n ≤ ‖(1 : Matrix X X ℝ)‖ * q ^ n * ρ' ^ n :=
          mul_le_mul_of_nonneg_right (hcb n) (by positivity)
      _ = ‖(1 : Matrix X X ℝ)‖ * (ρ' * q) ^ n := by rw [mul_pow, mul_assoc, mul_comm (q ^ n)]
  · have hεq : |ε| * q < 1 := by
      have := mul_lt_mul_of_pos_right hε hq0
      rwa [inv_mul_cancel₀ hq0.ne'] at this
    rw [Periodic.monodromy, zero_add, transition_series hF hC hr hFb hT hεq]
    have hs : Summable fun n => ε ^ n • seriesCoeff F n T := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hεq).mul_left
        ‖(1 : Matrix X X ℝ)‖) fun n => ?_
      rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_pow]
      calc |ε| ^ n * ‖seriesCoeff F n T‖ ≤ |ε| ^ n * (‖(1 : Matrix X X ℝ)‖ * q ^ n) :=
            mul_le_mul_of_nonneg_left (hZ n T hTL) (by positivity)
        _ = ‖(1 : Matrix X X ℝ)‖ * (|ε| ^ n * q ^ n) := by ring
    set φ : Matrix X X ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j) with hφ
    have h := φ.map_tsum hs
    have e : ∀ M : Matrix X X ℝ, φ M = M i j := fun M => rfl
    simp only [e] at h
    rw [h]
    refine tsum_congr fun n => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]

end Series

/-! ## Frame monodromies of power series at every order -/

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open Boundary (mixedDet secondTerm)
open ThirdOrder (thirdTerm)
open RemainderThird (mixTerm secondData thirdData frameThirdR effThirdR)

/-- The Taylor coefficients `diag(−I, E) Zₙ(T)` of a frame monodromy `diag(−I, E) Φ_ε(T)` of a
power series `∑ₙ εⁿ⁺¹ Fₙ`. -/
def seriesFrameCoeff (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ)
    (n : ℕ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (-1) 0 0 E * seriesCoeff F n T

/-- The Taylor coefficients `κₖ` of the critical exponent of such a frame monodromy
(`CriticalBranch.kappaCoeff` of the effective coefficients of `seriesFrameCoeff`). -/
def seriesKappa (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ)
    (k : ℕ) : ℝ :=
  kappaCoeff (fun k => (effCoeff (seriesFrameCoeff F T E) k).trace)
    (detCoeff (effCoeff (seriesFrameCoeff F T E))) k

/-- **The frame family of a power series is analytic**, with Taylor coefficients
`seriesFrameCoeff F T E` and value `diag(−I, E)` at `ε = 0`. -/
@[tmio T, powerlib_foundation] theorem series_frame_family
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : ∀ n, Continuous (F n)) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) {T : ℝ} (hT : 0 ≤ T)
    (E : Matrix Y Y ℝ) :
    (∀ i j, AnalyticAt ℝ (fun ε : ℝ => (fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0 :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) i j) 0) ∧
    (∀ n, mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0) n = seriesFrameCoeff F T E n) ∧
    fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, (0 : ℝ) ^ (n + 1) • F n t) T 0 =
      fromBlocks (-1) 0 0 E := by
  have hz := fun i j => (monodromy_series_analytic hF hC hr hFb hT i j).1
  have hD : ∀ i j, AnalyticAt ℝ (fun _ : ℝ => (fromBlocks (-1) 0 0 E :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) i j) 0 := fun i j => analyticAt_const
  have hmz : ∀ n, mtc (fun ε => Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0) n =
      seriesCoeff F n T := fun n => by
    ext i j; exact (monodromy_series_analytic hF hC hr hFb hT i j).2 n
  have hmtc : ∀ n, mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0) n =
        seriesFrameCoeff F T E n := by
    intro n
    rw [mtc_mul (f := fun _ => fromBlocks (-1) 0 0 E) hD hz, Finset.sum_eq_single 0]
    · rw [mtc_const, ite_eq_left rfl, Nat.sub_zero, hmz, seriesFrameCoeff]
    · intro i _ hi
      rw [mtc_const, ite_eq_right hi, Matrix.zero_mul]
    · intro h; simp at h
  refine ⟨analyticAt_mul_entry (f := fun _ => fromBlocks (-1) 0 0 E) hD hz, hmtc, ?_⟩
  have h := hmtc 0
  rw [mtc_zero, seriesFrameCoeff, seriesCoeff_zero, Matrix.mul_one] at h
  exact h

@[tmio T, powerlib_foundation] private theorem seriesCoeff_one
    (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) :
    seriesCoeff F 1 t = ∫ s in (0 : ℝ)..t, F 0 s := by
  rw [seriesCoeff_succ, Fin.sum_univ_one]
  simp [seriesCoeff_zero]

@[tmio T, powerlib_foundation] private theorem seriesCoeff_two
    (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) :
    seriesCoeff F 2 t = secondData (F 0) (F 1) t := by
  rw [seriesCoeff_succ, Fin.sum_univ_two, secondData, secondTerm]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, seriesCoeff_zero,
    Matrix.mul_one, seriesCoeff_one]

@[tmio T, powerlib_foundation] private theorem seriesCoeff_three
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : ∀ n, Continuous (F n)) (t : ℝ) :
    seriesCoeff F 3 t = thirdData (F 0) (F 1) (F 2) t := by
  have hp : ∀ n, Continuous (fun r => ∫ u in (0 : ℝ)..r, F n u) := fun n =>
    intervalIntegral.continuous_primitive (fun a b => (hF n).intervalIntegrable a b) 0
  have h2c : Continuous (secondTerm (F 0)) := ThirdOrder.continuous_secondTerm (hF 0)
  rw [seriesCoeff_succ, Fin.sum_univ_three, thirdData, thirdTerm, mixTerm]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, seriesCoeff_zero,
    Matrix.mul_one, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, seriesCoeff_one,
    seriesCoeff_two F, secondData, Matrix.mul_add]
  have e1 : (∫ s in (0 : ℝ)..t, (F 0 s * secondTerm (F 0) s + F 0 s * ∫ u in (0 : ℝ)..s, F 1 u)) =
      (∫ s in (0 : ℝ)..t, F 0 s * secondTerm (F 0) s) +
        ∫ s in (0 : ℝ)..t, F 0 s * ∫ u in (0 : ℝ)..s, F 1 u :=
    intervalIntegral.integral_add (((hF 0).mul h2c).intervalIntegrable 0 t)
      (((hF 0).mul (hp 1)).intervalIntegrable 0 t)
  have e2 : (∫ s in (0 : ℝ)..t, (F 0 s * (∫ u in (0 : ℝ)..s, F 1 u) +
      F 1 s * ∫ u in (0 : ℝ)..s, F 0 u)) =
      (∫ s in (0 : ℝ)..t, F 0 s * ∫ u in (0 : ℝ)..s, F 1 u) +
        ∫ s in (0 : ℝ)..t, F 1 s * ∫ u in (0 : ℝ)..s, F 0 u :=
    intervalIntegral.integral_add (((hF 0).mul (hp 1)).intervalIntegrable 0 t)
      (((hF 1).mul (hp 0)).intervalIntegrable 0 t)
  rw [e1, e2]
  abel

/-- **The first coefficients of the critical exponent are the named quantities.** For `T ≠ 0`
and `tr F̄₀₁₁ ≠ 0` (`F̄₀ = (1/T)∫₀ᵀ F₀`): `κ₁ = mixedDet(F̄₀₁₁, N')/tr F̄₀₁₁` with
`N' = effSecond F₀ T E + (∫₀ᵀ F₁)₁₁` (the second-order quantity of
`RemainderSecond.frame_boundary_second` for `G = F₁`); if it vanishes,
`κ₂ = frameThirdR F₀ F₁ F₂ T E/(T tr F̄₀₁₁)` (the third-order quantity of
`RemainderThird.frame_boundary_thirdR` for `G = F₁`, `H = F₂`). -/
@[tmio T, powerlib_foundation] theorem seriesKappa_low
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : ∀ n, Continuous (F n)) {T : ℝ}
    (hT : T ≠ 0) (E : Matrix Y Y ℝ)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.trace ≠ 0) :
    effCoeff (seriesFrameCoeff F T E) 0 = T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁ ∧
    seriesKappa F T E 1 = mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁
      (BlockBoundary.effSecond (F 0) T E + (∫ t in (0 : ℝ)..T, F 1 t).toBlocks₁₁) /
        (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.trace ∧
    (mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁
        (BlockBoundary.effSecond (F 0) T E + (∫ t in (0 : ℝ)..T, F 1 t).toBlocks₁₁) = 0 →
      seriesKappa F T E 2 = frameThirdR (F 0) (F 1) (F 2) T E /
        (T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.trace)) := by
  set φ := seriesFrameCoeff F T E with hφ
  have hb : ∀ n, (φ n).toBlocks₁₁ = -(seriesCoeff F n T).toBlocks₁₁ ∧
      (φ n).toBlocks₁₂ = -(seriesCoeff F n T).toBlocks₁₂ ∧
      (φ n).toBlocks₂₁ = E * (seriesCoeff F n T).toBlocks₂₁ ∧
      (φ n).toBlocks₂₂ = E * (seriesCoeff F n T).toBlocks₂₂ := fun n => by
    rw [hφ, seriesFrameCoeff, BlockAveraging.fromBlocks_neg_one_mul]; simp
  have h00 : φ 0 = fromBlocks (-1) 0 0 E := by
    rw [hφ, seriesFrameCoeff, seriesCoeff_zero, Matrix.mul_one]
  have h0 : (φ 0).toBlocks₂₁ = 0 := by rw [h00]; simp
  have hE0 : (φ 0).toBlocks₂₂ = E := by rw [h00]; simp
  set Fb := T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t with hFb
  have hint : ∫ t in (0 : ℝ)..T, F 0 t = T • Fb := by
    rw [hFb, smul_smul, mul_inv_cancel₀ hT, one_smul]
  have e1 : seriesCoeff F 1 T = T • Fb := by rw [seriesCoeff_one, hint]
  obtain ⟨p1, q1, r1, s1⟩ := hb 1
  obtain ⟨p2, q2, r2, s2⟩ := hb 2
  obtain ⟨p3, -, -, -⟩ := hb 3
  rw [e1] at p1 q1 r1 s1
  rw [seriesCoeff_two F] at p2 q2 r2 s2
  rw [seriesCoeff_three hF] at p3
  have b11 : (T • Fb).toBlocks₁₁ = T • Fb.toBlocks₁₁ := by ext; rfl
  have b12 : (T • Fb).toBlocks₁₂ = T • Fb.toBlocks₁₂ := by ext; rfl
  have b21 : (T • Fb).toBlocks₂₁ = T • Fb.toBlocks₂₁ := by ext; rfl
  have b22 : (T • Fb).toBlocks₂₂ = T • Fb.toBlocks₂₂ := by ext; rfl
  have f0 : effCoeff φ 0 = T • Fb.toBlocks₁₁ := by
    rw [effCoeff_zero _ h0, p1, neg_neg, b11]
  have f1 : effCoeff φ 1 =
      BlockBoundary.effSecond (F 0) T E + (∫ t in (0 : ℝ)..T, F 1 t).toBlocks₁₁ := by
    rw [effCoeff_one _ h0, p2, q1, r1, hE0, ← RemainderThird.secondData_eff, ← hFb, b12, b21]
    simp only [neg_neg, Matrix.mul_smul]
  have f2 : effCoeff φ 2 = effThirdR (F 0) (F 1) (F 2) T E := by
    rw [effCoeff_two _ h0, p1, p3, q1, q2, r1, r2, hE0, s1, effThirdR, ← hFb, b11, b12, b21, b22]
    simp only [BlockDecoupling.effThird, neg_neg, Matrix.mul_smul, one_smul]
  have hτ : (effCoeff φ 0).trace = T * Fb.toBlocks₁₁.trace := by
    rw [f0, Matrix.trace_smul, smul_eq_mul]
  have hτ0 : (effCoeff φ 0).trace ≠ 0 := by rw [hτ]; exact mul_ne_zero hT htr
  obtain ⟨k1, k2, -⟩ := kappaCoeff_low (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) hτ0
  obtain ⟨-, d1, d2, -⟩ := detCoeff_low (effCoeff φ)
  have hmd : ∀ (c : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℝ), mixedDet (c • M) N = c * mixedDet M N :=
    fun c M N => by
      simp only [Boundary.mixedDet, Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul]; ring
  refine ⟨f0, ?_, fun h1 => ?_⟩
  · simp only [seriesKappa, ← hφ]
    rw [k1, d1, hτ, f0, f1, hmd, mul_div_mul_left _ _ hT]
  · have hd1 : detCoeff (effCoeff φ) 1 = 0 := by rw [d1, f0, f1, hmd, h1, mul_zero]
    simp only [seriesKappa, ← hφ]
    rw [k2 hd1, d2, hτ, f0, f1, f2, hmd, frameThirdR]

/-- **A frame monodromy of a power series at every order.** If, for `0 < ε ≤ ε₁`, the monodromy
of a system is `diag(−I, E) Φ_z(T)` (`Φ_z` the transition matrix of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`,
`Fₙ` continuous, `‖Fₙ(t)‖ ≤ C rⁿ`, `T > 0`), `ρ(E) < 1` and the mean critical block of `F₀` lies on
the first-order boundary (`det F̄₀₁₁ = 0 > tr F̄₀₁₁`), then the first nonvanishing coefficient
`κₖ = seriesKappa F T E k` of the critical exponent decides for all small `ε > 0`: `κₖ < 0` every
multiplier inside the unit circle, `κₖ > 0` a multiplier outside (`CriticalBranch.branch_verdict`
for the analytic family, `series_frame_family`). -/
@[tmio T, powerlib_foundation] theorem frame_series_all_orders
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : ∀ n, Continuous (F n)) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) {T ε₁ : ℝ} (hT : 0 < T)
    (hε₁ : 0 < ε₁) {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Φ ε =
      fromBlocks (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.trace < 0) {k : ℕ}
    (hk : ∀ j < k, seriesKappa F T E j = 0) :
    (seriesKappa F T E k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Φ ε).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < seriesKappa F T E k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  obtain ⟨hΨ, hmtc, hΨ0⟩ := series_frame_family hF hC hr hFb hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0) =
        seriesFrameCoeff F T E := funext hmtc
  have hf0 := (seriesKappa_low hF hT.ne' E htr.ne).1
  have hdet' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0)) 0).det = 0 := by
    rw [hφ, hf0, Matrix.det_smul, hdet, mul_zero]
  have htr' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0)) 0).trace < 0 := by
    rw [hφ, hf0, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hT htr
  have hv := branch_verdict hΨ hΨ0 hρ hdet' htr' (k := k) (by rw [hφ]; exact hk)
  rw [hφ] at hv
  have hfr : ∀ ε, 0 < ε → ε ≤ ε₁ → Φ ε = fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0 := fun ε h0 h1 => by
    rw [hmono ε h0 h1, BlockAveraging.fromBlocks_neg_one_mul]
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · filter_upwards [hv.1 hneg, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
    rw [hfr ε h0 h1.le]
    exact hε
  · filter_upwards [hv.2 hpos, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
    rw [hfr ε h0 h1.le]
    exact hε

/-- **A flat critical exponent.** Under the hypotheses of `frame_series_all_orders`, if every
`seriesKappa F T E k` vanishes, then for all small `ε > 0` the multiplier `−1` is exact
(`Φ(ε) v = −v` for a real `v ≠ 0`) and every multiplier has modulus `≤ 1`
(`CriticalBranch.branch_flat`). -/
@[tmio T, powerlib_foundation] theorem frame_series_flat
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : ∀ n, Continuous (F n)) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hFb : ∀ n t, ‖F n t‖ ≤ C * r ^ n) {T ε₁ : ℝ} (hT : 0 < T)
    (hε₁ : 0 < ε₁) {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Φ ε =
      fromBlocks (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F 0 t).toBlocks₁₁.trace < 0)
    (hflat : ∀ k, seriesKappa F T E k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ v : Fin 2 ⊕ Y → ℝ, v ≠ 0 ∧ Φ ε *ᵥ v = -v) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  obtain ⟨hΨ, hmtc, hΨ0⟩ := series_frame_family hF hC hr hFb hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0) =
        seriesFrameCoeff F T E := funext hmtc
  have hf0 := (seriesKappa_low hF hT.ne' E htr.ne).1
  have hdet' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0)) 0).det = 0 := by
    rw [hφ, hf0, Matrix.det_smul, hdet, mul_zero]
  have htr' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) T 0)) 0).trace < 0 := by
    rw [hφ, hf0, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hT htr
  have hv := branch_flat hΨ hΨ0 hρ hdet' htr' (by rw [hφ]; exact hflat)
  filter_upwards [hv, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
  rw [hmono ε h0 h1.le, ← BlockAveraging.fromBlocks_neg_one_mul]
  exact hε

/-- Without a stable block the effective coefficients of a frame monodromy are the Picard
coefficients: `Fₘ = Zₘ₊₁(T)`. -/
@[tmio T, powerlib_foundation] theorem eff_empty
    (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) (T : ℝ) (E : Matrix Empty Empty ℝ)
    (m : ℕ) : effCoeff (seriesFrameCoeff F T E) m = (seriesCoeff F (m + 1) T).toBlocks₁₁ := by
  have h0 : ∀ (A : Matrix (Fin 2) Empty ℝ) (B : Matrix Empty (Fin 2) ℝ), A * B = 0 := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  rw [effCoeff, CriticalBranch.critCoeff, seriesFrameCoeff, BlockAveraging.fromBlocks_neg_one_mul]
  simp [h0]

/-- Without a stable block the derivative of `Zₙ₊₁` on the critical block, entrywise:
`(Zₙ₊₁')ᵢⱼ = ∑_{k ≤ n} ∑ₗ (F_k)ᵢₗ (Z_{n−k})ₗⱼ`. -/
@[tmio T, powerlib_foundation] theorem seriesDeriv_empty
    (F : ℕ → ℝ → Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ) (n : ℕ) (s : ℝ) (i j : Fin 2) :
    seriesDeriv F (n + 1) s (Sum.inl i) (Sum.inl j) =
      ∑ k : Fin (n + 1), ∑ l : Fin 2,
        F k s (Sum.inl i) (Sum.inl l) * seriesCoeff F (n - k) s (Sum.inl l) (Sum.inl j) := by
  simp [seriesDeriv, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sum_type]

end Frame

/-! ## Physical coordinates -/

section Physical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Boundary (mixedDet)
open TwoToOne (left right)
open Transform (complexSymm)
open BlockAveraging (fullN Fzc Gzc Gz expS physJ physLeft physRight shiftRe shiftIm Psi PsiInv
  clampT)
open RemainderSecond (critIntegral frameConj)
open RemainderThird (physThird)

/-- The frame coefficients of the physical variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` in real modal coordinates: `F₀` the modal standard
form `Fzc 0 0 ω T A_s (Q A₁ P) (Q A₀' P)`, `Fₙ₊₁ = Ψ⁻¹ (Q Rₙ P) Ψ` (`RemainderSecond.frameConj`),
`T = 2π/ω`. -/
def physSeries (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (ω : ℝ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (R : ℕ → ℝ → Matrix X X ℝ) :
    ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ
  | 0 => Fzc 0 0 ω (2 * Real.pi / ω) As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)
  | n + 1 => frameConj ω (2 * Real.pi / ω) As (fun t => Q * R n t * P)

@[tmio T, powerlib_foundation] private theorem summable_series {R : ℕ → ℝ → Matrix X X ℝ}
    {C r ε : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hε : |ε| * r < 1) (t : ℝ) : Summable fun n => ε ^ n • R n t :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hε).mul_left C)
    fun n => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs]
      calc |ε| ^ n * ‖R n t‖ ≤ |ε| ^ n * (C * r ^ n) :=
            mul_le_mul_of_nonneg_left (hRb n t) (by positivity)
        _ = C * (|ε| * r) ^ n := by ring

set_option maxHeartbeats 2000000 in
/-- **Physical coordinates: the frame form of a power-series variational matrix.** For the
variational matrix `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`BlockAveraging.physJ`;
`Rₙ` continuous, `‖Rₙ(t)‖ ≤ C rⁿ`, `|ε| r < 1`) with real modal coordinates
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `T = 2π/ω`, the monodromy in modal coordinates is the
frame
monodromy `Q Φ P = diag(−I, e^{TA_s}) Φ_z(T)` of `ż = (∑ₙ εⁿ⁺¹ Fₙ(t)) z`,
`Fₙ = physSeries P Q A_s ω A₀' A₁ R n`. -/
@[tmio T, powerlib_foundation] theorem physical_series_frame {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ} (hR : ∀ n, Continuous (R n)) {C r : ℝ}
    (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) {ε : ℝ} (hε : |ε| * r < 1) :
    Q * Periodic.monodromy (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε)
        (2 * Real.pi / ω) 0 * P =
      fromBlocks
        (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t)
          (2 * Real.pi / ω) 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t)
          (2 * Real.pi / ω) 0).toBlocks₁₂)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy
          (fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t)
          (2 * Real.pi / ω) 0).toBlocks₂₁)
        (expS As (2 * Real.pi / ω) * (Periodic.monodromy
          (fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t)
          (2 * Real.pi / ω) 0).toBlocks₂₂) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  set B := Q * A0' * P with hB
  set Rm : ℝ → ℝ → Matrix X X ℝ := fun ε t => ∑' n, ε ^ n • R n t with hRm
  have hRc : Continuous (Rm ε) := by
    refine continuous_tsum (u := fun n => C * (|ε| * r) ^ n) (fun n => (hR n).const_smul (ε ^ n))
      ((summable_geometric_of_lt_one (by positivity) hε).mul_left C) fun n t => ?_
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    calc |ε| ^ n * ‖R n t‖ ≤ |ε| ^ n * (C * r ^ n) :=
          mul_le_mul_of_nonneg_left (hRb n t) (by positivity)
      _ = C * (|ε| * r) ^ n := by ring
  have hQR : Continuous (fun t => Q * Rm ε t * P) :=
    (continuous_const.matrix_mul hRc).matrix_mul continuous_const
  have hpsiT : Psi ω As T = fromBlocks (-1) 0 0 (expS As T) := by
    have h : ω * T / 2 = Real.pi := by rw [hTdef]; field_simp
    rw [Psi, h, Transform.rot_pi]
  have hfun : physJ A0c A0' A1 Rm ω ε =
      fun t => P * fullN 0 0 ω As Am B (fun ε t => Q * Rm ε t * P) ε t * Q :=
    funext fun t => BlockAveraging.physJ_eq hPQ hA0 A0' A1 _ ε t
  have hQPM : ∀ M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ, Q * (P * M * Q) * P = M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP,
      Matrix.mul_one]
  have hmono : Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) T 0 =
      P * Periodic.monodromy (fullN 0 0 ω As Am B (fun ε t => Q * Rm ε t * P) ε) T 0 * Q := by
    simp only [Periodic.monodromy, zero_add]
    rw [hfun]
    exact BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ _ _ hQR)
      hPQ hQP hT.le
  -- the frame coefficient is the power series of `physSeries`
  have hfz : (fun t => ε • (Fzc 0 0 ω T As Am B t + ε • Gzc ω T As (fun ε t => Q * Rm ε t * P) ε t))
      =
      fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t := by
    funext t
    set c := clampT T t
    set L : Matrix X X ℝ →L[ℝ] Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => ε ^ 2 • (PsiInv ω As c * (Q * M * P) * Psi ω As c)
          map_add' := fun M N => by
            simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun a M => by
            simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm a] } with hL
    have hsR := summable_series hr hRb hε c
    have hmap : L (∑' n, ε ^ n • R n c) = ∑' n, L (ε ^ n • R n c) := L.map_tsum hsR
    have hLapp : ∀ M, L M = ε ^ 2 • (PsiInv ω As c * (Q * M * P) * Psi ω As c) := fun M => rfl
    have hsum2 : Summable fun n => ε ^ (n + 2) • physSeries P Q As ω A0' A1 R (n + 1) t := by
      have e : ∀ n, ε ^ (n + 2) • physSeries P Q As ω A0' A1 R (n + 1) t = L (ε ^ n • R n c) :=
        fun n => by
          rw [hLapp, physSeries, frameConj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, pow_add, mul_comm]
      simp only [e]
      exact L.summable hsR
    have hsum1 : Summable fun n => ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t :=
      (summable_nat_add_iff 1).mp (by simpa using hsum2)
    rw [hsum1.tsum_eq_zero_add]
    simp only [zero_add, pow_one]
    rw [physSeries, smul_add, smul_smul, ← pow_two]
    congr 1
    rw [Gzc, Gz]
    have e2 : ∀ n, ε ^ (n + 1 + 1) • physSeries P Q As ω A0' A1 R (n + 1) t =
        L (ε ^ n • R n c) := fun n => by
      rw [hLapp, physSeries, frameConj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, ← pow_add, show n + 1 + 1 = 2 + n by ring]
    simp only [e2]
    rw [← hmap, hLapp]
  rw [hmono, hQPM, Periodic.monodromy, zero_add, BlockAveraging.transition_fullN 0 0 ω hT.le As
    Am B _ ε hQR, hfz, hpsiT]
  set Φ := Periodic.transition (fun t => ∑' n, ε ^ (n + 1) • physSeries P Q As ω A0' A1 R n t) T 0
    with hΦ
  rw [Periodic.monodromy, zero_add, ← hΦ, ← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

/-- The physical frame coefficients are continuous with a geometric bound. -/
@[tmio T, powerlib_foundation] theorem physSeries_regular {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ}
    (hR : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) :
    (∀ n, Continuous (physSeries P Q As ω A0' A1 R n)) ∧ ∃ C', 0 ≤ C' ∧
      ∀ n t, ‖physSeries P Q As ω A0' A1 R n t‖ ≤ C' * max r 1 ^ n := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  have hQRP : ∀ n, Continuous (fun t => Q * R n t * P) := fun n =>
    (continuous_const.matrix_mul (hR n)).matrix_mul continuous_const
  refine ⟨fun n => ?_, max MF (CP * (‖Q‖ * C * ‖P‖) * CP), by positivity, fun n t => ?_⟩
  · rcases n with _ | n
    · exact BlockAveraging.continuous_Fzc 0 0 ω T As _ _
    · exact RemainderSecond.continuous_frameConj ω T As (hQRP n)
  · have hr1 : 1 ≤ max r 1 := le_max_right _ _
    rcases n with _ | n
    · rw [pow_zero, mul_one]
      exact (hMF t).trans (le_max_left _ _)
    · have hb : ∀ s ∈ Set.Icc 0 T, ‖Q * R n s * P‖ ≤ ‖Q‖ * C * ‖P‖ * r ^ n := fun s _ =>
        calc ‖Q * R n s * P‖ ≤ ‖Q‖ * ‖R n s‖ * ‖P‖ :=
              (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ ‖Q‖ * (C * r ^ n) * ‖P‖ := by gcongr; exact hRb n s
          _ = ‖Q‖ * C * ‖P‖ * r ^ n := by ring
      have h := RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP hb t
      have hrn : r ^ n ≤ max r 1 ^ (n + 1) :=
        (pow_le_pow_left₀ hr (le_max_left r 1) n).trans
          (pow_le_pow_right₀ hr1 (Nat.le_succ n))
      calc ‖physSeries P Q As ω A0' A1 R (n + 1) t‖ ≤ CP * (‖Q‖ * C * ‖P‖ * r ^ n) * CP := h
        _ = CP * (‖Q‖ * C * ‖P‖) * CP * r ^ n := by ring
        _ ≤ max MF (CP * (‖Q‖ * C * ‖P‖) * CP) * max r 1 ^ (n + 1) :=
            mul_le_mul (le_max_right _ _) hrn (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
/-- **Physical coordinates at every order.** For the variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`Rₙ` continuous, `‖Rₙ(t)‖ ≤ C rⁿ`: data
analytic in `ε`) with real modal coordinates `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`,
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`, on the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`: the
monodromy is analytic in `ε` and the first nonvanishing coefficient
`κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ R) T e^{TA_s} k` of its critical exponent decides
for all small `ε > 0` — `κₖ < 0` every Floquet multiplier inside the unit circle, `κₖ > 0`
Floquet instability (`frame_series_all_orders`, `physical_series_frame`). -/
@[tmio T, powerlib_foundation] theorem physical_series_all_orders {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ} (hR : ∀ n, Continuous (R n)) {C r : ℝ}
    (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {k : ℕ}
    (hk : ∀ j < k, seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
      (expS As (2 * Real.pi / ω)) j = 0) :
    (seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) k <
        0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε) (2 * Real.pi / ω)) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨hFc, C', hC', hFb⟩ := physSeries_regular hω P Q As A0' A1 hR hr hRb
  set ε₁ := 1 / (2 * (r + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hεr : ∀ ε, 0 < ε → ε ≤ ε₁ → |ε| * r < 1 := fun ε h0 h1 => by
    rw [abs_of_pos h0]
    have : ε * (2 * (r + 1)) ≤ 1 := by
      rw [hε₁, le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj P Q A0'
  have hpump := BlockAveraging.pump_conj P Q A1
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hre : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re = shiftRe B := by
    rw [hshift]; simp
  have hn : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      shiftRe B ^ 2 + shiftIm B ^ 2 := by
    rw [hshift, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hF11 : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁ =
      slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
        (Element.pump Am.toBlocks₁₁ left right / 2) :=
    BlockAveraging.average_toBlocks₁₁ 0 0 hω As Am B
  have hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.det = 0 := by
    rw [hF11, det_slowFlowMatrix, hpump, ← hb, hn]; ring
  have htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.trace < 0 := by
    rw [hF11, trace_slowFlowMatrix, ← hre]; linarith
  have hv := frame_series_all_orders (Φ := fun ε => Q * Periodic.monodromy
      (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε) T 0 * P) hFc hC'
    (by positivity : (0 : ℝ) ≤ max r 1) hFb hT hε₁0 hρ
    (fun ε h0 h1 => physical_series_frame hω hPQ hQP As hA0 A0' A1 hR hr hRb (hεr ε h0 h1))
    hdet htr hk
  have hPQM : ∀ M : Matrix X X ℝ, M = P * (Q * M * P) * Q := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · filter_upwards [hv.1 hneg] with ε hε
    intro μ v hv0 hμ
    rw [hPQM (Periodic.monodromy _ T 0)] at hμ
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hPQ hQP hv0 hμ
    exact hε μ _ hw hw'
  · filter_upwards [hv.2 hpos] with ε hε
    obtain ⟨ρ, hρ', hn1⟩ := hε
    refine ⟨ρ, ?_, hn1⟩
    rw [hPQM (Periodic.monodromy _ T 0)]
    exact (Set.ext_iff.1 (BlockAveraging.spectrum_conj hPQ hQP _) _).2 hρ'

/-- **The first coefficients in physical coordinates are `Δ` and `Δ₃`.** Under the hypotheses of
`physical_series_all_orders` (`σ = −Re λ₁ > 0`, `T = 2π/ω`):
`κ₁ = −orbitMixed P Q A_s ω A₀' A₁ R₀/(2σ)` (`Δ` of `ForcedOrbitSecond.orbit_boundary_floquet` with
`A₂ = R₀`), and if `Δ = 0`, `κ₂ = −physThird P Q A_s ω A₀' A₁ R₀ R₁/(2σT)` (`Δ₃` of
`ForcedOrbitThird.orbit_boundary_third` with `A₃ = R₁`): the every-order verdict extends the
second- and third-order ones (`κ₁ < 0 ⟺ Δ > 0`, `κ₂ < 0 ⟺ Δ₃ > 0`). -/
@[tmio T, powerlib_foundation] theorem physSeries_kappa_low {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ}
    (hR : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0) :
    seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) 1 =
      -(ForcedOrbitSecond.orbitMixed P Q As ω A0' A1 (R 0) /
        (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)) ∧
    (ForcedOrbitSecond.orbitMixed P Q As ω A0' A1 (R 0) = 0 →
      seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
          (expS As (2 * Real.pi / ω)) 2 =
        -(physThird P Q As ω A0' A1 (R 0) (R 1) /
          (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re *
            (2 * Real.pi / ω)))) := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨hFc, -⟩ := physSeries_regular hω P Q As A0' A1 hR hr hRb
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj P Q A0'
  have hpump := BlockAveraging.pump_conj P Q A1
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hre : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re = shiftRe B := by
    rw [hshift]; simp
  have him : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im = shiftIm B := by
    rw [hshift]; simp
  have hF11 : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁ =
      slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
        (Element.pump Am.toBlocks₁₁ left right / 2) :=
    BlockAveraging.average_toBlocks₁₁ 0 0 hω As Am B
  have htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.trace =
      2 * (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re := by
    rw [hF11, trace_slowFlowMatrix, hre]; ring
  have htr0 : (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁.trace ≠ 0 := by
    rw [htr]; linarith
  obtain ⟨-, k1, k2⟩ := seriesKappa_low hFc hT.ne' (expS As T) htr0
  have hQR : Continuous (fun t => Q * R 0 t * P) :=
    (continuous_const.matrix_mul (hR 0)).matrix_mul continuous_const
  have hG11 := RemainderSecond.integral_frameConj_toBlocks₁₁ ω hT.le As hQR
  have hmix : mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁
      (BlockBoundary.effSecond (physSeries P Q As ω A0' A1 R 0) T (expS As T) +
        (∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 1 t).toBlocks₁₁) =
      ForcedOrbitSecond.orbitMixed P Q As ω A0' A1 (R 0) := by
    have hMeq : slowFlowMatrix (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
        (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im)
        (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2) =
        slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
          (Element.pump Am.toBlocks₁₁ left right / 2) := by
      rw [hre, him, hpump, zero_sub, zero_sub]
    rw [ForcedOrbitSecond.orbitMixed, hMeq, ← hF11, ← hG11]
    rfl
  have hσ : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re ≠ 0 := hs.ne
  refine ⟨?_, fun h0 => ?_⟩
  · rw [k1, hmix, htr]
    field_simp
  · have h1 : mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 0 t).toBlocks₁₁
        (BlockBoundary.effSecond (physSeries P Q As ω A0' A1 R 0) T (expS As T) +
          (∫ t in (0 : ℝ)..T, physSeries P Q As ω A0' A1 R 1 t).toBlocks₁₁) = 0 := by
      rw [hmix, h0]
    rw [k2 h1, htr]
    have hfr : RemainderThird.frameThirdR (physSeries P Q As ω A0' A1 R 0)
        (physSeries P Q As ω A0' A1 R 1) (physSeries P Q As ω A0' A1 R 2) T (expS As T) =
        physThird P Q As ω A0' A1 (R 0) (R 1) := rfl
    rw [hfr]
    field_simp

/-- **The forced orbit at every order, level L1.** Let the variational matrix `J_ε(t, y(t))` of
every small forced orbit `y` (`T = 2π/ω`-periodic, `‖y‖ ≤ cε`, solving `ẏ = f_ε(t, y)`) be, for
`0 < ε ≤ ε₁`, the power series `A + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`Rₙ` continuous,
`‖Rₙ(t)‖ ≤ C rⁿ`: the data of an analytic field and an analytic orbit), with real modal coordinates
of `A`, `ρ(e^{TA_s}) < 1`, on the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`. Then the
first nonvanishing `κₖ = seriesKappa (physSeries P Q A_s ω A₀' A₁ R) T e^{TA_s} k` decides for all
small `ε > 0`: `κₖ < 0` every Floquet multiplier of the variational equation inside the unit
circle, `κₖ > 0` Floquet instability; `κ₁ = −Δ/(2σ)` and, on `Δ = 0`, `κ₂ = −Δ₃/(2σT)`
(`physSeries_kappa_low`). -/
@[tmio T, powerlib_foundation] theorem orbit_all_orders {A : Matrix X X ℝ} {ω : ℝ} (hω : 0 < ω)
    {f : ℝ → ℝ → (X → ℝ) → X → ℝ} {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {c ε₁ : ℝ}
    (hε₁ : 0 < ε₁) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ} (hR : ∀ n, Continuous (R n)) {C r : ℝ}
    (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hJ : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (f ε t (y t)) t) →
      ∀ t, Jf ε t (y t) = physJ A A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {k : ℕ}
    (hk : ∀ j < k, seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
      (expS As (2 * Real.pi / ω)) j = 0) :
    (seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) k <
        0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (f ε t (y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => Jf ε t (y t)) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (f ε t (y t)) t) →
        Periodic.FloquetUnstable (fun t => Jf ε t (y t)) (2 * Real.pi / ω)) := by
  have hv := physical_series_all_orders hω hPQ hQP As hA0 A0' A1 hR hr hRb hs hb hρ hk
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · filter_upwards [hv.1 hneg, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [funext (hJ ε h0 h1.le y hy1 hy2 hy3)]
    exact hε
  · filter_upwards [hv.2 hpos, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [funext (hJ ε h0 h1.le y hy1 hy2 hy3)]
    exact hε

end Physical

end powerlib.ParametricResonance.SeriesAllOrders
