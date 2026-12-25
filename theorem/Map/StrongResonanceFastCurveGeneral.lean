import theorem.Map.StrongResonanceFastCurveChart
import theorem.Periodic.FlipReduction

/-! # Strong resonance `1:4`: the fourth iterate and the invariance of the fast curve

For the general remainder (no rectification of the fast set by `U`), the fast curve `φ` of
`resonance14_fast_curve` is studied through the fourth iterate `F⁴`, which is tangent to the
identity to third order since `μ⁴ = 1`.

* **`fourth_iterate_cubic`**: under the hypotheses of `resonance14_fast_curve` that involve no
  signs, `cplx (F⁴ x) = cplx x + 4 μ̄ (c w² w̄ + d w̄³) + O(‖x‖⁴)` (`w = cplx x`) and
  `F⁴ x − x = O(‖x‖³)`. No smoothness of `F` or `U` is used: the cubic part of `nf14` is
  rotation-covariant (`nfCubic_rot`: `N₃ (ν w) = ν N₃ (w)` for `ν̄ = ν³`, `ν⁴ = 1`), so the four
  cubic contributions add up, and `U − cplx` is Lipschitz with constant `O(‖x‖)`.
* **`resonance14_chart`**: for `F` of class `Cⁿ⁺³` and a fast direction `ζ`,
  `cplx (F⁴ (r ζ (1 + iu))) = ζ ((r + r³ α) + i (r u + r³ β₁))` with `α`, `β₁` of class `Cⁿ`
  (`StrongResonanceFastCurveChart.blowup_chart_form`), and on `r = 0`, with `A = μ̄ c = p + iq`,
  `α (0, u) = 8p − 8p u² − 16 q u`, `β₁ (0, u) = 16 q u² − 8 p u + 8 p u³`.
* **`resonance14_fast_curve_invariant`**: the fast curve (put `= 0` at `0`) is continuous on
  `[0, r₁)`, `α (0, 0) = 8 Re A < 0`, `β₁ (0, 0) = 0`, `∂ᵤβ₁ (0, 0) = −8 Re A`, and near `0`
  `φ (ρ) (1 + r² α) = φ r + r² β₁` at `(r, φ r)`, `ρ = r + r³ α ∈ (0, r)`: fast points stay fast
  under `F⁴` (the criterion is a tail property of the orbit) and the segment meets the fast set
  only at `φ`.

Scope.
* The setting of `resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`); for the chart, `F`
  of class `Cⁿ⁺³`; no smoothness of `U`.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (the chart of the general remainder); Kuznetsov, *Elements of Applied
Bifurcation Theory* (3rd ed.), §9.5.4 (the `1:4` normal form and its fourth iterate).

Results.
* `nfCubic`, `nfQuintic`, `nf14_split`, `nfCubic_rot`, `nfCubic_real_mul`, `norm_nfCubic_le`,
  `norm_nfQuintic_le`, `norm_nfCubic_sub_le` — the cubic and quintic parts of `nf14`.
* `isBigO_mul_pow` (private) — big-O bookkeeping (with
  `Periodic.FlipReduction.isBigO_norm_pow_of_le`).
* **`fourth_iterate_cubic`** — the fourth iterate.
* `contDiff_iterate'`, `zero_of_cube_bound` (private), `ofCplx_cplx'`.
* **`resonance14_chart`** — the chart of `F⁴`.
* **`resonance14_fast_curve_invariant`** — the invariance of the fast curve in the chart.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurve.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics

namespace powerlib.Map.StrongResonanceFastCurveGeneral

open Filter Topology ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve
  StrongResonanceFastCurveChart
open Periodic.FlipReduction (isBigO_norm_pow_of_le)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The cubic part of the normal form -/

/-- The cubic part `c w² w̄ + d w̄³` of `nf14`. -/
def nfCubic (c d w : ℂ) : ℂ := c * w ^ 2 * conj w + d * conj w ^ 3

/-- The quintic part `c₂ w³ w̄² + e₁ w w̄⁴ + e₀ w⁵` of `nf14`. -/
def nfQuintic (c₂ e₁ e₀ w : ℂ) : ℂ := c₂ * w ^ 3 * conj w ^ 2 + e₁ * w * conj w ^ 4 + e₀ * w ^ 5

@[tmio T, powerlib_foundation] theorem nf14_split (μ c d c₂ e₁ e₀ w : ℂ) :
    nf14 μ c d c₂ e₁ e₀ w = μ * w + nfCubic c d w + nfQuintic c₂ e₁ e₀ w := by
  unfold nf14 nfCubic nfQuintic; ring

/-- Rotation covariance: `nfCubic (ν w) = ν nfCubic w` when `ν̄ = ν³` and `ν⁴ = 1`. -/
@[tmio T, powerlib_foundation] theorem nfCubic_rot {ν : ℂ} (hνc : conj ν = ν ^ 3)
    (hν4 : ν ^ 4 = 1) (c d w : ℂ) : nfCubic c d (ν * w) = ν * nfCubic c d w := by
  unfold nfCubic
  rw [map_mul, hνc]
  linear_combination (c * w ^ 2 * conj w * ν + d * conj w ^ 3 * ν * (ν ^ 4 + 1)) * hν4

@[tmio T, powerlib_foundation] theorem nfCubic_real_mul (c d w : ℂ) (r : ℝ) :
    nfCubic c d ((r : ℂ) * w) = (r : ℂ) ^ 3 * nfCubic c d w := by
  unfold nfCubic; rw [map_mul, Complex.conj_ofReal]; ring

@[tmio T, powerlib_foundation] theorem norm_nfCubic_le (c d w : ℂ) :
    ‖nfCubic c d w‖ ≤ (‖c‖ + ‖d‖) * ‖w‖ ^ 3 := by
  unfold nfCubic
  calc ‖c * w ^ 2 * conj w + d * conj w ^ 3‖
      ≤ ‖c * w ^ 2 * conj w‖ + ‖d * conj w ^ 3‖ := norm_add_le _ _
    _ = (‖c‖ + ‖d‖) * ‖w‖ ^ 3 := by
      simp only [norm_mul, norm_pow, Complex.norm_conj]; ring

@[tmio T, powerlib_foundation] theorem norm_nfQuintic_le (c₂ e₁ e₀ w : ℂ) :
    ‖nfQuintic c₂ e₁ e₀ w‖ ≤ (‖c₂‖ + ‖e₁‖ + ‖e₀‖) * ‖w‖ ^ 5 := by
  unfold nfQuintic
  calc ‖c₂ * w ^ 3 * conj w ^ 2 + e₁ * w * conj w ^ 4 + e₀ * w ^ 5‖
      ≤ ‖c₂ * w ^ 3 * conj w ^ 2‖ + ‖e₁ * w * conj w ^ 4‖ + ‖e₀ * w ^ 5‖ := norm_add₃_le
    _ = (‖c₂‖ + ‖e₁‖ + ‖e₀‖) * ‖w‖ ^ 5 := by
      simp only [norm_mul, norm_pow, Complex.norm_conj]; ring

/-- The cubic part is locally Lipschitz with constant `O(‖a‖² + ‖b‖²)`. -/
@[tmio T, powerlib_foundation] theorem norm_nfCubic_sub_le (c d a b : ℂ) :
    ‖nfCubic c d a - nfCubic c d b‖ ≤ (2 * ‖c‖ + ‖d‖) * ((‖a‖ + ‖b‖) ^ 2 * ‖a - b‖) := by
  have e : nfCubic c d a - nfCubic c d b = c * ((a - b) * (a + b) * conj a + b ^ 2 * conj (a - b)) +
      d * (conj (a - b) * (conj a ^ 2 + conj a * conj b + conj b ^ 2)) := by
    unfold nfCubic; rw [map_sub]; ring
  rw [e]
  set S := ‖a‖ + ‖b‖
  set D := ‖a - b‖
  have ha : ‖a‖ ≤ S := le_add_of_nonneg_right (norm_nonneg b)
  have hb : ‖b‖ ≤ S := le_add_of_nonneg_left (norm_nonneg a)
  have hS : 0 ≤ S := add_nonneg (norm_nonneg a) (norm_nonneg b)
  have hD : 0 ≤ D := norm_nonneg _
  have h1 : ‖(a - b) * (a + b) * conj a + b ^ 2 * conj (a - b)‖ ≤ 2 * (S ^ 2 * D) := by
    calc _ ≤ ‖(a - b) * (a + b) * conj a‖ + ‖b ^ 2 * conj (a - b)‖ := norm_add_le _ _
      _ = D * ‖a + b‖ * ‖a‖ + ‖b‖ ^ 2 * D := by
          simp only [norm_mul, norm_pow, Complex.norm_conj, D]
      _ ≤ D * S * S + S ^ 2 * D := by
          gcongr
          · exact norm_add_le a b
      _ = 2 * (S ^ 2 * D) := by ring
  have h2 : ‖conj (a - b) * (conj a ^ 2 + conj a * conj b + conj b ^ 2)‖ ≤ S ^ 2 * D := by
    rw [norm_mul, Complex.norm_conj]
    have : ‖conj a ^ 2 + conj a * conj b + conj b ^ 2‖ ≤ S ^ 2 := by
      calc _ ≤ ‖conj a ^ 2 + conj a * conj b‖ + ‖conj b ^ 2‖ := norm_add_le _ _
        _ ≤ ‖conj a ^ 2‖ + ‖conj a * conj b‖ + ‖conj b ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_conj]
        _ ≤ S ^ 2 := by
            simp only [S]; nlinarith [norm_nonneg a, norm_nonneg b]
    calc D * _ ≤ D * S ^ 2 := mul_le_mul_of_nonneg_left this hD
      _ = S ^ 2 * D := by ring
  calc ‖c * _ + d * _‖ ≤ ‖c * ((a - b) * (a + b) * conj a + b ^ 2 * conj (a - b))‖ +
        ‖d * (conj (a - b) * (conj a ^ 2 + conj a * conj b + conj b ^ 2))‖ := norm_add_le _ _
    _ ≤ ‖c‖ * (2 * (S ^ 2 * D)) + ‖d‖ * (S ^ 2 * D) := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = (2 * ‖c‖ + ‖d‖) * (S ^ 2 * D) := by ring

/-! ### Big-O bookkeeping at `0` -/

@[tmio T, powerlib_foundation] private theorem isBigO_mul_pow {f g : ℝ² → ℝ} {a b : ℕ}
    (hf : f =O[𝓝 0] fun x => ‖x‖ ^ a) (hg : g =O[𝓝 0] fun x => ‖x‖ ^ b) :
    (fun x => f x * g x) =O[𝓝 0] fun x => ‖x‖ ^ (a + b) := by
  have := hf.mul hg
  simpa [pow_add] using this

/-- **The fourth iterate is the identity plus the averaged cubic term.** Under the hypotheses of
`resonance14_fast_curve` that do not involve signs (`μ⁴ = 1`, `U = cplx + O(‖x‖²)`,
`U ∘ F − nf14 ∘ U = O(‖x‖⁶)`, `F = O(‖x‖)`, `U − cplx` Lipschitz with constant `O(‖x‖)`):
`cplx (F⁴ x) = cplx x + 4 μ̄ (c w² w̄ + d w̄³) + O(‖x‖⁴)`, `w = cplx x`, and
`F⁴ x − x = O(‖x‖³)`. No smoothness of `F` or `U` is used. -/
@[tmio T, powerlib_foundation] theorem fourth_iterate_cubic {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) :
    (fun x => Map.cplx (F^[4] x) - Map.cplx x - 4 * conj μ * nfCubic c d (Map.cplx x)) =O[𝓝 0]
        (fun x => ‖x‖ ^ 4) ∧
      (fun x => F^[4] x - x) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
  have hμμ : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμc : conj μ = μ ^ 3 := by linear_combination -conj μ * h4 + μ ^ 3 * hμμ
  have hnorm : Tendsto (fun x : ℝ² => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℝ²))
  -- iterates
  have hit : ∀ j : ℕ, F^[j] =O[𝓝 0] (fun x => ‖x‖) ∧ Tendsto F^[j] (𝓝 0) (𝓝 0) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · exact (isBigO_norm_right.2 (isBigO_refl _ _))
      · exact tendsto_id
    | succ j ih =>
      have h1 : (F ∘ F^[j]) =O[𝓝 0] (fun x => ‖F^[j] x‖) := hFx.comp_tendsto ih.2
      have h2 : (F ∘ F^[j]) =O[𝓝 0] (fun x => ‖x‖) := h1.trans ih.1.norm_left
      rw [Function.iterate_succ']
      exact ⟨h2, h2.trans_tendsto hnorm⟩
  -- `U = O(‖x‖)`
  have hcplxO : (Map.cplx : ℝ² → ℂ) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [Map.norm_cplx])
  have hUO : U =O[𝓝 0] fun x => ‖x‖ := by
    have h := hUx.trans ((isBigO_norm_pow_of_le (E := ℝ²) (show 1 ≤ 2 by norm_num)).trans
      (by simpa using isBigO_refl (fun x : ℝ² => ‖x‖) (𝓝 0)))
    have := h.add hcplxO
    simpa using this
  set W : ℕ → ℝ² → ℂ := fun j x => U (F^[j] x) with hW
  have hWO : ∀ j, W j =O[𝓝 0] fun x => ‖x‖ := fun j =>
    (hUO.comp_tendsto (hit j).2).trans (hit j).1.norm_left
  set N3 : ℝ² → ℂ := fun x => nfCubic (c) d (W 0 x) with hN3
  have hN3O : N3 =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    have h : N3 =O[𝓝 0] fun x => ‖W 0 x‖ ^ 3 :=
      IsBigO.of_bound (‖c‖ + ‖d‖) (Eventually.of_forall fun x => by
        simpa using norm_nfCubic_le c d (W 0 x))
    exact h.trans ((hWO 0).norm_left.pow 3)
  -- the main induction
  set T : ℕ → ℝ² → ℂ := fun j x => W j x - μ ^ j * W 0 x - (j : ℂ) * μ ^ j * conj μ * N3 x
    with hT
  have hTO : ∀ j, T j =O[𝓝 0] fun x => ‖x‖ ^ 5 := by
    intro j
    induction j with
    | zero =>
      have : T 0 = fun _ => 0 := by funext x; simp [hT]
      rw [this]; exact isBigO_zero _ _
    | succ j ih =>
      -- the remainder along the orbit
      have hR : (fun x => U (F (F^[j] x)) - nf14 μ c d c₂ e₁ e₀ (W j x)) =O[𝓝 0]
          fun x => ‖x‖ ^ 5 := by
        have h1 := hD.comp_tendsto (hit j).2
        have h2 : (fun x => ‖F^[j] x‖ ^ 6) =O[𝓝 0] fun x => ‖x‖ ^ 6 := by
          have := (hit j).1.norm_left.pow 6
          simpa using this
        exact (h1.trans h2).trans (isBigO_norm_pow_of_le (E := ℝ²) (by norm_num))
      -- `ν = μʲ`
      have hνc : conj (μ ^ j) = (μ ^ j) ^ 3 := by
        rw [map_pow, hμc, ← pow_mul, ← pow_mul, mul_comm]
      have hν4 : (μ ^ j) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h4, one_pow]
      -- `W j − μʲ W 0 = O(‖x‖³)`
      have hdiff : (fun x => W j x - μ ^ j * W 0 x) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
        have h1 : (fun x => W j x - μ ^ j * W 0 x) =
            fun x => T j x + (j : ℂ) * μ ^ j * conj μ * N3 x := by
          funext x; simp only [hT]; ring
        rw [h1]
        exact (ih.trans (isBigO_norm_pow_of_le (E := ℝ²) (by norm_num))).add (hN3O.const_mul_left _)
      have hsum : (fun x => (‖W j x‖ + ‖μ ^ j * W 0 x‖) ^ 2) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
        have h1 : (fun x => ‖W j x‖ + ‖μ ^ j * W 0 x‖) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
          have := (hWO j).norm_left.add (((hWO 0).const_mul_left (μ ^ j)).norm_left)
          simpa using this
        have := h1.pow 2
        simpa [← pow_mul] using this
      have hbr : (fun x => nfCubic c d (W j x) - nfCubic c d (μ ^ j * W 0 x)) =O[𝓝 0]
          fun x => ‖x‖ ^ 5 := by
        have h1 : (fun x => nfCubic c d (W j x) - nfCubic c d (μ ^ j * W 0 x)) =O[𝓝 0]
            fun x => (‖W j x‖ + ‖μ ^ j * W 0 x‖) ^ 2 * ‖W j x - μ ^ j * W 0 x‖ :=
          IsBigO.of_bound (2 * ‖c‖ + ‖d‖) (Eventually.of_forall fun x => by
            have := norm_nfCubic_sub_le c d (W j x) (μ ^ j * W 0 x)
            refine this.trans (le_of_eq ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
        have h2 := isBigO_mul_pow hsum hdiff.norm_left
        exact h1.trans (by simpa using h2)
      have hq : (fun x => nfQuintic c₂ e₁ e₀ (W j x)) =O[𝓝 0] fun x => ‖x‖ ^ 5 := by
        have h : (fun x => nfQuintic c₂ e₁ e₀ (W j x)) =O[𝓝 0] fun x => ‖W j x‖ ^ 5 :=
          IsBigO.of_bound (‖c₂‖ + ‖e₁‖ + ‖e₀‖) (Eventually.of_forall fun x => by
            simpa using norm_nfQuintic_le c₂ e₁ e₀ (W j x))
        exact h.trans ((hWO j).norm_left.pow 5)
      have hid : T (j + 1) = fun x => μ * T j x +
          (nfCubic c d (W j x) - nfCubic c d (μ ^ j * W 0 x)) + nfQuintic c₂ e₁ e₀ (W j x) +
          (U (F (F^[j] x)) - nf14 μ c d c₂ e₁ e₀ (W j x)) := by
        funext x
        have hrot := nfCubic_rot hνc hν4 c d (W 0 x)
        have hWs : W (j + 1) x = U (F (F^[j] x)) := by
          simp only [hW, Function.iterate_succ_apply']
        simp only [hT, hWs, hN3, hrot, nf14_split]
        push_cast
        linear_combination (-(μ ^ j) * nfCubic c d (W 0 x)) * hμμ
      rw [hid]
      exact (((ih.const_mul_left μ).add hbr).add hq).add hR
  -- the fourth iterate
  set G := F^[4] with hG
  have hT4 : (fun x => W 4 x - W 0 x - 4 * conj μ * N3 x) =O[𝓝 0] fun x => ‖x‖ ^ 5 := by
    have : (fun x => W 4 x - W 0 x - 4 * conj μ * N3 x) = T 4 := by
      funext x; simp only [hT, h4]; push_cast; ring
    rw [this]; exact hTO 4
  have hW40 : (fun x => W 4 x - W 0 x) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    have h1 : (fun x => W 4 x - W 0 x) = fun x => (W 4 x - W 0 x - 4 * conj μ * N3 x) +
        4 * conj μ * N3 x := by funext x; ring
    rw [h1]
    exact (hT4.trans (isBigO_norm_pow_of_le (E := ℝ²) (by norm_num))).add (hN3O.const_mul_left _)
  obtain ⟨K, ρ, hρ, hUL'⟩ := hUL
  have hGt : Tendsto G (𝓝 0) (𝓝 0) := (hit 4).2
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖x‖ < ρ ∧ ‖G x‖ < ρ ∧ |K| * max ‖x‖ ‖G x‖ ≤ 1 / 2 := by
    have hm : Tendsto (fun x : ℝ² => |K| * max ‖x‖ ‖G x‖) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ² => max ‖x‖ ‖G x‖) (𝓝 0) (𝓝 (max 0 0)) :=
        hnorm.max (by simpa using hGt.norm)
      simpa using this.const_mul |K|
    filter_upwards [hnorm.eventually (gt_mem_nhds hρ),
      (by simpa using hGt.norm : Tendsto (fun x => ‖G x‖) (𝓝 0) (𝓝 0)).eventually
        (gt_mem_nhds hρ), hm.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))]
      with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- `D x = (U − cplx)(G x) − (U − cplx)(x)`
  set Dl : ℝ² → ℂ := fun x => (U (G x) - Map.cplx (G x)) - (U x - Map.cplx x) with hDl
  have hDle : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖Dl x‖ ≤ |K| * max ‖x‖ ‖G x‖ * ‖G x - x‖ := by
    filter_upwards [hev] with x hx
    refine (hUL' x (G x) hx.1 hx.2.1).trans ?_
    gcongr; exact le_abs_self K
  have hcp : ∀ x, Map.cplx (G x) - Map.cplx x = (W 4 x - W 0 x) - Dl x := fun x => by
    simp only [hDl, hW, hG, Function.iterate_zero, id]; ring
  have hGx : (fun x => G x - x) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    have h1 : (fun x => G x - x) =O[𝓝 0] fun x => W 4 x - W 0 x := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [hev, hDle] with x hx hD'
      have e : ‖G x - x‖ = ‖Map.cplx (G x) - Map.cplx x‖ := by
        rw [← Map.cplx_sub, Map.norm_cplx]
      have h2 : ‖G x - x‖ ≤ ‖W 4 x - W 0 x‖ + ‖Dl x‖ := by
        rw [e, hcp]; exact norm_sub_le _ _
      have h3 : |K| * max ‖x‖ ‖G x‖ * ‖G x - x‖ ≤ 1 / 2 * ‖G x - x‖ :=
        mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)
      linarith
    exact h1.trans hW40
  have hDO : Dl =O[𝓝 0] fun x => ‖x‖ ^ 4 := by
    have h1 : Dl =O[𝓝 0] fun x => max ‖x‖ ‖G x‖ * ‖G x - x‖ := by
      refine IsBigO.of_bound |K| ?_
      filter_upwards [hDle] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg _))
        (norm_nonneg _)), ← mul_assoc]
      exact hx
    have hmax : (fun x : ℝ² => max ‖x‖ ‖G x‖) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
      obtain ⟨C, hC⟩ := (hit 4).1.bound
      refine IsBigO.of_bound (max 1 C) ?_
      filter_upwards [hC] with x hx
      simp only [Real.norm_eq_abs, abs_norm, pow_one] at hx ⊢
      rw [abs_of_nonneg (le_max_of_le_left (norm_nonneg _))]
      exact max_le (by nlinarith [le_max_left 1 C, norm_nonneg x])
        (hx.trans (by nlinarith [le_max_right 1 C, norm_nonneg x]))
    exact h1.trans (by simpa using isBigO_mul_pow hmax hGx.norm_left)
  refine ⟨?_, hGx⟩
  have hW0c : (fun x => W 0 x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
    simpa [hW] using hUx
  have hN3c : (fun x => N3 x - nfCubic c d (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4 := by
    have h1 : (fun x => N3 x - nfCubic c d (Map.cplx x)) =O[𝓝 0]
        fun x => (‖W 0 x‖ + ‖Map.cplx x‖) ^ 2 * ‖W 0 x - Map.cplx x‖ :=
      IsBigO.of_bound (2 * ‖c‖ + ‖d‖) (Eventually.of_forall fun x => by
        have := norm_nfCubic_sub_le c d (W 0 x) (Map.cplx x)
        refine this.trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have hs : (fun x => (‖W 0 x‖ + ‖Map.cplx x‖) ^ 2) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
      have h : (fun x => ‖W 0 x‖ + ‖Map.cplx x‖) =O[𝓝 0] fun x => ‖x‖ ^ 1 := by
        have := (hWO 0).norm_left.add hcplxO.norm_left
        simpa using this
      simpa [← pow_mul] using h.pow 2
    exact h1.trans (by simpa using isBigO_mul_pow hs hW0c.norm_left)
  have hfin : (fun x => Map.cplx (G x) - Map.cplx x - 4 * conj μ * nfCubic c d (Map.cplx x)) =
      fun x => (W 4 x - W 0 x - 4 * conj μ * N3 x) +
        4 * conj μ * (N3 x - nfCubic c d (Map.cplx x)) - Dl x := by
    funext x; rw [hcp]; ring
  rw [hfin]
  exact ((hT4.trans (isBigO_norm_pow_of_le (E := ℝ²) (by norm_num))).add
    (hN3c.const_mul_left _)).sub hDO

/-! ### The blow-up chart of `F⁴` along a fast ray -/

@[tmio T, powerlib_foundation] private theorem contDiff_iterate' {f : ℝ² → ℝ²} {n : ℕ∞}
    (hf : ContDiff ℝ n f) (k : ℕ) : ContDiff ℝ n f^[k] := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih => rw [Function.iterate_succ']; exact hf.comp ih

@[tmio T, powerlib_foundation] private theorem zero_of_cube_bound {h : ℝ → ℂ}
    (hc : ContinuousAt h 0) (hb : (fun r : ℝ => (r : ℂ) ^ 3 * h r) =O[𝓝 0] fun r => r ^ 4) :
    h 0 = 0 := by
  obtain ⟨C, hC⟩ := hb.bound
  have hne : ∀ᶠ r in 𝓝[≠] (0:ℝ), ‖h r‖ ≤ C * |r| := by
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with r hr hr0
    have hr0' : 0 < |r| ^ 3 := pow_pos (abs_pos.2 hr0) 3
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hr
    have : |r| ^ 3 * ‖h r‖ ≤ |r| ^ 3 * (C * |r|) := by
      calc |r| ^ 3 * ‖h r‖ ≤ C * |r| ^ 4 := hr
        _ = |r| ^ 3 * (C * |r|) := by ring
    exact le_of_mul_le_mul_left this hr0'
  have h1 : Tendsto (fun r => ‖h r‖) (𝓝[≠] 0) (𝓝 ‖h 0‖) :=
    (hc.norm.tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ => C * |r|) (𝓝[≠] 0) (𝓝 (C * |(0:ℝ)|)) :=
    ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto h1 h2 hne
  simp at this
  exact norm_le_zero_iff.1 (by simpa using this)

@[tmio T, powerlib_foundation] theorem ofCplx_cplx' (x : ℝ²) : Map.ofCplx (Map.cplx x) = x := by
  have h : Map.cplx (Map.ofCplx (Map.cplx x)) = Map.cplx x := Map.cplx_ofCplx _
  have : ‖Map.ofCplx (Map.cplx x) - x‖ = 0 := by
    rw [← Map.norm_cplx, Map.cplx_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **The `1:4` chart.** For `F` of class `Cⁿ⁺³` (with the hypotheses of `fourth_iterate_cubic`)
and a fast direction `ζ` (`‖ζ‖ = 1`, `ζ̄⁴ d = μ² c̄`), the fourth iterate in polar-type
coordinates `r ζ (1 + iu)` is
`cplx (F⁴ (r ζ (1 + iu))) = ζ ((r + r³ α) + i (r u + r³ β₁))` with `α`, `β₁` of class `Cⁿ`,
and on `r = 0` (with `A = μ̄ c = p + iq`): `α (0, u) = 8p − 8p u² − 16 q u`,
`β₁ (0, u) = 16 q u² − 8 p u + 8 p u³`. -/
@[tmio T, powerlib_foundation] theorem resonance14_chart {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    {n : ℕ∞} (hF : ContDiff ℝ (n + 3) F) {ζ : ℂ} (hζn : ‖ζ‖ = 1)
    (hζ : conj ζ ^ 4 * d = μ ^ 2 * conj c) :
    ∃ α β₁ : ℝ × ℝ → ℝ, ContDiff ℝ n α ∧ ContDiff ℝ n β₁ ∧
      (∀ r u : ℝ, Map.cplx (F^[4] (Map.ofCplx ((r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I)))) =
        ζ * (((r + r ^ 3 * α (r, u) : ℝ) : ℂ) + ((r * u + r ^ 3 * β₁ (r, u) : ℝ) : ℂ) *
          Complex.I)) ∧
      (∀ u, α (0, u) = 8 * (conj μ * c).re - 8 * (conj μ * c).re * u ^ 2 -
        16 * (conj μ * c).im * u) ∧
      (∀ u, β₁ (0, u) = 16 * (conj μ * c).im * u ^ 2 - 8 * (conj μ * c).re * u +
        8 * (conj μ * c).re * u ^ 3) := by
  obtain ⟨hcub, hGx⟩ := fourth_iterate_cubic hμ h4 hUx hD hFx hUL
  have hμμ : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hζζ : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  set G := F^[4] with hG
  have hGc : ContDiff ℝ (n + 3) G := contDiff_iterate' hF 4
  have hbd : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : ℝ², ‖x‖ < ρ → ‖G x - x‖ ≤ C * ‖x‖ ^ 3 := by
    obtain ⟨C, hC⟩ := hGx.bound
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hC
    refine ⟨C, ε, hε, fun x hx => ?_⟩
    have := hball (show dist x 0 < ε by simpa using hx)
    simpa using this
  obtain ⟨γ, hγ, hγe⟩ := blowup_chart_form ζ hGc hbd
  -- the value of `γ` on `r = 0`
  have hγ0 : ∀ u : ℝ, γ (0, u) = 4 * conj μ * nfCubic c d (ζ * (1 + (u : ℂ) * Complex.I)) := by
    intro u
    set w : ℂ := ζ * (1 + (u : ℂ) * Complex.I) with hw
    have ht : Tendsto (fun r : ℝ => Map.ofCplx ((r : ℂ) * w)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => Map.ofCplx ((r : ℂ) * w)) :=
        (Complex.orthonormalBasisOneI.repr.continuous).comp
          (Complex.continuous_ofReal.mul continuous_const)
      simpa [Map.ofCplx] using hc.tendsto 0
    have h1 := hcub.comp_tendsto ht
    have hb : (fun r : ℝ => (r : ℂ) ^ 3 * (γ (r, u) - 4 * conj μ * nfCubic c d w)) =O[𝓝 0]
        fun r => r ^ 4 := by
      refine (h1.congr' (Eventually.of_forall fun r => ?_)
        (Eventually.of_forall fun r => rfl)).trans ?_
      · simp only [Function.comp, Map.cplx_ofCplx]
        have e := hγe r u
        rw [show (r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I) = (r : ℂ) * w by rw [hw]; ring] at e
        rw [e, nfCubic_real_mul]; ring
      · refine IsBigO.of_bound (‖w‖ ^ 4) (Eventually.of_forall fun r => ?_)
        simp [Map.norm_ofCplx, Complex.norm_real, mul_pow, mul_comm]
    have hcont : ContinuousAt (fun r : ℝ => γ (r, u) - 4 * conj μ * nfCubic c d w) 0 :=
      ((hγ.continuous.comp (Continuous.prodMk continuous_id continuous_const)).sub
        continuous_const).continuousAt
    have := zero_of_cube_bound hcont hb
    exact sub_eq_zero.1 this
  -- the real coordinates
  set α : ℝ × ℝ → ℝ := fun p => (conj ζ * γ p).re with hα
  set β₁ : ℝ × ℝ → ℝ := fun p => (conj ζ * γ p).im with hβ₁
  have hαc : ContDiff ℝ n α := Complex.reCLM.contDiff.comp (contDiff_const.mul hγ)
  have hβc : ContDiff ℝ n β₁ := Complex.imCLM.contDiff.comp (contDiff_const.mul hγ)
  have hkey : ∀ u : ℝ, conj ζ * γ (0, u) = 4 * ((conj μ * c) * (1 + (u : ℂ) * Complex.I) ^ 2 *
      conj (1 + (u : ℂ) * Complex.I) + conj (conj μ * c) * conj (1 + (u : ℂ) * Complex.I) ^ 3) := by
    intro u
    rw [hγ0 u]
    set w' : ℂ := 1 + (u : ℂ) * Complex.I
    simp only [nfCubic, map_mul, Complex.conj_conj]
    linear_combination (4 * conj μ * c * w' ^ 2 * conj w' * (ζ * conj ζ + 1)) * hζζ +
      (4 * conj μ * conj w' ^ 3) * hζ + (4 * μ * conj c * conj w' ^ 3) * hμμ
  refine ⟨α, β₁, hαc, hβc, fun r u => ?_, fun u => ?_, fun u => ?_⟩
  · rw [hγe r u]
    have hre : conj ζ * γ (r, u) = (α (r, u) : ℂ) + (β₁ (r, u) : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    have : γ (r, u) = ζ * ((α (r, u) : ℂ) + (β₁ (r, u) : ℂ) * Complex.I) := by
      rw [← hre, ← mul_assoc, hζζ, one_mul]
    rw [this]; push_cast; ring
  · simp only [hα, hkey u]
    simp [Complex.mul_re, Complex.mul_im, pow_succ, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hβ₁, hkey u]
    simp [Complex.mul_re, Complex.mul_im, pow_succ, Complex.conj_re, Complex.conj_im]
    ring

/-! ### Invariance of the fast curve under `F⁴` -/

/-- **The fast curve is invariant in the chart.** In the setting of `resonance14_fast_curve`
with `F` of class `Cⁿ⁺³`: for each fast direction `ζ` the curve `φ` of `resonance14_fast_curve`,
put `= 0` at `0`, is continuous on `[0, r₁)` and keeps the fast-set characterisation on
`(0, r₁)`; the chart `α`, `β₁` of `resonance14_chart` has `α (0, 0) = 8 Re A < 0`,
`β₁ (0, 0) = 0`, `∂ᵤβ₁ (0, 0) = −8 Re A` (`A = μ̄ c`); and near `0` the fourth iterate maps the
fast point at radius `r` to the fast point at radius `ρ = r + r³ α (r, φ r) ∈ (0, r)`:
`φ ρ (1 + r² α (r, φ r)) = φ r + r² β₁ (r, φ r)`. Fast points stay fast under `F⁴` (the
criterion is a tail property of the orbit). -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_invariant {F : ℝ² → ℝ²}
    {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    {n : ℕ∞} (hF : ContDiff ℝ (n + 3) F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ (φ : ℝ → ℝ) (α β₁ : ℝ × ℝ → ℝ),
      ContDiff ℝ n α ∧ ContDiff ℝ n β₁ ∧ α (0, 0) = 8 * (conj μ * c).re ∧ β₁ (0, 0) = 0 ∧
      deriv (fun u => β₁ (0, u)) 0 = -8 * (conj μ * c).re ∧
      (∀ r u : ℝ, Map.cplx (F^[4] (Map.ofCplx ((r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I)))) =
        ζ * (((r + r ^ 3 * α (r, u) : ℝ) : ℂ) + ((r * u + r ^ 3 * β₁ (r, u) : ℝ) : ℂ) *
          Complex.I)) ∧
      φ 0 = 0 ∧ ContinuousOn φ (Set.Ico 0 r₁) ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in Filter.atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      ∃ r₂, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ∀ r ∈ Set.Ioo 0 r₂,
        0 < r + r ^ 3 * α (r, φ r) ∧ r + r ^ 3 * α (r, φ r) < r ∧
        -1 / 2 ≤ r ^ 2 * α (r, φ r) ∧
        φ (r + r ^ 3 * α (r, φ r)) * (1 + r ^ 2 * α (r, φ r)) = φ r + r ^ 2 * β₁ (r, φ r) := by
  obtain ⟨r₁, hr₁, hcurve⟩ := resonance14_fast_curve hμ h4 hUx hD hFx hl hdc hΛ hFc hUc hDL hUL
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hd0 : d ≠ 0 := by
    intro h; rw [h, div_zero, zero_mul] at hζ; exact zero_ne_one hζ
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    have hηn : ‖μ ^ 2 * conj c / d‖ = 1 := by
      rw [norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
        div_self (norm_ne_zero_iff.2 hc0)]
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζζ : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  have hζ' : conj ζ ^ 4 * d = μ ^ 2 * conj c := by
    have e : conj ζ ^ 4 * d * (μ ^ 2 * conj c / d * ζ ^ 4) = μ ^ 2 * conj c * (ζ * conj ζ) ^ 4 := by
      field_simp
    rw [hζ, mul_one, hζζ, one_pow, mul_one] at e
    exact e
  have hn3 : ContDiff ℝ (n + 3) F := hF
  obtain ⟨α, β₁, hαc, hβc, hchart, hα0, hβ0⟩ :=
    resonance14_chart hμ h4 hUx hD hFx hUL hn3 hζn hζ'
  obtain ⟨φ₀, hφc, -, -, -, -, hφt, hφchar⟩ := hcurve ζ hζ
  set A := conj μ * c with hA
  have hα00 : α (0, 0) = 8 * A.re := by rw [hα0]; ring
  have hβ00 : β₁ (0, 0) = 0 := by rw [hβ0]; ring
  have hβd : deriv (fun u => β₁ (0, u)) 0 = -8 * A.re := by
    have : (fun u => β₁ (0, u)) = fun u => 16 * A.im * u ^ 2 - 8 * A.re * u + 8 * A.re * u ^ 3 := by
      funext u; rw [hβ0]
    rw [this]
    have h1 := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (16 * A.im))
    have h2 := ((hasDerivAt_id' (0:ℝ)).const_mul (8 * A.re))
    have h3 := ((hasDerivAt_pow 3 (0:ℝ)).const_mul (8 * A.re))
    have hd : HasDerivAt (fun u : ℝ => 16 * A.im * u ^ 2 - 8 * A.re * u + 8 * A.re * u ^ 3)
        (-8 * A.re) 0 := ((h1.sub h2).add h3).congr_deriv (by simp)
    exact hd.deriv
  -- the curve, put to `0` at `0`
  set φ : ℝ → ℝ := Function.update φ₀ 0 0 with hφdef
  have hφeq : ∀ r, r ≠ 0 → φ r = φ₀ r := fun r hr => Function.update_of_ne hr _ _
  have hφ0 : φ 0 = 0 := Function.update_self _ _ _
  have hφt' : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    refine hφt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hφeq r (ne_of_gt hr)).symm
  have hφcont : ContinuousOn φ (Set.Ico 0 r₁) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hxpos
    · subst hx0
      have h : ContinuousWithinAt φ (Set.Ioi 0) 0 := by
        rw [ContinuousWithinAt, hφ0]; exact hφt'
      exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono Set.Ico_subset_Ici_self
    · have hxI : x ∈ Set.Ioo 0 r₁ := ⟨hxpos, hx.2⟩
      have hca : ContinuousAt φ₀ x := hφc.continuousAt (Ioo_mem_nhds hxpos hx.2)
      have hev : φ =ᶠ[𝓝 x] φ₀ := by
        filter_upwards [Ioi_mem_nhds hxpos] with r hr
        exact hφeq r (ne_of_gt hr)
      exact (hca.congr hev.symm).continuousWithinAt
  -- smallness near `0`
  have hpt : Tendsto (fun r => (r, φ r)) (𝓝[>] 0) (𝓝 ((0:ℝ), (0:ℝ))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hφt'
  have hαt : Tendsto (fun r => α (r, φ r)) (𝓝[>] 0) (𝓝 (α (0, 0))) :=
    (hαc.continuous.tendsto _).comp hpt
  have hβt : Tendsto (fun r => β₁ (r, φ r)) (𝓝[>] 0) (𝓝 (β₁ (0, 0))) :=
    (hβc.continuous.tendsto _).comp hpt
  have hr2t : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hsa : Tendsto (fun r => r ^ 2 * α (r, φ r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hr2t.mul hαt
  have hut : Tendsto (fun r => (φ r + r ^ 2 * β₁ (r, φ r)) / (1 + r ^ 2 * α (r, φ r))) (𝓝[>] 0)
      (𝓝 0) := by
    have := (hφt'.add (hr2t.mul hβt)).div (tendsto_const_nhds.add hsa)
      (by norm_num : (1:ℝ) + 0 ≠ 0)
    have h0 : (0 + 0 * β₁ (0, 0)) / (1 + 0) = (0:ℝ) := by simp
    rw [h0] at this
    exact this
  have hαneg : α (0, 0) < 0 := by rw [hα00]; linarith
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), α (r, φ r) < 0 ∧ -1 / 2 ≤ r ^ 2 * α (r, φ r) ∧
      (φ r + r ^ 2 * β₁ (r, φ r)) / (1 + r ^ 2 * α (r, φ r)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    filter_upwards [hαt.eventually (gt_mem_nhds hαneg),
      hsa.eventually (Ici_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)),
      hut.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0:ℝ) < 1))]
      with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨u₀, hu₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨φ, α, β₁, hαc, hβc, hα00, hβ00, hβd, hchart, hφ0, hφcont, fun r hr => ?_,
    min u₀ r₁, lt_min hu₀ hr₁, min_le_right _ _, fun r hr => ?_⟩
  · rw [hφeq r (ne_of_gt hr.1)]; exact hφchar r hr
  · have hrI : r ∈ Set.Ioo 0 r₁ := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    obtain ⟨ha, hs, hu⟩ := hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    set a := α (r, φ r) with hadef
    set b := β₁ (r, φ r) with hbdef
    set ρ := r + r ^ 3 * a with hρ
    have hpos1 : 0 < 1 + r ^ 2 * a := by linarith
    have hρr : ρ = r * (1 + r ^ 2 * a) := by rw [hρ]; ring
    have hρ0 : 0 < ρ := by rw [hρr]; exact mul_pos hr.1 hpos1
    have hρlt : ρ < r := by
      have : r ^ 3 * a < 0 := mul_neg_of_pos_of_neg (pow_pos hr.1 3) ha
      linarith
    set u' := (φ r + r ^ 2 * b) / (1 + r ^ 2 * a) with hu'
    -- the fast point at radius `r`
    obtain ⟨hφr, hiff⟩ := hφchar r hrI
    rw [← hφeq r (ne_of_gt hr.1)] at hφr hiff
    set x := Map.ofCplx ((r : ℂ) * ζ * (1 + ((φ r : ℝ) : ℂ) * Complex.I)) with hx
    have hfast := (hiff (φ r) hφr).2 rfl
    -- its fourth iterate is the fast candidate at radius `ρ`
    have hy : F^[4] x = Map.ofCplx ((ρ : ℂ) * ζ * (1 + (u' : ℂ) * Complex.I)) := by
      rw [← ofCplx_cplx' (F^[4] x), hchart r (φ r)]
      congr 1
      have hρu : ρ * u' = r * φ r + r ^ 3 * b := by
        rw [hρr, hu']; field_simp
      have : ((ρ : ℂ) * ζ * (1 + (u' : ℂ) * Complex.I)) =
          ζ * ((ρ : ℂ) + ((ρ * u' : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, hρu]
    have hρI : ρ ∈ Set.Ioo 0 r₁ := ⟨hρ0, hρlt.trans hrI.2⟩
    obtain ⟨-, hiffρ⟩ := hφchar ρ hρI
    have hu'I : u' ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hfastρ := (hiffρ u' hu'I).1 (by
      intro lam hlam
      have h1 := (tendsto_add_atTop_nat 4).eventually (hfast lam hlam)
      filter_upwards [h1] with j hj
      rw [← hy, ← Function.iterate_add_apply]
      exact hj)
    refine ⟨hρ0, hρlt, hs, ?_⟩
    rw [hφeq ρ (ne_of_gt hρ0), ← hfastρ, hu']
    field_simp

end powerlib.Map.StrongResonanceFastCurveGeneral
