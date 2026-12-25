import theorem.Map.StrongResonanceFastCurveGeneralC2
import theorem.Map.ParabolicInvariantGraphHigher

/-! # Strong resonance `1:4`: the fast curve is `Cᴺ` and `C^∞` up to `0` for a general remainder

* **`parabolic_invariant_graph_contDiff_chart`**: an invariant graph `φ` of a Möbius chart
  `φ (r + r³ α) (1 + r² α) = φ r + r² β₁` with `α`, `β₁` of class `Cᴺ⁺¹` (`N ≥ 2`),
  `α (0, 0) < 0`, `β₁ (0, 0) = 0`, `α (0, 0) < ∂ᵤβ₁ (0, 0)`, continuous on `[0, r₁)` with
  `φ 0 = 0`, is `Cᴺ` on some `[0, η)`, and its `N`-jet at `0` is that of the normalizing
  polynomial `∑_{j<N} c_{j+1} r^(j+1)`. Proof: the additive chart (`addChart`), the normalizing
  shift of order `N` (`chart_normalize`), and the normalized core
  `ParabolicInvariantGraphHigher.parabolic_graph_contDiff_normalized`.
* **`parabolic_invariant_graph_smooth_chart`**: for `C^∞` charts, `φ` is `Cᵏ` on some `[0, η_k)`
  for every `k` and `C^∞` within `[0, ∞)` at `0`.
* **`resonance14_fast_curve_contDiff_general`**: in the setting of `resonance14_fast_curve` with
  `F` of class `Cᴺ⁺⁴` (`N ≥ 2`; no smoothness of `U`, no rectification), every fast curve is `Cᴺ`
  on some `[0, r₂)`. **`resonance14_fast_curve_smooth_general`**: for `F` of class `C^∞`, one
  fast curve is `Cᵏ` on some `[0, r_k)` for every `k` and `C^∞` within `[0, ∞)` at `0`.

Scope.
* Regularity up to `0` on intervals that may shrink with `k`; one fixed interval for all `k` is
  `theorem/Map/StrongResonanceFastCurveGeneralSmoothInterval.lean`.
* Loss of derivatives: `F ∈ Cᴺ⁺⁴` gives the chart in `Cᴺ⁺¹` and `φ ∈ Cᴺ`.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (the general-remainder `Cᵏ` theorem); Baldomá, Fontich and Martín,
*Invariant manifolds of parabolic fixed points* I, II, J. Differential Equations 268 (2020).

Results.
* **`parabolic_invariant_graph_contDiff_chart`** — `Cᴺ` in a Möbius chart.
* **`parabolic_invariant_graph_smooth_chart`** — `C^∞` in a Möbius chart.
* **`resonance14_fast_curve_contDiff_general`** — the `1:4` fast curve is `Cᴺ` up to `0`.
* **`resonance14_fast_curve_smooth_general`** — the `1:4` fast curve is `C^∞` up to `0`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurveGeneralC2.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics
open scoped ContDiff

namespace powerlib.Map.StrongResonanceFastCurveGeneralSmooth

open Filter Topology ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve
  StrongResonanceFastCurveGeneral StrongResonanceFastCurveGeneralC2 ParabolicChartNormalize
  ParabolicInvariantGraph ParabolicInvariantGraphHigher

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **`Cᴺ` in a Möbius chart.** Let `N ≥ 2`, `α`, `β₁` of class `Cᴺ⁺¹`, `α (0, 0) < 0`,
`β₁ (0, 0) = 0`, `α (0, 0) < ∂ᵤβ₁ (0, 0)`, and let `φ` (continuous on `[0, r₁)`, `φ 0 = 0`) satisfy
`φ (r + r³ α) (1 + r² α) = φ r + r² β₁` (at `(r, φ r)`, with `r² α ≥ −1/2`) on `(0, r₁)`. Then
`φ` is `Cᴺ` on some `[0, η)` and `φ − ∑_{j<N} c_{j+1} r^(j+1)` has zero `N`-jet at `0` for some
coefficients `c` (those of `chart_normalize`). -/
@[tmio T, powerlib_foundation] theorem parabolic_invariant_graph_contDiff_chart (N : ℕ)
    (hN : 2 ≤ N) {α β₁ : ℝ × ℝ → ℝ} (hα : ContDiff ℝ (N + 1) α) (hβ₁ : ContDiff ℝ (N + 1) β₁)
    (ha : α (0, 0) < 0) (h00 : β₁ (0, 0) = 0) (hb : α (0, 0) < deriv (fun u => β₁ (0, u)) 0)
    {φ : ℝ → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hφ : ContinuousOn φ (Set.Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Set.Ioo 0 r₁, -1 / 2 ≤ r ^ 2 * α (r, φ r) ∧
      φ (r + r ^ 3 * α (r, φ r)) * (1 + r ^ 2 * α (r, φ r)) = φ r + r ^ 2 * β₁ (r, φ r)) :
    ∃ (c : ℕ → ℝ) (η : ℝ), 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ N φ (Set.Ico 0 η) ∧
      ∀ i ≤ N, iteratedDerivWithin i
        (fun r => φ r - ∑ j ∈ Finset.range N, c (j + 1) * r ^ (j + 1)) (Set.Ici 0) 0 = 0 := by
  have hαN : ContDiff ℝ (((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) α := by exact_mod_cast hα
  have hβ₁N : ContDiff ℝ (((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) β₁ := by exact_mod_cast hβ₁
  set β := addChart α β₁ with hβdef
  have hβc : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) β := by
    exact_mod_cast contDiff_addChart hαN hβ₁N
  have h1 : (1 : WithTop ℕ∞) ≤ N + 1 := by exact_mod_cast (show 1 ≤ N + 1 by omega)
  obtain ⟨hβ00, hβu, -⟩ := addChart_derivs (hα.of_le h1) (hβ₁.of_le h1) h00
  have hbpos : 0 < deriv (fun u => β (0, u)) 0 := by rw [hβu]; linarith
  have hinv' : ∀ r ∈ Set.Ioo 0 r₁, φ (r + r ^ 3 * α (r, φ r)) = φ r + r ^ 2 * β (r, φ r) :=
    fun r hr => (mobius_iff_add (hinv r hr).1).1 (hinv r hr).2
  obtain ⟨c, α', β', g, hα', hβ', hg, hβ'g, hα'e, hβ'0, hid, -⟩ :=
    chart_normalize (m := N + 1) N le_rfl (by exact_mod_cast hα) hβc hβ00 ha hbpos
  set P : ℝ → ℝ := fun r => ∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1) with hP
  have hPc : ContDiff ℝ ⊤ P := ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow _)
  have hP0 : P 0 = 0 := by simp [hP]
  set ψ : ℝ → ℝ := fun r => φ r - P r with hψ
  have hψc : ContinuousOn ψ (Set.Ico 0 r₁) := hφ.sub hPc.continuous.continuousOn
  have hψ0 : ψ 0 = 0 := by simp [hψ, hφ0, hP0]
  have hψinv : ∀ r ∈ Set.Ioo 0 r₁,
      ψ (r + r ^ 3 * α' (r, ψ r)) = ψ r + r ^ 2 * β' (r, ψ r) := by
    intro r hr
    have hα'r : α' (r, ψ r) = α (r, φ r) := by rw [hα'e]; simp [hψ, hP]
    have e := hid r (ψ r)
    have hPψ : (∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1)) + ψ r = φ r := by
      simp [hψ, hP]
    rw [hPψ, hα'r] at e
    rw [hα'r]
    simp only [hψ, hP] at e ⊢
    rw [hinv' r hr]
    linarith
  have hα'00 : α' (0, 0) = α (0, 0) := by rw [hα'e]; simp
  have hβ'd : deriv (fun u => β' (0, u)) 0 = deriv (fun u => β (0, u)) 0 := by
    congr 1; funext u; exact hβ'0 u
  have hvan : ∀ i ≤ N, iteratedDeriv i (fun r => β' (r, 0)) 0 = 0 :=
    iteratedDeriv_eq_zero_of_factor (N := N)
      ((hβ'.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast (by omega)))
      hg.continuous (by simpa using hβ'g)
  obtain ⟨η, hη, hηr, hψd, hjet⟩ := parabolic_graph_contDiff_normalized N hN
    (by exact_mod_cast hα') (by exact_mod_cast hβ') (by rw [hα'00]; exact ha)
    (by rw [hβ'd]; exact hbpos) hvan hr₁ hψc hψ0 hψinv
  have hφeq : φ = fun r => ψ r + P r := by funext r; simp [hψ]
  refine ⟨c, η, hη, hηr, ?_, fun i hi => hjet i hi⟩
  rw [hφeq]
  exact hψd.add (hPc.of_le le_top).contDiffOn

/-- **`C^∞` in a Möbius chart.** For `C^∞` charts as in `parabolic_invariant_graph_contDiff_chart`,
`φ` is `Cᵏ` on some `[0, η_k)` for every `k` and `C^∞` within `[0, ∞)` at `0`. -/
@[tmio T, powerlib_foundation] theorem parabolic_invariant_graph_smooth_chart
    {α β₁ : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ₁ : ContDiff ℝ ∞ β₁)
    (ha : α (0, 0) < 0) (h00 : β₁ (0, 0) = 0) (hb : α (0, 0) < deriv (fun u => β₁ (0, u)) 0)
    {φ : ℝ → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hφ : ContinuousOn φ (Set.Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Set.Ioo 0 r₁, -1 / 2 ≤ r ^ 2 * α (r, φ r) ∧
      φ (r + r ^ 3 * α (r, φ r)) * (1 + r ^ 2 * α (r, φ r)) = φ r + r ^ 2 * β₁ (r, φ r)) :
    (∀ k : ℕ, ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ k φ (Set.Ico 0 η)) ∧
      ContDiffWithinAt ℝ ∞ φ (Set.Ici 0) 0 := by
  have main : ∀ k : ℕ, ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ (k + 2 : ℕ) φ (Set.Ico 0 η) := by
    intro k
    obtain ⟨-, η, hη, hηr, hd, -⟩ := parabolic_invariant_graph_contDiff_chart (k + 2)
      (by omega) (by exact_mod_cast contDiff_infty.1 hα (k + 2 + 1))
      (by exact_mod_cast contDiff_infty.1 hβ₁ (k + 2 + 1)) ha h00 hb hr₁ hφ hφ0 hinv
    exact ⟨η, hη, hηr, hd⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨η, hη, hηr, hcd⟩ := main k
    exact ⟨η, hη, hηr, hcd.of_le (by exact_mod_cast (show k ≤ k + 2 by omega))⟩
  · rw [contDiffWithinAt_infty]
    intro n
    obtain ⟨η, hη, -, hcd⟩ := main n
    have h1 : ContDiffWithinAt ℝ (n + 2 : ℕ) φ (Set.Ico 0 η) 0 := hcd 0 ⟨le_rfl, hη⟩
    rw [← Set.Ici_inter_Iio] at h1
    exact ((contDiffWithinAt_inter (Iio_mem_nhds hη)).1 h1).of_le
      (by exact_mod_cast (show n ≤ n + 2 by omega))

/-- **The `1:4` fast curve is `Cᴺ` up to `0` for a general remainder.** In the setting of
`resonance14_fast_curve` with `F` of class `Cᴺ⁺⁴`, `N ≥ 2` (no smoothness of `U`, no
rectification of the fast set): for every fast direction `ζ` the fast curve `φ` (with `φ 0 = 0`)
is `Cᴺ` on some `[0, r₂)`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_contDiff_general (N : ℕ)
    (hN : 2 ≤ N) {F : ℝ² → ℝ²} {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1)
    (h4 : μ ^ 4 = 1)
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
    (hF : ContDiff ℝ (N + 4) F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in Filter.atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      ∃ r₂, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ContDiffOn ℝ N φ (Set.Ico 0 r₂) := by
  have hF' : ContDiff ℝ ((((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 3) F := by
    have e : ((((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 3) = (N : WithTop ℕ∞) + 4 := by
      push_cast; ring
    rw [e]; exact hF
  obtain ⟨r₁, hr₁, hall⟩ := resonance14_fast_curve_invariant hμ h4 hUx hD hFx hl hdc hΛ hFc hUc
    hDL hUL hF'
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, α, β₁, hα, hβ, hα0, hβ0, hβd, -, hφ0, hφc, hchar, r₂, hr₂, hr₂r, hinv⟩ :=
    hall ζ hζ
  obtain ⟨-, η, hη, hηr, hd, -⟩ := parabolic_invariant_graph_contDiff_chart N hN
    (by exact_mod_cast hα) (by exact_mod_cast hβ) (by rw [hα0]; linarith) hβ0
    (by rw [hα0, hβd]; linarith) hr₂ (hφc.mono (Set.Ico_subset_Ico_right hr₂r)) hφ0
    (fun r hr => ⟨(hinv r hr).2.2.1, (hinv r hr).2.2.2⟩)
  exact ⟨φ, hφ0, hchar, η, hη, hηr.trans hr₂r, hd⟩

/-- **The `1:4` fast curve is `C^∞` up to `0` for a general remainder.** In the setting of
`resonance14_fast_curve` with `F` of class `C^∞`: for every fast direction `ζ` one fast curve `φ`
(with `φ 0 = 0`) is `Cᵏ` on some `[0, r_k)` for every `k` and `C^∞` within `[0, ∞)` at `0`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_smooth_general
    {F : ℝ² → ℝ²} {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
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
    (hF : ContDiff ℝ ∞ F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in Filter.atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      (∀ k : ℕ, ∃ r₂, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ContDiffOn ℝ k φ (Set.Ico 0 r₂)) ∧
      ContDiffWithinAt ℝ ∞ φ (Set.Ici 0) 0 := by
  have hF' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 3) F := by
    have e : (((⊤ : ℕ∞) : WithTop ℕ∞) + 3) = ∞ := by norm_cast
    rw [e]; exact hF
  obtain ⟨r₁, hr₁, hall⟩ := resonance14_fast_curve_invariant hμ h4 hUx hD hFx hl hdc hΛ hFc hUc
    hDL hUL hF'
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, α, β₁, hα, hβ, hα0, hβ0, hβd, -, hφ0, hφc, hchar, r₂, hr₂, hr₂r, hinv⟩ :=
    hall ζ hζ
  obtain ⟨hk, hinf⟩ := parabolic_invariant_graph_smooth_chart hα hβ (by rw [hα0]; linarith) hβ0
    (by rw [hα0, hβd]; linarith) hr₂ (hφc.mono (Set.Ico_subset_Ico_right hr₂r)) hφ0
    (fun r hr => ⟨(hinv r hr).2.2.1, (hinv r hr).2.2.2⟩)
  refine ⟨φ, hφ0, hchar, fun k => ?_, hinf⟩
  obtain ⟨η, hη, hηr, hd⟩ := hk k
  exact ⟨η, hη, hηr.trans hr₂r, hd⟩

end powerlib.Map.StrongResonanceFastCurveGeneralSmooth
