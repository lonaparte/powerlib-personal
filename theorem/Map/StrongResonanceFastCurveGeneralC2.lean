import theorem.Map.StrongResonanceFastCurveGeneral
import theorem.Map.ParabolicChartNormalize
import theorem.Map.ParabolicInvariantGraph

/-! # Strong resonance `1:4`: the fast curve is `C²` up to `0` for a general remainder

* **`parabolic_invariant_graph_contDiff_two_chart`**: an invariant graph `φ` of a Möbius chart
  `φ (r + r³ α) (1 + r² α) = φ r + r² β₁` with `α`, `β₁` of class `C³`, `α (0, 0) < 0`,
  `β₁ (0, 0) = 0`, `α (0, 0) < ∂ᵤβ₁ (0, 0)`, continuous on `[0, r₁)` with `φ 0 = 0`, is `C²` on some
  `[0, η)` with `φ'(0⁺) = −∂ᵣβ₁ (0, 0) / (∂ᵤβ₁ (0, 0) − 2 α (0, 0))`. Proof: the additive chart
  (`ParabolicChartNormalize.addChart`), a quadratic normalizing shift (`chart_normalize`), and the
  normalized core `ParabolicInvariantGraph.parabolic_graph_contDiff_two_normalized`.
* **`resonance14_fast_curve_contDiff_two_general`**: in the setting of `resonance14_fast_curve`
  with `F` of class `C⁶` (no smoothness of `U`, no rectification), every fast curve is `C²` on some
  `[0, r₂)`, with `φ'(0⁺) = ∂ᵣβ₁ (0, 0) / (24 Re A)` (`A = μ̄ c`, `β₁` the chart of `F⁴` from
  `StrongResonanceFastCurveGeneral.resonance14_chart`).

Scope.
* `C²` up to `0`. `Cᴺ` (`F` of class `C^{N+4}`) and `C^∞` with a general remainder:
  `theorem/Map/StrongResonanceFastCurveGeneralSmooth.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (the general-remainder `C²` theorem); Baldomá, Fontich and Martín,
*Invariant manifolds of parabolic fixed points* I, II, J. Differential Equations 268 (2020).

Results.
* `addChart_derivs` — values and first derivatives of the additive chart at `0`.
* **`parabolic_invariant_graph_contDiff_two_chart`** — the `C²` theorem in a Möbius chart.
* **`resonance14_fast_curve_contDiff_two_general`** — the `1:4` fast curve is `C²` up to `0`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurveSmooth.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics

namespace powerlib.Map.StrongResonanceFastCurveGeneralC2

open Filter Topology ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve
  StrongResonanceFastCurveGeneral ParabolicChartNormalize ParabolicInvariantGraph

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The additive chart of a Möbius chart has `β (0, 0) = β₁ (0, 0)`,
`∂ᵤβ (0, 0) = ∂ᵤβ₁ (0, 0) − α (0, 0)` and `∂ᵣβ (0, 0) = ∂ᵣβ₁ (0, 0)`. -/
@[tmio T, powerlib_foundation] theorem addChart_derivs {α β₁ : ℝ × ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ₁ : ContDiff ℝ 1 β₁) (h00 : β₁ (0, 0) = 0) :
    addChart α β₁ (0, 0) = 0 ∧
      deriv (fun u => addChart α β₁ (0, u)) 0 = deriv (fun u => β₁ (0, u)) 0 - α (0, 0) ∧
      deriv (fun r => addChart α β₁ (r, 0)) 0 = deriv (fun r => β₁ (r, 0)) 0 := by
  have hdα := hα.differentiable one_ne_zero
  have hdβ := hβ₁.differentiable one_ne_zero
  refine ⟨by rw [addChart_zero, h00]; ring, ?_, ?_⟩
  · have hfun : (fun u => addChart α β₁ (0, u)) = fun u => β₁ (0, u) - u * α (0, u) := by
      funext u; exact addChart_zero u
    rw [hfun]
    have h1 : HasDerivAt (fun u => β₁ (0, u)) (deriv (fun u => β₁ (0, u)) 0) 0 :=
      ((hdβ.comp ((differentiable_const _).prodMk differentiable_id)) 0).hasDerivAt
    have h2 : HasDerivAt (fun u => α (0, u)) (deriv (fun u => α (0, u)) 0) 0 :=
      ((hdα.comp ((differentiable_const _).prodMk differentiable_id)) 0).hasDerivAt
    have hd : HasDerivAt (fun u => β₁ (0, u) - u * α (0, u))
        (deriv (fun u => β₁ (0, u)) 0 - α (0, 0)) 0 :=
      (h1.sub ((hasDerivAt_id' (0:ℝ)).mul h2)).congr_deriv (by simp)
    exact hd.deriv
  · have h1 : HasDerivAt (fun r => β₁ (r, 0)) (deriv (fun r => β₁ (r, 0)) 0) 0 :=
      ((hdβ.comp (differentiable_id.prodMk (differentiable_const _))) 0).hasDerivAt
    have h2 : HasDerivAt (fun r => α (r, 0)) (deriv (fun r => α (r, 0)) 0) 0 :=
      ((hdα.comp (differentiable_id.prodMk (differentiable_const _))) 0).hasDerivAt
    have hcl : HasDerivAt clampS (deriv clampS 0) 0 :=
      (contDiff_clampS (n := 1).differentiable one_ne_zero 0).hasDerivAt
    have hs : HasDerivAt (fun r : ℝ => r ^ 2 * α (r, 0)) 0 0 :=
      ((hasDerivAt_pow 2 (0:ℝ)).mul h2).congr_deriv (by simp)
    have hs0 : (fun r : ℝ => r ^ 2 * α (r, 0)) 0 = 0 := by simp
    have hcl' : HasDerivAt clampS (deriv clampS 0) ((fun r : ℝ => r ^ 2 * α (r, 0)) 0) := by
      rw [hs0]; exact hcl
    have hden : HasDerivAt (fun r : ℝ => 1 + clampS (r ^ 2 * α (r, 0))) 0 0 :=
      ((HasDerivAt.comp (h := fun r : ℝ => r ^ 2 * α (r, 0)) (h₂ := clampS) (0:ℝ) hcl' hs).const_add
        1).congr_deriv (by simp)
    have hnum : HasDerivAt (fun r : ℝ => β₁ (r, 0) - 0 * α (r, 0))
        (deriv (fun r => β₁ (r, 0)) 0) 0 :=
      (h1.sub (h2.const_mul 0)).congr_deriv (by simp)
    have hc0 : clampS ((0:ℝ) ^ 2 * α (0, 0)) = 0 := by
      simp [clampS_eq (show -1 / 2 ≤ (0:ℝ) by norm_num)]
    have hq : HasDerivAt (fun r => (β₁ (r, 0) - 0 * α (r, 0)) / (1 + clampS (r ^ 2 * α (r, 0))))
        (deriv (fun r => β₁ (r, 0)) 0) 0 :=
      (hnum.div hden (by rw [hc0]; norm_num)).congr_deriv (by rw [hc0, h00]; simp)
    have hfun : (fun r => addChart α β₁ (r, 0)) =
        fun r => (β₁ (r, 0) - 0 * α (r, 0)) / (1 + clampS (r ^ 2 * α (r, 0))) := rfl
    rw [hfun]; exact hq.deriv

/-- **The `C²` theorem in a Möbius chart.** Let `α`, `β₁` be `C³`, `α (0, 0) < 0`,
`β₁ (0, 0) = 0`, `α (0, 0) < ∂ᵤβ₁ (0, 0)`, and let `φ` (continuous on `[0, r₁)`, `φ 0 = 0`)
satisfy the Möbius invariance `φ (r + r³ α) (1 + r² α) = φ r + r² β₁` (at `(r, φ r)`, with
`r² α ≥ −1/2`) on `(0, r₁)`. Then `φ` is `C²` on some `[0, η)` and
`φ'(0⁺) = −∂ᵣβ₁ (0, 0) / (∂ᵤβ₁ (0, 0) − 2 α (0, 0))`. Proof: pass to the additive chart
(`addChart`), normalize to order `2` by a quadratic shift (`chart_normalize`) and apply the
normalized core `parabolic_graph_contDiff_two_normalized`. -/
@[tmio T, powerlib_foundation] theorem parabolic_invariant_graph_contDiff_two_chart
    {α β₁ : ℝ × ℝ → ℝ} (hα : ContDiff ℝ 3 α) (hβ₁ : ContDiff ℝ 3 β₁) (ha : α (0, 0) < 0)
    (h00 : β₁ (0, 0) = 0) (hb : α (0, 0) < deriv (fun u => β₁ (0, u)) 0)
    {φ : ℝ → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁) (hφ : ContinuousOn φ (Set.Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Set.Ioo 0 r₁, -1 / 2 ≤ r ^ 2 * α (r, φ r) ∧
      φ (r + r ^ 3 * α (r, φ r)) * (1 + r ^ 2 * α (r, φ r)) = φ r + r ^ 2 * β₁ (r, φ r)) :
    ∃ η, 0 < η ∧ η ≤ r₁ ∧ ContDiffOn ℝ 2 φ (Set.Ico 0 η) ∧
      derivWithin φ (Set.Ici 0) 0 =
        -deriv (fun r => β₁ (r, 0)) 0 / (deriv (fun u => β₁ (0, u)) 0 - 2 * α (0, 0)) := by
  set β := addChart α β₁ with hβdef
  have hβc : ContDiff ℝ 3 β := contDiff_addChart hα hβ₁
  obtain ⟨hβ00, hβu, hβr⟩ := addChart_derivs (hα.of_le (by norm_num)) (hβ₁.of_le (by norm_num)) h00
  have hbpos : 0 < deriv (fun u => β (0, u)) 0 := by rw [hβu]; linarith
  have hinv' : ∀ r ∈ Set.Ioo 0 r₁, φ (r + r ^ 3 * α (r, φ r)) = φ r + r ^ 2 * β (r, φ r) :=
    fun r hr => (mobius_iff_add (hinv r hr).1).1 (hinv r hr).2
  obtain ⟨c, α', β', g, hα', hβ', hg, hβ'g, hα'e, hβ'0, hid, hc1⟩ :=
    chart_normalize (m := 3) 2 (by norm_num) (by exact_mod_cast hα) (by exact_mod_cast hβc)
      hβ00 ha hbpos
  set P : ℝ → ℝ := fun r => ∑ i ∈ Finset.range 2, c (i + 1) * r ^ (i + 1) with hP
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
    have hPψ : (∑ i ∈ Finset.range 2, c (i + 1) * r ^ (i + 1)) + ψ r = φ r := by
      simp [hψ, hP]
    rw [hPψ, hα'r] at e
    rw [hα'r]
    simp only [hψ, hP] at e ⊢
    rw [hinv' r hr]
    linarith
  have hα'00 : α' (0, 0) = α (0, 0) := by rw [hα'e]; simp
  have hβ'd : deriv (fun u => β' (0, u)) 0 = deriv (fun u => β (0, u)) 0 := by
    congr 1; funext u; exact hβ'0 u
  have hvan : ∀ i ≤ 2, iteratedDeriv i (fun r => β' (r, 0)) 0 = 0 :=
    iteratedDeriv_eq_zero_of_factor (N := 2)
      ((hβ'.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num))
      hg.continuous (by simpa using hβ'g)
  obtain ⟨η, hη, hηr, hψd, hψ1, -⟩ := parabolic_graph_contDiff_two_normalized
    (by exact_mod_cast hα') (by exact_mod_cast hβ') (by rw [hα'00]; exact ha)
    (by rw [hβ'd]; exact hbpos) hvan hr₁ hψc hψ0 hψinv
  have hφeq : φ = fun r => ψ r + P r := by funext r; simp [hψ]
  refine ⟨η, hη, hηr, ?_, ?_⟩
  · rw [hφeq]; exact hψd.add (hPc.of_le le_top).contDiffOn
  · have hdiffψ : DifferentiableWithinAt ℝ ψ (Set.Ici 0) 0 := by
      have h1 : DifferentiableWithinAt ℝ ψ (Set.Ico 0 η) 0 :=
        (hψd.differentiableOn (by norm_num)) 0 ⟨le_rfl, hη⟩
      exact h1.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hη)
    have hPe : P = fun r => c 1 * r + c 2 * r ^ 2 := by
      funext r; simp [hP, Finset.sum_range_succ]
    have hPd : HasDerivAt P (c 1) 0 := by
      rw [hPe]
      exact (((hasDerivAt_id' (0:ℝ)).const_mul (c 1)).add
        ((hasDerivAt_pow 2 (0:ℝ)).const_mul (c 2))).congr_deriv (by simp)
    rw [hφeq, derivWithin_fun_add hdiffψ hPd.differentiableAt.differentiableWithinAt, hψ1,
      hPd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl)),
      hc1 (by norm_num),
      hβr, hβu]
    ring

/-- **The `1:4` fast curve is `C²` up to `0` for a general remainder.** In the setting of
`resonance14_fast_curve` with `F` of class `C⁶` (no smoothness of `U` and no rectification of
the fast set assumed): for every fast direction `ζ` the fast curve `φ` (with `φ 0 = 0`) is `C²`
on some `[0, r₂)`. The chart `α`, `β₁` of `F⁴` (`resonance14_chart`, of class `C³`) has
`α (0, 0) = 8 Re A`, `β₁ (0, 0) = 0`, `∂ᵤβ₁ (0, 0) = −8 Re A` (`A = μ̄ c`), and
`φ'(0⁺) = ∂ᵣβ₁ (0, 0) / (24 Re A)`: the non-resonant first-order coefficient (divisor
`b + a = −24 Re A` for `a = −8 Re A`, `b = −16 Re A`). -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_contDiff_two_general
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
    (hF6 : ContDiff ℝ 6 F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ (φ : ℝ → ℝ) (α β₁ : ℝ × ℝ → ℝ),
      ContDiff ℝ 3 α ∧ ContDiff ℝ 3 β₁ ∧ α (0, 0) = 8 * (conj μ * c).re ∧ β₁ (0, 0) = 0 ∧
      deriv (fun u => β₁ (0, u)) 0 = -8 * (conj μ * c).re ∧
      (∀ r u : ℝ, Map.cplx (F^[4] (Map.ofCplx ((r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I)))) =
        ζ * (((r + r ^ 3 * α (r, u) : ℝ) : ℂ) + ((r * u + r ^ 3 * β₁ (r, u) : ℝ) : ℂ) *
          Complex.I)) ∧
      φ 0 = 0 ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in Filter.atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      ∃ r₂, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ContDiffOn ℝ 2 φ (Set.Ico 0 r₂) ∧
        derivWithin φ (Set.Ici 0) 0 = deriv (fun r => β₁ (r, 0)) 0 / (24 * (conj μ * c).re) := by
  have hF : ContDiff ℝ ((3 : ℕ∞) + 3) F := by
    have : ((3 : ℕ∞) : WithTop ℕ∞) + 3 = 6 := by norm_num
    rw [this]; exact hF6
  obtain ⟨r₁, hr₁, hall⟩ := resonance14_fast_curve_invariant hμ h4 hUx hD hFx hl hdc hΛ hFc hUc
    hDL hUL hF
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, α, β₁, hα, hβ, hα0, hβ0, hβd, hchart, hφ0, hφc, hchar, r₂, hr₂, hr₂r, hinv⟩ :=
    hall ζ hζ
  have hα3 : ContDiff ℝ 3 α := by exact_mod_cast hα
  have hβ3 : ContDiff ℝ 3 β₁ := by exact_mod_cast hβ
  obtain ⟨η, hη, hηr, hd, hd1⟩ := parabolic_invariant_graph_contDiff_two_chart hα3 hβ3
    (by rw [hα0]; linarith) hβ0 (by rw [hα0, hβd]; linarith) hr₂
    (hφc.mono (Set.Ico_subset_Ico_right hr₂r)) hφ0
    (fun r hr => ⟨(hinv r hr).2.2.1, (hinv r hr).2.2.2⟩)
  refine ⟨φ, α, β₁, hα3, hβ3, hα0, hβ0, hβd, hchart, hφ0, hchar, η, hη, hηr.trans hr₂r, hd, ?_⟩
  rw [hd1, hβd, hα0]
  have hp : (conj μ * c).re ≠ 0 := ne_of_lt hl
  field_simp
  ring

end powerlib.Map.StrongResonanceFastCurveGeneralC2
