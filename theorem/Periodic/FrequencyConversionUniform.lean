import theorem.Periodic.FrequencyConversion

/-! # Frequency conversion by a weak pump, uniformly in the pump depth

## Title
`H_k^ε(ω) = ε H_k^{(1)}(ω) + O(ε²)` uniformly for `|ε| ≤ ε₀`.

## Scope
`ẋ = (A₀ + ε A₁(t)) x + e^{iωt} v` on `ℂ^X` (finite `X`, sup norm, operator `L∞` norm), `A₀`
constant real, `A₁` continuous real `T`-periodic, `T > 0`, `k ≠ 0`. The probe frequency is
non-resonant for the unpumped system: `iω` and `i(ω + kΩ)` are not eigenvalues of `A₀`
(`Ω = 2π/T`) and `e^{iωT}` is not an eigenvalue of `e^{TA₀}`. The explicit single-`ε` remainder
of `FrequencyConversion.conversion_first_order` needs a transition bound `K` and a resolvent
bound `K_R` of the pumped system; here both are produced uniformly on an interval `|ε| ≤ ε₀`
(Grönwall growth bound `Periodic.norm_transition_le`, continuity of the monodromy matrix in `ε`,
`Periodic.tendsto_monodromy`, and continuity of the matrix inverse at an invertible matrix,
Mathlib `NormedRing.inverse_continuousAt`). Generic linear-systems mathematics; no model family.

## Source
N. M. Wereley, *Analysis and control of linear periodically time varying systems*, PhD thesis,
MIT (1991); E. Möllerstedt, *Dynamic analysis of harmonics in electrical systems*, PhD thesis,
Lund (2000); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5; ENTSO-E/
WindEurope Technical Group on Forced Oscillations Report (2026) (frequency coupling `f ± f_pump`).

## Results
* `eventually_resolvent_bound` — for small `|ε|` the pumped `e^{iωT} I − M_ε` is invertible with
  `‖(e^{iωT} I − M_ε)⁻¹‖ ≤ ‖(e^{iωT} I − e^{TA₀})⁻¹‖ + 1`.
* `conversion_first_order_uniform` — `∃ ε₀ > 0, ∃ C`, for every `|ε| ≤ ε₀` and every EMP
  response `x = e^{iωt} p`:
  `‖c_k(p) − ε (i(ω + kΩ) I − A₀)⁻¹ c_k(A₁ p₀)‖ ≤ C ε²`, `p₀ = (iωI − A₀)⁻¹ v`.

## Corrections
* The `O(ε²)` of the first-order conversion gain holds uniformly on an `ε`-interval only under
  the additional non-resonance `det(e^{iωT} I − e^{TA₀}) ≠ 0`; the single-`ε` bound of
  `conversion_first_order` assumes the pumped resolvent bound instead.
-/

noncomputable section
namespace powerlib.Periodic.FrequencyConversionUniform

open Set Matrix Function Complex Filter Topology
open scoped Matrix.Norms.Operator
open powerlib.Periodic.HarmonicTransfer

variable {X : Type*} [Fintype X] [DecidableEq X] {T : ℝ}
variable {A₀ : Matrix X X ℝ} {A₁ : ℝ → Matrix X X ℝ}

/-- **Uniform resolvent bound for a weak pump.** If `z` is not an eigenvalue of `e^{TA₀}`
(for the probe, `z = e^{iωT}`), then for `|ε| ≤ ε₀` the pumped monodromy `M_ε` of
`ẋ = (A₀ + ε A₁(t)) x` has `det(zI − M_ε) ≠ 0` and
`‖(zI − M_ε)⁻¹‖ ≤ ‖(zI − e^{TA₀})⁻¹‖ + 1`. -/
@[tmio T, powerlib_foundation] theorem eventually_resolvent_bound (hA₁ : Continuous A₁)
    (hP : Periodic A₁ T) (hT : 0 < T) {z : ℂ}
    (hdet0 : (Linear.characteristicMatrix (NormedSpace.exp (T • A₀)) z).det ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ →
      (Linear.characteristicMatrix (monodromy (fun t => A₀ + ε • A₁ t) T 0) z).det ≠ 0 ∧
      ‖(Linear.characteristicMatrix (monodromy (fun t => A₀ + ε • A₁ t) T 0) z)⁻¹‖ ≤
        ‖(Linear.characteristicMatrix (NormedSpace.exp (T • A₀)) z)⁻¹‖ + 1 := by
  set f : ℝ → Matrix X X ℂ := fun ε =>
    Linear.characteristicMatrix (monodromy (fun t => A₀ + ε • A₁ t) T 0) z with hf
  set f₀ := Linear.characteristicMatrix (NormedSpace.exp (T • A₀)) z with hf₀
  have hM := Periodic.tendsto_monodromy A₀ hA₁ hP hT
  have hlim : Tendsto f (𝓝 0) (𝓝 f₀) := by
    have hmap := ((continuous_id.matrix_map (continuous_algebraMap ℝ ℂ)).tendsto _).comp hM
    exact (tendsto_const_nhds (x := z • (1 : Matrix X X ℂ))).sub hmap
  have hdet : ∀ᶠ ε in 𝓝 (0 : ℝ), (f ε).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto f₀).comp hlim).eventually_ne hdet0
  have hu : IsUnit f₀ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet0)
  have hinv : Tendsto (fun ε => (f ε)⁻¹) (𝓝 0) (𝓝 f₀⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    have h := (NormedRing.inverse_continuousAt hu.unit).tendsto.comp hlim
    rwa [hu.unit_spec] at h
  have hnorm : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖(f ε)⁻¹‖ < ‖f₀⁻¹‖ + 1 :=
    ((continuous_norm.tendsto _).comp hinv).eventually_lt_const (lt_add_one _)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hdet.and hnorm)
  refine ⟨δ / 2, half_pos hδ, fun ε hε => ?_⟩
  have h := hball (show dist ε 0 < δ by rw [Real.dist_eq, sub_zero]; linarith)
  exact ⟨h.1, h.2.le⟩

/-- **Frequency conversion to first order, uniformly in the pump depth.** Let
`A(t) = A₀ + ε A₁(t)` (`A₁` continuous, `T`-periodic), `k ≠ 0`, `iω` and `i(ω + kΩ)` not
eigenvalues of `A₀`, `e^{iωT}` not an eigenvalue of `e^{TA₀}`, and `p₀ = (iωI − A₀)⁻¹ v`. There
are `ε₀ > 0` and `C` such that for every `|ε| ≤ ε₀` every EMP response `x = e^{iωt} p` to
`e^{iωt} v` satisfies `‖c_k(p) − ε (i(ω + kΩ) I − A₀)⁻¹ c_k(A₁) p₀‖ ≤ C ε²`: the conversion gain
`H_k^ε(ω) = ε (i(ω + kΩ) I − A₀)⁻¹ Â₁,ₖ (iωI − A₀)⁻¹ + O(ε²)` with one constant for the whole
interval. -/
@[tmio T, powerlib_foundation] theorem conversion_first_order_uniform (hT : 0 < T)
    (hA₁ : Continuous A₁) (hA₁P : Periodic A₁ T) (v : X → ℂ) {ω : ℝ} {k : ℤ} (hk : k ≠ 0)
    (h0 : (Linear.characteristicMatrix A₀ (↑ω * I)).det ≠ 0)
    (hkdet : (Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I)).det ≠ 0)
    (hdet0 : (Linear.characteristicMatrix (NormedSpace.exp (T • A₀))
      (cexp (↑(ω * T) * I))).det ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ x : ℝ → X → ℂ,
      (∀ t, HasDerivAt x
        (Linear.complexify (A₀ + ε • A₁ t) *ᵥ x t + cexp (↑(ω * t) * I) • v) t) →
      Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T →
      ‖fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k -
          ε • ((Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I))⁻¹ *ᵥ
            fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ
              ((Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ v)) k)‖ ≤ C * ε ^ 2 := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic hA₁ hA₁P hT
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨δ, hδ, hR⟩ := eventually_resolvent_bound (A₀ := A₀) hA₁ hA₁P hT hdet0
  set KR := ‖(Linear.characteristicMatrix (NormedSpace.exp (T • A₀))
    (cexp (↑(ω * T) * I)))⁻¹‖ + 1 with hKR
  set K := ‖(1 : Matrix X X ℝ)‖ * Real.exp ((‖A₀‖ + B) * T) with hK
  refine ⟨min δ 1, lt_min hδ one_pos, ‖(Linear.characteristicMatrix A₀
    (↑(ω + 2 * Real.pi * k / T) * I))⁻¹‖ * (B ^ 2 *
      ‖(Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ v‖ * (K * T * (K * KR + 1))),
    fun ε hε x hx hper => ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_right _ _)
  obtain ⟨hdet, hKR'⟩ := hR ε (hε.trans (min_le_left _ _))
  have hAε : ∀ t, ‖A₀ + ε • A₁ t‖ ≤ ‖A₀‖ + B := fun t => by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖A₁ t‖ ≤ 1 * B := mul_le_mul hε1 (hB t) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hKt : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖transition (fun t => A₀ + ε • A₁ t) t s‖ ≤ K := fun s t hs hst htT => by
    refine (Periodic.norm_transition_le hAε hst).trans ?_
    rw [hK, Real.coe_toNNReal _ (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h := FrequencyConversion.conversion_first_order hT hA₁ hA₁P hB ε v hk h0 hKt hdet hKR'
    hkdet hx hper
  refine h.trans (le_of_eq ?_)
  ring

end powerlib.Periodic.FrequencyConversionUniform
