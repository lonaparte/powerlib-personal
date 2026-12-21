import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineScale

/-! # The VSM with a power filter on a dynamic line, part `FastLineBoundary`

Part `FastLineBoundary` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `Model.exists_routh_sandwich_two` — **Routh boundary at `D_line(1 + c₂ ε² + O(ε⁴))`, static
  form.** For `E ≠ 0`, `R, X, M > 0` and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every
  line of time scale `ε ∈ (0, ε₀)` a positive damping `D ≥ D_line(ε)(1 + c₂ ε² + C ε⁴)` meets the
  quartic Routh conditions and a positive damping `D ≤ D_line(ε)(1 + c₂ ε² − C ε⁴)` strictly
  violates them, `c₂ = Model.DcritCoeff = 2 (K/M)(1 − r²)/(1 + r²)²`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSM
open Filter Topology Asymptotics

open FastLine

/-- **Routh boundary at `D_line(1 + c₂ ε² + O(ε⁴))`, static form.** For `E ≠ 0`, `R, X, M > 0`
and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every line of time scale `ε ∈ (0, ε₀)` a
positive damping `D ≥ D_line(ε)(1 + c₂ ε² + C ε⁴)` meets the quartic Routh conditions and a
positive damping `D ≤ D_line(ε)(1 + c₂ ε² − C ε⁴)` strictly violates them,
`c₂ = Model.DcritCoeff = 2 (K/M)(1 − r²)/(1 + r²)²`. The determinant at
`D = D_line(ε)(1 + t)` is `ε⁻⁴` times a polynomial `α t + ε² (b₀ + …) + ε⁴ (…)`, `α > 0`,
`c₂ = −b₀/α`. -/
@[tmio M, powerlib_domain] theorem Model.exists_routh_sandwich_two (m : Model) (hE : m.g.E ≠ 0)
    (hR : 0 < m.g.R) (hX : 0 < m.g.X) (hM : 0 < m.g.M) (hK : 0 < m.K) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ D : ℝ, 0 < D →
      (m.DlineAt ε * (1 + m.DcritCoeff * ε ^ 2 + C * ε ^ 4) ≤ D → (m.atScale ε D).Routh) ∧
      (D ≤ m.DlineAt ε * (1 + m.DcritCoeff * ε ^ 2 - C * ε ^ 4) →
        (m.atScale ε D).RouthViolation) := by
  have hZ : 0 < m.g.absSq := by unfold Network.absSq; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = m.g.R / m.g.X := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = m.g.κ := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = m.K := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = m.g.M := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos hR hX
  have hκ : 0 < κ := by
    rw [hκdef, Network.κ]; have := pow_pos (abs_pos.mpr hE) 2; rw [sq_abs] at this; positivity
  rw [← hKdef] at hK
  rw [← hMdef] at hM
  have hQ : m.Q = κ - K := by
    have := m.g.syncCoeff_add_qssReactive hZ m.δ
    rw [hκdef, hKdef, Model.Q, Model.K]; linarith
  obtain ⟨C, e0, hC, he0, H⟩ := quadratic_sandwich (α := M ^ 2 * (1 + r ^ 2) ^ 3)
    (b0 := 2 * K * M * (1 + r ^ 2) * (r ^ 2 - 1))
    (b1 := 2 * M * (1 + r ^ 2) * (K * (r ^ 2 - 1) + 2 * κ * r ^ 2))
    (b2 := 4 * M * κ * r ^ 2 * (1 + r ^ 2)) (g0 := K * (K * (1 + r ^ 2) + 2 * κ * (r ^ 2 - 1)))
    (g1 := K ^ 2 * (1 + r ^ 2) + 6 * K * κ * r ^ 2 - 2 * K * κ + 3 * κ ^ 2 * r ^ 2 - κ ^ 2)
    (g2 := κ * (4 * K * r ^ 2 + 7 * κ * r ^ 2 - κ)) (g3 := 4 * κ ^ 2 * r ^ 2)
    (by positivity) (by positivity) (by positivity)
  set c := m.DcritCoeff with hcdef
  have hc2 : -(2 * K * M * (1 + r ^ 2) * (r ^ 2 - 1)) / (M ^ 2 * (1 + r ^ 2) ^ 3) = c := by
    rw [hcdef, Model.DcritCoeff, ← hr, ← hKdef, ← hMdef]
    field_simp
    ring
  rw [hc2] at H
  refine ⟨C, hC, min 1 (min e0 (K / ((|c| + 1) * (κ + K)))), by positivity,
    fun ε hε hεε0 D hD => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε0 (min_le_left _ _)
  have hεe : ε < e0 := lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_left _ _))
  have hεK : ε < K / ((|c| + 1) * (κ + K)) :=
    lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_right _ _))
  have he2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
  obtain ⟨Hup, Hdn⟩ := H (ε ^ 2) (by positivity) (lt_of_le_of_lt he2 hεe)
  have h4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [h4] at Hup Hdn
  have hdl0 : 0 < ε * (2 * r * κ / (1 + r ^ 2)) := by positivity
  have hDl : m.DlineAt ε = ε * (2 * r * κ / (1 + r ^ 2)) := by
    rw [Model.DlineAt, hr, hκdef, Network.κ]
    unfold Network.absSq at hZ ⊢
    field_simp
    ring
  obtain ⟨t, ht⟩ : ∃ t, t = D / (ε * (2 * r * κ / (1 + r ^ 2))) - 1 := ⟨_, rfl⟩
  have hDt : D = ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) := by
    rw [ht]; field_simp; ring
  have hε' := hε.ne'
  have hQ' : (m.atScale ε D).Q = κ - K := by rw [atScale_Q m D hε' hZ, hQ]
  have hσ : (m.atScale ε D).g.σ = r / ε := by rw [atScale_σ, hr]
  have hρ : (m.atScale ε D).g.ρ = (1 + r ^ 2) / ε ^ 2 := by rw [atScale_ρ m D hε' hX.ne', hr]
  have e3 : (m.atScale ε D).g.coeff3 =
      2 * (r / ε) + ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) / M := by
    rw [coeff3, hσ, hMdef, ← hDt]; rfl
  have e2 : (m.atScale ε D).g.coeff2 (m.atScale ε D).Q =
      (1 + r ^ 2) / ε ^ 2 + (2 * (r / ε) * (ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t)) -
        (κ - K)) / M := by
    rw [coeff2, hσ, hρ, hQ', hMdef, ← hDt]; rfl
  have e1 : (m.atScale ε D).g.coeff1 (m.atScale ε D).Q =
      (ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
        2 * (r / ε) * (κ - K)) / M := by
    rw [coeff1, hσ, hρ, hQ', hMdef, ← hDt]; rfl
  have e0 : (m.atScale ε D).g.coeff0 (m.atScale ε D).Q = (1 + r ^ 2) / ε ^ 2 * K / M := by
    have hL : (m.atScale ε D).g.L ≠ 0 := mul_ne_zero hε' hX.ne'
    have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε']
    rw [Model.coeff0_eq _ hL hZ', hρ, atScale_K m D hε', ← hKdef, hMdef]; rfl
  have hid := hurwitzDet_scaled_eq (M := M) (K := K) (κ := κ) (r := r) (t := t) hM.ne' hε'
  have hF : 0 < 4 * κ * r ^ 2 / ((1 + r ^ 2) ^ 2 * M ^ 3 * ε ^ 4) := by positivity
  constructor
  · intro hup
    have htC : c * ε ^ 2 + C * ε ^ 4 ≤ t := by
      rw [hDl] at hup
      rw [ht, le_sub_iff_add_le, le_div_iff₀ hdl0]; linarith
    have hP := Hup t htC
    obtain ⟨hKt, ht1⟩ := small_shift hκ hK hε hε1 ((lt_div_iff₀ (by positivity)).mp hεK)
      hC.le htC
    unfold Model.Routh
    rw [e3, e2, e1, e0]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · apply div_pos _ hM
      have : ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
          2 * (r / ε) * (κ - K) = 2 * r / ε * (κ * t + K) := by
        field_simp; ring
      rw [this]; positivity
    · linarith [mul_pos hF hP, hid]
  · intro hdn
    have htC : t ≤ c * ε ^ 2 - C * ε ^ 4 := by
      rw [hDl] at hdn
      rw [ht, sub_le_iff_le_add, div_le_iff₀ hdl0]; linarith
    have ht1 : -1 ≤ t := by
      have : 0 < D / (ε * (2 * r * κ / (1 + r ^ 2))) := div_pos hD hdl0
      rw [ht]; linarith
    have hP := Hdn t ht1 htC
    unfold Model.RouthViolation
    rw [e3, e2, e1, e0]
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    linarith [mul_neg_of_pos_of_neg hF hP, hid]

end VSM

end powerlib.GFM.Line
