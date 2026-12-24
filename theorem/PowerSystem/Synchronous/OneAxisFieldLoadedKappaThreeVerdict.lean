import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThreeSign
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThree
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRegion

/-! # The loaded one-axis machine: the doubly degenerate set lies in the certified region of `N`

On the doubly degenerate set of the loaded one-axis machine (the hypotheses of
`Loaded.kappa3_harmonic`: Hopf point, threshold in closed form with `D̂ > 0`, `Q = 0`,
`harmG harmData 2 = 0`):
* `D₀ > 0`, because `harmG harmData 2 > 0` on `Q = 0` for `D₀ < 0` (`Loaded.harmG_two_pos`);
* `σ < 11/10 ν`, because `harmG harmData 2 > 0` on `Q = 0` for `D₀ > 0`, `σ ≥ 11/10 ν`
  (`Loaded.harmG_two_pos_region`);
* hence `N = nK3(−1/τ, σ, ν, cot δ₀, ω₀K₁δ/(2H)) > 0` (`KappaThree.nK3_pos`):
  `Loaded.doubly_degenerate_nK3_pos`.
With the closed form `harmG harmData4 3 = −F · N`, `F > 0` (the statement
`Loaded.harmG_four_three_sign` of the closed-form chain), this gives `harmG harmData4 3 < 0`, i.e.
`κ₃ > 0`, and the forced orbit is unstable from every initial time (`Loaded.kappa3_harmonic`):
`Loaded.kappa3_pos_of_sign` takes that closed form as a hypothesis.

Scope.
* The doubly degenerate case of `Loaded.orbit_doubly_degenerate`. The closed form of
  `harmG harmData4 3` (`−F · N` with `F > 0`) is a hypothesis of `Loaded.kappa3_pos_of_sign`; its
  proof is the closed-form chain of `harmG harmData4 3` (`Loaded.harmG_four_three_sign`, with the
  unconditional verdict `Loaded.kappa3_pos`, in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThreeLocus.lean`).

Source: `Loaded.harmG_two_pos` (`OneAxisFieldLoadedHarmonicTwoStable`),
`Loaded.harmG_two_pos_region` (`OneAxisFieldLoadedHarmonicTwoRegion`), `KappaThree.nK3_pos`
(`OneAxisFieldLoadedKappaThreeSign`), `Loaded.kappa3_harmonic` (`OneAxisFieldLoadedKappaThree`).

Results.
* `Loaded.doubly_degenerate_nK3_pos` — on the doubly degenerate set: `D₀ > 0`, `σ < 11/10 ν`,
  `N > 0`.
* `Loaded.kappa3_pos_of_sign` — if `harmG harmData4 3 = −F N` with `F > 0`, then
  `harmG harmData4 3 < 0` and the forced orbit is unstable from every initial time.

Corrections.
None: an extension (the sign of `κ₃` on the doubly degenerate set, open in
`OneAxisFieldLoadedKappaThree`).

Family and connection conclusions.
None: a stability verdict of the loaded one-axis machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Filter Topology Set
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smA1 smJ)
open CoupledThirdOrder (harmG)
open KappaThree (nK3)

namespace Loaded

variable (m : Loaded)

/-- **The doubly degenerate set lies in the certified region.** Under the hypotheses of
`kappa3_harmonic` (`Q = 0`, `harmG harmData 2 = 0`): `D₀ > 0` (`harmG_two_pos`), `σ < 11/10 ν`
(`harmG_two_pos_region`) and `N(−1/τ, σ, ν, cot δ₀, ω₀K₁δ/(2H)) > 0` (`KappaThree.nK3_pos`). -/
@[tmio M, powerlib_domain] theorem doubly_degenerate_nK3_pos
    (hH : 0 < m.H) (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (hΔ₃ : harmG m.harmData 2 = 0) :
    0 < m.D0 ∧ m.sigma < 11 / 10 * m.ν ∧
      0 < nK3 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
        (m.ω₀ * (m.K1δ / (2 * m.H))) := by
  have hD0' : 0 < m.D0 := by
    rcases lt_or_gt_of_ne hD0 with h | h
    · exact absurd hΔ₃
        (ne_of_gt (m.harmG_two_pos hH hT ha hq hd hω hν h hβ hγ hσ hD hthr' hQ))
    · exact h
  have hc : m.sigma < 11 / 10 * m.ν := by
    by_contra h
    push Not at h
    exact absurd hΔ₃
      (ne_of_gt (m.harmG_two_pos_region hH hT ha hq hd hω hν hD0' h hβ hγ hσ hD hthr' hQ))
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have he : -1 / m.tau < 0 := div_neg_of_neg_of_pos (by norm_num) hτ
  have hes : 0 < -1 / m.tau + m.sigma := by
    have h2 : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [sigma]; ring
    rw [h2]; positivity
  have hQ' := hQ
  simp only [thresholdQuad] at hQ'
  exact ⟨hD0', hc, KappaThree.nK3_pos _ _ _ _ _ hν he hes hc hQ'⟩

/-- **`κ₃ > 0` on the doubly degenerate set, given the closed form.** Under the hypotheses of
`kappa3_harmonic`, if `harmG harmData4 3 = −F · N` with `F > 0` (the closed form of
`harmG harmData4 3` at the threshold), then `harmG harmData4 3 < 0` and for all small `ε > 0`
the `π/ν`-periodic forced orbit of size `O(ε)` is unstable from every initial time. -/
@[tmio M, powerlib_domain] theorem kappa3_pos_of_sign
    (hH : 0 < m.H) (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (hΔ₃ : harmG m.harmData 2 = 0)
    (hF : ∃ F, 0 < F ∧ harmG m.harmData4 3 =
      -(F * nK3 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
        (m.ω₀ * (m.K1δ / (2 * m.H))))) :
    harmG m.harmData4 3 < 0 ∧ ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
        m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
      ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
        IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
          (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖ := by
  obtain ⟨-, -, hN⟩ :=
    m.doubly_degenerate_nK3_pos hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ hΔ₃
  obtain ⟨F, hF0, hFe⟩ := hF
  have hneg : harmG m.harmData4 3 < 0 := by
    rw [hFe]; exact neg_neg_of_pos (mul_pos hF0 hN)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, c, hc, -, hunst⟩ :=
    m.kappa3_harmonic hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ hΔ₃
  exact ⟨hneg, c, hc, hunst hneg⟩

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
