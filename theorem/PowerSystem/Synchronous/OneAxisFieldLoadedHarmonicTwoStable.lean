import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRoots

/-! # The loaded one-axis machine: for `D₀ < 0` the threshold orbit on `Q = 0` is stable

At the Hopf point on the threshold, `orbit_at_threshold` decides the forced orbit by the sign of
`D₀ Q` (`Q = thresholdQuad`) and is silent on `Q = 0`; there `orbit_at_threshold_third` decides by
the sign of `Δ₃`, and `delta3_harmonic` gives `Δ₃ = (π/ν)² harmG harmData 2`. This file proves
that for `D₀ < 0` (equivalently `e + s < 0`, `e = −1/τ`, `s = σ`) this third-order quantity is
positive, so the forced orbit is locally exponentially stable:
* `HarmTwoLocus.gTil_pos` — `G̃ > 0` on `Q = 0` for `s > 0`, `ν > 0`, `e < −s`: by the
  pseudo-division `a³ G̃ = A · Q + C (q₁ t x + q₀)` (`division`) and the positivity of the
  remainder at the roots of `Q` (`HarmTwoSign.remainder_pos`);
* `Loaded.harmG_two_pos` — `harmG harmData 2 > 0` (`Loaded.harmG_two_locus`: on the threshold
  `harmG harmData 2` is a positive multiple of `G̃`; the multiple is positive as `D̂ > 0`);
* `Loaded.orbit_at_threshold_third_stable` — the verdict: `Δ₃ > 0` and, for all small `ε > 0`,
  a locally exponentially stable forced orbit.
So for `D₀ < 0` (`K₂K₃K₄ > 0`, `thresholdQuad_raw_sign`) the boundary case `Q = 0` of the
threshold verdict joins the stable side `D₀ Q ≤ 0`, and `Δ₃ = 0` does not occur there.

Scope.
* The loaded one-axis machine at its Hopf point, on the threshold with `D̂ > 0`, `Q = 0`, under
  the hypotheses of `orbit_at_threshold_third`, with `D₀ < 0`. The certificates `pStar_pos`,
  `mSum_pos` are for `u = −e − s > 0`; for `D₀ > 0` (`e > −s`) the sign of `G̃` on `Q = 0` is not
  constant (both signs and zero occur):
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoMixed.lean`.

Source: `Loaded.orbit_at_threshold_third` (`OneAxisFieldLoaded`); `Loaded.delta3_harmonic`,
`Loaded.third_order_response` (`OneAxisFieldLoadedThird`); `Loaded.harmG_two_locus`
(`OneAxisFieldLoadedHarmonicTwoLocus`); `HarmTwoLocus.division`
(`OneAxisFieldLoadedHarmonicTwoDivision`); `HarmTwoSign.remainder_pos`
(`OneAxisFieldLoadedHarmonicTwoRoots`).

Results.
* `HarmTwoLocus.gTil_pos` — `G̃ > 0` on `Q = 0`, `s, ν > 0`, `e < −s`.
* `Loaded.harmG_two_pos` — `harmG harmData 2 > 0` on the threshold with `Q = 0`, `D₀ < 0`.
* `Loaded.orbit_at_threshold_third_stable` — `Δ₃ > 0` and the stable forced orbit there.

Corrections.
None: an extension (the sign of `Δ₃` for `D₀ < 0`, left open in `orbit_at_threshold_third`).

Family and connection conclusions.
None: a stability verdict of the loaded one-axis machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Filter Topology Set
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smA1)
open powerlib.ParametricResonance.ForcedOrbitSecond (orbitMixed)
open powerlib.ParametricResonance.BlockAveraging (modalP modalQ)
open CoupledThirdOrder (harmG)
open HarmTwoChain HarmTwoLocus
open Loaded (machineQuad quadXX)

namespace HarmTwoLocus

/-- **`G̃ > 0` on the threshold quadratic for `e < −s`.** For `s > 0`, `ν > 0`, `e + s < 0` and
`Q = machineQuad e s ν x t = 0`: `gTil e s ν t x > 0`. -/
@[tmio M, powerlib_domain] theorem gTil_pos (e s ν t x : ℝ) (hs : 0 < s) (hν : 0 < ν)
    (hes : e + s < 0) (hQ : machineQuad e s ν x t = 0) : 0 < gTil e s ν t x := by
  obtain ⟨u, rfl⟩ : ∃ u, e = -s - u := ⟨-s - e, by ring⟩
  have hu : 0 < u := by linarith
  have hL := HarmTwoSign.remainder_pos s u ν t x hs hu hν hQ
  have hdiv := division (-s - u) s ν t x
  rw [hQ, mul_zero, zero_add] at hdiv
  have ha : 0 < quadXX s ν ^ 3 := by simp only [quadXX]; positivity
  have hC : 0 < divC s ν := by simp only [divC]; positivity
  have h : 0 < quadXX s ν ^ 3 * gTil (-s - u) s ν t x := by rw [hdiv]; exact mul_pos hC hL
  exact pos_of_mul_pos_right h ha.le

end HarmTwoLocus

namespace Loaded

variable (m : Loaded)

set_option maxHeartbeats 1000000 in
/-- **`harmG harmData 2 > 0` on `Q = 0` for `D₀ < 0`.** At the Hopf point, on the threshold
`hthr'` with `D̂ > 0` and `Q = thresholdQuad = 0`, for `D₀ < 0`: `harmG harmData 2 > 0`
(`harmG_two_locus`, `gTil_pos`). -/
@[tmio M, powerlib_domain] theorem harmG_two_pos (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 < 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    0 < harmG m.harmData 2 := by
  have hwcv : m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0) ≠ 0 := by
    intro h0
    have hr : 0 < 36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 := by
      positivity
    rw [← hthr', show (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 =
      (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 2 by ring, h0] at hr
    simp at hr
  have hes : -1 / m.tau + m.sigma < 0 := by
    have h2 : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [sigma]; ring
    rw [h2]; exact div_neg_of_neg_of_pos hD0 (by positivity)
  have hG := gTil_pos (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H))) hσ hν hes hQ
  rw [m.harmG_two_locus hH hT ha hq hd hω hν hD0.ne hβ hγ hσ hthr']
  have h4 : 0 < (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 4 :=
    Even.pow_pos ⟨2, rfl⟩ hwcv
  have hK : 0 < locK (-1 / m.tau) m.sigma m.ν := by simp only [locK]; positivity
  have hW : 0 < wD m.sigma m.ν := by simp only [wD]; positivity
  have hq' : 0 < qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν := by
    simp only [qHD, fS1, fS4, fS9, fS16]; positivity
  exact div_pos (mul_pos (mul_pos h4 hK) hG) (mul_pos (mul_pos (pow_pos hW 2) (by positivity)) hq')

/-- **The threshold orbit on `Q = 0` is stable for `D₀ < 0`.** At the Hopf point, on the threshold
`hthr'` with `D̂ > 0` and `Q = thresholdQuad = 0` (where `orbit_at_threshold` is silent), for
`D₀ < 0`: the third-order quantity `Δ₃ = RemainderThird.physThird … ` along the third-order response
`y₃ = m.y3` is positive (`Δ₃ = (π/ν)² harmG harmData 2`, `delta3_harmonic`, `harmG_two_pos`), and
hence (`orbit_at_threshold_third`) for all small `ε > 0` there is a `π/ν`-periodic forced orbit of
size `O(ε)` that is locally exponentially stable. -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold_third_stable (hH : 0 < m.H)
    (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe)
    (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 < 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
        !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) m.R2
        (fun t => smDx m.field m.point (m.y3 t) +
          ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) ∧
    ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
      (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
      (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
        m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
      ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
        IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
          (Ici s) →
        ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨-, -, h⟩ := m.orbit_at_threshold_third hH hT ha hq hd hω hν hD0.ne hβ hγ hσ hD hthr' hQ
  obtain ⟨h3p, h3d⟩ := m.third_order_response hH hT ha hq hd hν hβ hγ hσ
  obtain ⟨-, c, hc, hstab, -⟩ := h m.y3 h3p h3d
  obtain ⟨-, -, hphys⟩ :=
    m.delta3_harmonic hH hT ha hq hd hω hν hD0.ne hβ hγ hσ hD hthr' hQ
  have hpos : 0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight)
      (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
      (smA1 m.field m.point m.Vh m.z) m.R2
      (fun t => smDx m.field m.point (m.y3 t) +
        ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) := by
    rw [hphys]
    exact mul_pos (by positivity)
      (m.harmG_two_pos hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ)
  exact ⟨hpos, c, hc, hstab hpos⟩

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
