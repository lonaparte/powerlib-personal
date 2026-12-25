import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoMixed
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRegionCertSum
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRegionCertStar

/-! # The loaded one-axis machine: `harmG harmData 2 > 0` on `Q = 0` for `D₀ > 0`, `σ ≥ 11/10 ν`

On the threshold with `Q = thresholdQuad = 0` the sign of `Δ₃ = (π/ν)² harmG harmData 2` is the
sign of `G̃` at the root `x = ω₀K₁δ/(2H)` of `Q` (`Loaded.harmG_two_remainder`), and by the sign
rule `HarmTwoSign.gTil_sign_rule` it is the sign of `mSum` wherever `P* > 0`. For `D₀ < 0` both
are positive (`OneAxisFieldLoadedHarmonicTwoStable`); for `D₀ > 0` the sign is not constant
(`Loaded.exists_threshold_harmG_two_sign`). This file proves that it is positive on the explicit
region `σ ≥ 11/10 ν`:
* `HarmTwoSign.region_pos`: for `ν > 0`, `s ≥ 11/10 ν`, `−s < u < 0`, `T ≥ 0` and
  `discQ(s, u, ν, T) ≥ 0`: `P* > 0` and `mSum > 0`. In `p = s − 11/10 ν ≥ 0`,
  `w = −u/(s + u) > 0` this is `pStarW > 0`, `mSumW > 0` where `discQW ≥ 0`
  (`HarmTwoSign.pStarW_pos`, `HarmTwoSign.mSumW_pos`, certificates in
  `OneAxisFieldLoadedHarmonicTwoRegionCertStar`, `…RegionCertSum`), through the changes of
  variables `HarmTwoSign.pStar_subst`, `HarmTwoSign.mSum_subst`, `HarmTwoSign.discQ_subst`.
* `HarmTwoLocus.gTil_pos_region`: `G̃ > 0` at every root of `Q` for `e < 0 < e + s`,
  `s ≥ 11/10 ν` (at a root `discQ = (2 a x + b′ t)² ≥ 0`).
* `Loaded.harmG_two_pos_region`, `Loaded.orbit_at_threshold_third_region`: for `D₀ > 0` and
  `σ ≥ 11/10 ν`, under the hypotheses of `orbit_at_threshold_third` (Hopf point, threshold with
  `D̂ > 0`, `Q = 0`): `harmG harmData 2 > 0`, `Δ₃ > 0`, and for all small `ε > 0` the
  `π/ν`-periodic forced orbit of size `O(ε)` is locally exponentially stable.

Scope.
* The region `σ ≥ 11/10 ν` (with `D₀ > 0`, any `τ`, `t = cot δ₀`, `x`) is a certified
  sub-region; it is not sharp. The sharp threshold of "`G̃ > 0` at every real root of `Q`" is
  `cStar ≈ 1.0627101267`, `8219/7734 < cStar ≤ 6321/5948` (`Loaded.harmG_two_pos_iff_cStar`,
  `OneAxisFieldLoadedHarmonicTwoSharp.lean`); below it all three fibre types of
  `HarmTwoSign.gTil_fiber_signs` occur. Hence the doubly degenerate set `Q = 0 = harmG harmData 2`
  (`D₀ > 0`, `P* = 0`) lies in `σ < cStar ν` (`Loaded.doubly_degenerate_lt_cStar`); there `κ₃ > 0`
  and the forced orbit is unstable (`Loaded.doubly_degenerate_nK3_pos`, `Loaded.kappa3_pos`,
  `OneAxisFieldLoadedKappaThreeVerdict.lean`, `OneAxisFieldLoadedKappaThreeLocus.lean`).

Source: `HarmTwoSign.gTil_sign_rule`, `Loaded.harmG_two_remainder`,
`Loaded.orbit_at_threshold_third_remainder` (`OneAxisFieldLoadedHarmonicTwoMixed`);
`HarmTwoSign.pStarW_pos` (`OneAxisFieldLoadedHarmonicTwoRegionCertStar`),
`HarmTwoSign.mSumW_pos` (`OneAxisFieldLoadedHarmonicTwoRegionCertSum`); the changes of variables
(`OneAxisFieldLoadedHarmonicTwoRegionSub`, `…RegionSubStarW`); `Loaded.harmG_two_locus`
(`OneAxisFieldLoadedHarmonicTwoLocus`); P. Kundur, *Power System Stability and Control* (1994)
§12.3 (the one-axis coefficients `K₁ … K₄`).

Results.
* `HarmTwoSign.region_pos` — `P* > 0`, `mSum > 0` on `s ≥ 11/10 ν`, `−s < u < 0`, `discQ ≥ 0`.
* `HarmTwoLocus.gTil_pos_region` — `G̃ > 0` on `Q = 0` for `e < 0 < e + s`, `s ≥ 11/10 ν`.
* `Loaded.harmG_two_pos_region` — `harmG harmData 2 > 0` on the threshold with `Q = 0`,
  `D₀ > 0`, `σ ≥ 11/10 ν`.
* `Loaded.orbit_at_threshold_third_region` — there `Δ₃ > 0` and the forced orbit is stable.

Corrections.
None: an extension (a certified region of stability for `D₀ > 0`, left open in
`OneAxisFieldLoadedHarmonicTwoMixed`, whose regions were described numerically only).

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
open Loaded (machineQuad quadXX quadXT)

namespace HarmTwoSign

/-- **`P* > 0` and `mSum > 0` on the region `s ≥ 11/10 ν`, `−s < u < 0`** (`D₀ > 0`, `e < 0`),
for every `T ≥ 0` with `discQ ≥ 0` (where `Q` has real roots): with `p = s − 11/10 ν`,
`w = −u/(s + u)`, `(1 + w)¹² P* = pStarW`, `(1 + w)⁶ mSum = mSumW`, `(1 + w)² discQ = discQW`
(`pStar_subst`, `mSum_subst`, `discQ_subst`) and `pStarW_pos`, `mSumW_pos`. -/
@[tmio M, powerlib_domain] theorem region_pos (s u ν T : ℝ) (hν : 0 < ν) (hc : 11 / 10 * ν ≤ s)
    (hu : u < 0) (hsu : 0 < s + u) (hT : 0 ≤ T) (hd : 0 ≤ discQ s u ν T) :
    0 < pStar s u ν T ∧ 0 < mSum s u ν T := by
  obtain ⟨p, rfl⟩ : ∃ p, s = 11 / 10 * ν + p := ⟨s - 11 / 10 * ν, by ring⟩
  have hp : 0 ≤ p := by linarith
  have hw : 0 < -u / (11 / 10 * ν + p + u) := div_pos (neg_pos.2 hu) hsu
  have hsub : u * (1 + -u / (11 / 10 * ν + p + u)) =
      -((11 / 10 * ν + p) * (-u / (11 / 10 * ν + p + u))) := by
    have hI : (11 / 10 * ν + p + u) * (11 / 10 * ν + p + u)⁻¹ = 1 := mul_inv_cancel₀ hsu.ne'
    rw [neg_div, div_eq_mul_inv]
    linear_combination (-u) * hI
  generalize -u / (11 / 10 * ν + p + u) = w at hw hsub
  have h1 : 0 < 1 + w := by linarith
  have hD : 0 ≤ discQW p w ν T := by
    rw [← discQ_subst p w u ν T hsub]; positivity
  have hP := pStar_subst p w u ν T hsub
  have hM := mSum_subst p w u ν T hsub
  have hP' := pStarW_pos p w ν T hp hw.le hν hT hD
  have hM' := mSumW_pos p w ν T hp hw.le hν hT hD
  rw [← hP] at hP'
  rw [← hM] at hM'
  exact ⟨pos_of_mul_pos_right hP' (by positivity), pos_of_mul_pos_right hM' (by positivity)⟩

end HarmTwoSign

namespace HarmTwoLocus

/-- **`G̃ > 0` on the threshold quadratic for `e < 0 < e + s`, `s ≥ 11/10 ν`.** For `ν > 0`,
`s ≥ 11/10 ν`, `e < 0 < e + s` (`D₀ > 0`) and `Q = machineQuad e s ν x t = 0`:
`gTil e s ν t x > 0` (`gTil_sign_rule`: `discQ = (2 a x + b′ t)² ≥ 0` at the root, and then
`sign G̃ = sign mSum` because `P* > 0`; `region_pos`). -/
@[tmio M, powerlib_domain] theorem gTil_pos_region (e s ν t x : ℝ) (hν : 0 < ν)
    (hc : 11 / 10 * ν ≤ s) (he : e < 0) (hes : 0 < e + s) (hQ : machineQuad e s ν x t = 0) :
    0 < gTil e s ν t x := by
  obtain ⟨u, rfl⟩ : ∃ u, e = -s - u := ⟨-s - e, by ring⟩
  have hs : 0 < s := by nlinarith
  obtain ⟨-, -, hw, hP, -, -⟩ := HarmTwoSign.gTil_sign_rule s u ν t x hs hν hQ
  have hd : 0 ≤ HarmTwoSign.discQ s u ν (t ^ 2) := by rw [← hw]; positivity
  obtain ⟨hP', hM'⟩ := HarmTwoSign.region_pos s u ν (t ^ 2) hν hc (by linarith) (by linarith)
    (by positivity) hd
  have h := hP hP'
  rw [sign_pos hM'] at h
  exact sign_eq_one_iff.1 h

end HarmTwoLocus

namespace Loaded

variable (m : Loaded)

set_option maxHeartbeats 1000000 in
/-- **`harmG harmData 2 > 0` on `Q = 0` for `D₀ > 0`, `σ ≥ 11/10 ν`.** At the Hopf point, on the
threshold `hthr'` with `D̂ > 0` and `Q = thresholdQuad = 0`, for `D₀ > 0` and `σ ≥ 11/10 ν`:
`harmG harmData 2 > 0` (`harmG_two_locus`, `gTil_pos_region`). -/
@[tmio M, powerlib_domain] theorem harmG_two_pos_region (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : 0 < m.D0) (hc : 11 / 10 * m.ν ≤ m.sigma)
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
  obtain ⟨F, hF, hG⟩ := m.harmG_two_remainder hH hT ha hq hd hω hν hD0.ne' hβ hγ hσ hD hthr' hQ
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have he : -1 / m.tau < 0 := div_neg_of_neg_of_pos (by norm_num) hτ
  have hes : 0 < -1 / m.tau + m.sigma := by
    have h2 : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [sigma]; ring
    rw [h2]; positivity
  have hQ' := hQ
  simp only [thresholdQuad] at hQ'
  have hGt := gTil_pos_region (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H))) hν hc he hes hQ'
  have hdiv := division (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H)))
  rw [hQ', mul_zero, zero_add] at hdiv
  have hC : 0 < divC m.sigma m.ν := by simp only [divC]; positivity
  have h3 : 0 < quadXX m.sigma m.ν ^ 3 := by simp only [quadXX]; positivity
  have hL : 0 < remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
      (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
      remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) := by
    have h : 0 < divC m.sigma m.ν * (remQ1 (-1 / m.tau) m.sigma m.ν
        (Real.cos m.δ0 / Real.sin m.δ0) * (Real.cos m.δ0 / Real.sin m.δ0) *
        (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) := by
      rw [← hdiv]; exact mul_pos h3 hGt
    exact pos_of_mul_pos_right h hC.le
  rw [hG]; exact mul_pos hF hL

/-- **The threshold orbit on `Q = 0` is stable for `D₀ > 0`, `σ ≥ 11/10 ν`.** At the Hopf point,
on the threshold `hthr'` with `D̂ > 0` and `Q = thresholdQuad = 0`, for `D₀ > 0` and
`σ ≥ 11/10 ν`: `Δ₃ = RemainderThird.physThird …` along `y₃ = m.y3` is positive
(`harmG_two_pos_region`, `delta3_harmonic`), and for all small `ε > 0` there is a
`π/ν`-periodic forced orbit of size `O(ε)` that is locally exponentially stable
(`orbit_at_threshold_third`). -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold_third_region (hH : 0 < m.H)
    (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe)
    (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : 0 < m.D0) (hc : 11 / 10 * m.ν ≤ m.sigma)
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
  obtain ⟨-, -, h⟩ := m.orbit_at_threshold_third hH hT ha hq hd hω hν hD0.ne' hβ hγ hσ hD hthr' hQ
  obtain ⟨h3p, h3d⟩ := m.third_order_response hH hT ha hq hd hν hβ hγ hσ
  obtain ⟨-, c, hc', hstab, -⟩ := h m.y3 h3p h3d
  obtain ⟨-, -, hphys⟩ :=
    m.delta3_harmonic hH hT ha hq hd hω hν hD0.ne' hβ hγ hσ hD hthr' hQ
  have hpos : 0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight)
      (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
      (smA1 m.field m.point m.Vh m.z) m.R2
      (fun t => smDx m.field m.point (m.y3 t) +
        ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) := by
    rw [hphys]
    exact mul_pos (by positivity)
      (m.harmG_two_pos_region hH hT ha hq hd hω hν hD0 hc hβ hγ hσ hD hthr' hQ)
  exact ⟨hpos, c, hc', hstab hpos⟩

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
