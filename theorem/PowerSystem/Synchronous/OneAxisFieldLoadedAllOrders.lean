import theorem.PowerSystem.Synchronous.OneAxisFieldLoaded
import theorem.ParametricResonance.SmoothForcedOrbitAllOrders
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedThird

/-! # The loaded one-axis machine on its threshold at every order: `Q = Δ₃ = 0`

`OneAxisFieldLoaded.Loaded.orbit_at_threshold` decides the pumped loaded one-axis machine on its
threshold `|g/2| = |λ₁|` by the sign of `D₀ Q` (`Q = thresholdQuad`), and
`Loaded.orbit_at_threshold_third` decides `Q = 0` by the sign of the third-order quantity `Δ₃`.
This file treats `Q = 0` at every order through `SmoothAllOrders.smooth_orbit_all_orders`:
* the machine field is analytic (`Loaded.contDiff_field` at the order `ω`,
  `ContDiffAt.analyticAt`), so the variational matrix along the small forced orbits is a power
  series `A + ε(A₀' + Re{A₁ e^{2jνt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`A₁ = smA1`, the pump matrix);
* its critical exponent (`Loaded.kappa`, `SeriesAllOrders.seriesKappa` in the machine's modal
  coordinates `P = [Re r, −Im r, r₃]`, `Q = [2 Re u; 2 Im u; u₃]`, field pole `−σ`, `ω = 2ν`,
  `T = π/ν`) has `κ₀ = 0`, `κ₁ = −Δ/(2s) = 0` on `Q = 0`, and
  `κ₂ = −Δ₃/(2sT)` for the third-order response `y₃` of `orbit_at_threshold_third`, with
  `s = −Re λ₁ = (D̂/(4H))(σ/τ + ν²)/(σ² + ν²)` (`SmoothAllOrders.analytic_kappa_low`,
  `Loaded.shift_norm_sq`), in harmonic closed form `κ₂ = −T harmG G 2/(2s)` for the graded
  harmonic recursion `G = Loaded.harmData` of the explicit `A₂`, `A₃`
  (`Loaded.delta3_harmonic`);
* the first nonvanishing `κₖ` decides the nonlinear forced orbit for all small `ε > 0`
  (`κₖ < 0` locally exponentially stable, `κₖ > 0` unstable), and if every `κₖ` vanishes, `−1`
  is an exact Floquet multiplier of the orbit (`orbit_threshold_all_orders`);
* in the doubly degenerate case `Q = Δ₃ = 0`, stated on the raw data as `harmG G 2 = 0`:
  `κ₀ = κ₁ = κ₂ = 0`, and the first nonvanishing `κₖ`, `k ≥ 3`, decides
  (`orbit_doubly_degenerate`).

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` (same Model boundary: the Hopf point,
  `σ > 0`, `D₀ ≠ 0`, `H, ω₀, T'_{d0}, ν > 0`, `X'_d + X_e`, `X_q + X_e`, `X_d + X_e > 0`,
  `D̂ > 0`, the threshold in closed form), and `Q = thresholdQuad = 0`.
* The coefficients `Rₙ`, and with them every `κₖ`, are determined by the field
  (`SmoothAllOrders.jacobian_series_unique`); `κ₃` is in harmonic closed form in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean` (`Loaded.kappa3_harmonic`,
  with `R₂ = A₄` from `ForcedOrbitFourth.jacobian_coeff_four`), and `κ₄` when `κ₃ = 0` in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaFour.lean` (`Loaded.kappa4_harmonic`,
  with `R₃ = A₅` from `ForcedOrbitFifth.jacobian_coeff_five`); `κₖ` for `k ≥ 5` is not reduced
  to closed form;
  `Δ₃`, `y₃` and `B₃` are in harmonic closed form in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` (`Loaded.delta3_harmonic`,
  `Loaded.third_order_response`, `Loaded.smB3_point`); `harmG G 2` as one rational expression
  in the machine data: `Loaded.harmG_two_closed`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoClosed.lean`). For `D₀ < 0`
  it is positive on `Q = 0` (`Loaded.harmG_two_pos`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoStable.lean`), so the doubly
  degenerate case `Q = Δ₃ = 0` occurs only for `D₀ > 0` (and `σ < 11/10 ν`,
  `Loaded.harmG_two_pos_region`); there `κ₃ > 0` and the forced orbit is unstable
  (`Loaded.kappa3_pos`, `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThreeLocus.lean`);
  it does occur
  (`Loaded.exists_threshold_harmG_two_sign`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoMixed.lean`).
* Conclusions for all sufficiently small `ε > 0`; constants and radii are existential.

Source: the open items of `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean` (Model
boundary: "Not covered: `Δ₃` in closed form, `Q = Δ₃ = 0`");
`SmoothAllOrders.smooth_orbit_all_orders`, `SmoothAllOrders.analytic_kappa_low`,
`Loaded.orbit_at_threshold_third`, `Loaded.delta3_harmonic`, `Loaded.eigen_data`,
`BlockAveraging.modal_three`, `Loaded.pump_norm_sq`, `Loaded.thresholdSign_eq`.

Results.
* `Loaded.kappa` — the coefficients of the critical exponent of the machine on the threshold.
* `Loaded.orbit_threshold_all_orders` — `Q = 0` at every order: `κ₀ = κ₁ = 0`,
  `κ₂ = −Δ₃/(2sT) = −T harmG G 2/(2s)`, the first nonvanishing `κₖ` decides, the flat case.
* `Loaded.orbit_doubly_degenerate` — `Q = 0`, `harmG G 2 = 0` (`Δ₃ = 0`): `κ₀ = κ₁ = κ₂ = 0`,
  decided by the first nonvanishing `κₖ`, `k ≥ 3`.

Corrections.
None: an extension (the case `Q = Δ₃ = 0` left open by `OneAxisFieldLoaded`).
`orbit_doubly_degenerate` formerly took `Δ₃ = 0` for some `π/ν`-periodic third-order response
`y₃`; it now takes `harmG G 2 = 0` on the explicit harmonic data, which that hypothesis implies
(every such `y₃` gives the same `κ₂ = −Δ₃/(2sT)`, and `y3` is one), so the theorem is stronger.

Family and connection conclusions.
None: static evidence on the nonlinear driven machine (forced orbit, Floquet multipliers, local
exponential stability and instability); no family membership is stated.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

set_option maxSynthPendingDepth 3

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator ContDiff
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smA1 smJ)
open powerlib.ParametricResonance.ForcedOrbitSecond (smB2 orbitMixed)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight physJ modalP modalQ expS)
open powerlib.ParametricResonance.SeriesAllOrders (seriesKappa physSeries)
open Transform (complexSymm)

namespace Loaded

variable (m : Loaded)

/-- The coefficients `κₖ` of the critical exponent of the loaded machine for a coefficient series
`R` of its variational matrix (`SeriesAllOrders.seriesKappa` in the modal coordinates
`P = modalP r r₃`, `Q = modalQ u u₃`, field pole `−σ`, `ω = 2ν`, `T = π/ν`, `A₀' = shiftMatrix`,
`A₁ = smA1`). -/
def kappa (R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) : ℝ :=
  seriesKappa (physSeries (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
      !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) R)
    (2 * Real.pi / (2 * m.ν)) (expS !![-m.sigma] (2 * Real.pi / (2 * m.ν))) k

set_option maxHeartbeats 4000000 in
/-- **`Q = 0` at every order.** At the Hopf point, for `D̂ > 0` on the threshold in closed form
(the hypotheses of `orbit_at_threshold`) with `Q = thresholdQuad = 0`: the variational matrix
along the small forced orbits `y` is `A + ε(A₀' + Re{A₁ e^{2jνt}}) + ε² ∑ₙ εⁿ Rₙ(t)` for a
geometrically bounded continuous `R`; its critical exponent has `κ₀ = κ₁ = 0` and, for the
third-order response `y₃` (`orbit_at_threshold_third`), `κ₂ = −Δ₃/(2sT)` with
`Δ₃ = RemainderThird.physThird P Q (−σ) 2ν A₀' A₁ R2 (smDx y₃ + smB3)`,
`s = (D̂/(4H))(σ/τ + ν²)/(σ² + ν²)`, `T = π/ν`; the first nonvanishing `κₖ` decides for all
small `ε > 0`: `κₖ < 0` the forced orbit (`‖y‖ ≤ cε`) is locally exponentially stable, `κₖ > 0`
it is unstable from every initial time; if every `κₖ` vanishes, `−1` is an exact Floquet
multiplier of the orbit (real eigenvector, no multiplier of modulus `> 1`)
(`SmoothAllOrders.smooth_orbit_all_orders`, `SmoothAllOrders.analytic_kappa_low`). -/
@[tmio M, powerlib_domain] theorem orbit_threshold_all_orders (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    ∃ R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) → (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) →
        ∀ t, smJ m.field m.point m.Vh (2 * m.ν) m.shiftMatrix ε t (y t) =
          physJ (matX m.field m.point) m.shiftMatrix (smA1 m.field m.point m.Vh m.z)
            (fun ε t => ∑' n, ε ^ n • R n t) (2 * m.ν) ε t) ∧
      m.kappa R 0 = 0 ∧ m.kappa R 1 = 0 ∧
      (∀ y₃ : ℝ → Fin 3 → ℝ, (∀ t, y₃ (t + 2 * Real.pi / (2 * m.ν)) = y₃ t) →
        (∀ t, HasDerivAt y₃ (matX m.field m.point *ᵥ y₃ t + ForcedOrbitThird.smH3 m.field
          m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t) →
        m.kappa R 2 = -(RemainderThird.physThird (modalP m.rightVec m.fieldRight)
            (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
            (smA1 m.field m.point m.Vh m.z) m.R2
            (fun t => smDx m.field m.point (y₃ t) +
              ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) /
          (2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) *
            (2 * Real.pi / (2 * m.ν))))) ∧
      m.kappa R 2 = -(2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData 2 /
          (2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))))) ∧
      ∃ c, 0 ≤ c ∧
        (∀ k, (∀ j < k, m.kappa R j = 0) →
          (m.kappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
              (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
              (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
                m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) +
                  ε • (m.shiftMatrix *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
                IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
                  m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
                  (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < m.kappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
              (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
              (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
                m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) +
                  ε • (m.shiftMatrix *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
                  m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
                  (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖)) ∧
        ((∀ k, m.kappa R k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
            (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
            (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
              m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
            (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => smJ m.field m.point m.Vh
              (2 * m.ν) m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ m.field m.point m.Vh (2 * m.ν)
              m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) 0).map (algebraMap ℝ ℂ)),
              ‖μ‖ ≤ 1) := by
  -- the modal data of the machine (`eigen_data`, `BlockAveraging.modal_three`)
  obtain ⟨hr, hu, hur, hr3, hu3, hur3⟩ := m.eigen_data hH hT ha hq hd hω hν hD0 hβ hγ
  obtain ⟨hQP, hPQ, hA0', hL, hR⟩ := BlockAveraging.modal_three hν.ne' hr hu hur hr3 hu3 hur3
  have hA0 : modalQ m.leftVec m.fieldLeft * matX m.field m.point *
      modalP m.rightVec m.fieldRight = fromBlocks (complexSymm 0 (2 * m.ν / 2)) 0 0
        !![-m.sigma] := by
    rw [hA0', mul_div_cancel_left₀ _ two_ne_zero]
  have hsr := ThreeStateThirdOrder.rho_one hν (neg_lt_zero.2 hσ)
  obtain ⟨hre, hnorm⟩ := m.shift_norm_sq hω.ne' hν.ne' hσ
  have hz := m.forced_response hH hT ha hq hd hν hβ hγ
  have hω2 : (0 : ℝ) < 2 * m.ν := by positivity
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  -- the threshold `|g/2|² = |λ₁|²` from its closed form (`pump_norm_sq`, `thresholdSign_eq`)
  have hgap : ‖m.pump / 2‖ ^ 2 -
        (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) =
      (1 / m.tau ^ 2 + m.ν ^ 2) /
          (144 * m.ν ^ 6 * (m.ν ^ 2 + m.sigma ^ 2) * (4 * m.ν ^ 2 + m.sigma ^ 2)) *
        ((m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
            ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
              (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
              4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) -
          36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2) := by
    obtain ⟨-, -, hM⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
    have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by simp
    rw [norm_div, div_pow, m.pump_norm_sq hH hT ha hd hω hν hD0 hβ hγ hσ, hM, h2]
    have hν0 : m.ν ≠ 0 := hν.ne'
    have hH0 : m.H ≠ 0 := hH.ne'
    have h1 : m.ν ^ 2 + m.sigma ^ 2 ≠ 0 := by positivity
    have h3 : m.sigma ^ 2 + m.ν ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hthr : ‖m.pump / 2‖ ^ 2 =
      (m.Dh / (4 * m.H)) ^ 2 * ((1 / m.tau ^ 2 + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) := by
    rw [← sub_eq_zero, hgap, hthr', sub_self, mul_zero]
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
  obtain ⟨hyp, hyd⟩ := m.second_order_response hH hT ha hq hd hν hβ hγ hσ
  have hs : (physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))).re < 0 := by
    rw [hL, hR, hre]
    have : 0 < (m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2) := by positivity
    have : 0 < m.Dh / (4 * m.H) := by positivity
    nlinarith
  have hbd : ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))‖ ^ 2 =
      ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ
        star (physRight (modalP m.rightVec m.fieldRight))) / 2‖ ^ 2 := by
    rw [hL, hR, hnorm, hA1]
    exact hthr.symm
  have hR2 : (fun t => smDx m.field m.point (m.y2 t) +
      smB2 m.field m.point m.Vh (2 * m.ν) m.z t) = m.R2 :=
    funext (m.R2_eq ha.ne' hq.ne' hH.ne' hT.ne')
  -- `Δ = 0` on `Q = 0`
  have hΔ := (m.orbit_at_threshold_third hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ).1
  -- the field is analytic
  have hF : AnalyticAt ℝ m.field m.point :=
    (m.contDiff_field ha.ne' hq.ne' (n := ω)).contDiffAt.analyticAt
  obtain ⟨R, hRc, hRb, hRJ, c, hc, hverd, hflat⟩ :=
    SmoothAllOrders.smooth_orbit_all_orders hF m.field_point hω2 hPQ hQP _ hA0 hsr hz
      m.shiftMatrix hs hbd
  obtain ⟨C, r, hr0, hRb'⟩ := hRb
  have hden : 2 * -(physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ
      (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ physRight (modalP m.rightVec m.fieldRight))).re =
      2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) := by
    rw [hL, hR, hre]; ring
  have k0 : m.kappa R 0 = 0 := by
    rw [kappa, seriesKappa, CriticalBranch.kappaCoeff]
  have hk2 : ∀ y₃ : ℝ → Fin 3 → ℝ, (∀ t, y₃ (t + 2 * Real.pi / (2 * m.ν)) = y₃ t) →
      (∀ t, HasDerivAt y₃ (matX m.field m.point *ᵥ y₃ t + ForcedOrbitThird.smH3 m.field
        m.point m.Vh (2 * m.ν) m.shiftMatrix m.z m.y2 t) t) →
      m.kappa R 2 = -(RemainderThird.physThird (modalP m.rightVec m.fieldRight)
          (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
          (smA1 m.field m.point m.Vh m.z) m.R2
          (fun t => smDx m.field m.point (y₃ t) +
            ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) /
        (2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))) *
          (2 * Real.pi / (2 * m.ν)))) := fun y₃ h3p h3d => by
    obtain ⟨-, k2⟩ := SmoothAllOrders.analytic_kappa_low hF m.field_point hω2 hPQ hQP _ hA0 hsr
      hz m.shiftMatrix hyp hyd h3p h3d hs hRc hr0 hRb' hRJ
    rw [hR2] at k2
    rw [kappa, k2 hΔ, hden]
  -- `κ₂` in harmonic closed form (`third_order_response`, `delta3_harmonic`)
  have hk2h : m.kappa R 2 = -(2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData 2 /
      (2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))))) := by
    obtain ⟨h3p, h3d⟩ := m.third_order_response hH hT ha hq hd hν hβ hγ hσ
    rw [hk2 m.y3 h3p h3d,
      (m.delta3_harmonic hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ).2.2]
    have hT0 : 2 * Real.pi / (2 * m.ν) ≠ 0 := by positivity
    rw [sq, mul_assoc, mul_comm (2 * (m.Dh / (4 * m.H) * _)), mul_div_mul_left _ _ hT0]
  refine ⟨R, hRc, ⟨C, r, hr0, hRb'⟩, hRJ, k0, ?_, hk2, hk2h, c, hc, hverd, hflat⟩
  obtain ⟨k1, -⟩ := SmoothAllOrders.analytic_kappa_low hF m.field_point hω2 hPQ hQP _ hA0 hsr
      hz m.shiftMatrix hyp hyd (ForcedOrbitThird.third_response (F := m.field) (q0 := m.point)
        (Vh := m.Vh) hω2 (ForcedOrbit.exists_minv_of_modal hω2 hPQ hQP _ hA0 hsr).choose_spec.1
        (ForcedOrbit.exists_minv_of_modal hω2 hPQ hQP _ hA0 hsr).choose_spec.2 m.shiftMatrix
        m.z (continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt) hyp).1
      (ForcedOrbitThird.third_response (F := m.field) (q0 := m.point)
        (Vh := m.Vh) hω2 (ForcedOrbit.exists_minv_of_modal hω2 hPQ hQP _ hA0 hsr).choose_spec.1
        (ForcedOrbit.exists_minv_of_modal hω2 hPQ hQP _ hA0 hsr).choose_spec.2 m.shiftMatrix
        m.z (continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt) hyp).2.1
      hs hRc hr0 hRb' hRJ
  rw [kappa, k1, hR2, hΔ, zero_div, neg_zero]

/-- **The doubly degenerate case `Q = Δ₃ = 0`.** At the Hopf point, for `D̂ > 0` on the threshold
in closed form with `Q = thresholdQuad = 0`, and `Δ₃ = 0` stated on the raw machine data as
`harmG G 2 = 0` for the graded harmonic recursion `G = harmData` (`Δ₃ = (π/ν)² harmG G 2`,
`delta3_harmonic`; `orbit_at_threshold_third`, whose verdicts are then silent): the second- and
third-order coefficients of the critical exponent vanish, `κ₀ = κ₁ = κ₂ = 0`
(`orbit_threshold_all_orders`), and the first nonvanishing `κₖ`, `k ≥ 3`, decides the nonlinear
forced orbit for all small `ε > 0`: `κₖ < 0` it is locally exponentially stable, `κₖ > 0` it is
unstable from every initial time; if every `κₖ` vanishes, `−1` is an exact Floquet multiplier
of the orbit with no multiplier of modulus `> 1`. -/
@[tmio M, powerlib_domain] theorem orbit_doubly_degenerate (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (hΔ₃ : CoupledThirdOrder.harmG m.harmData 2 = 0) :
    ∃ R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) → (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) →
        ∀ t, smJ m.field m.point m.Vh (2 * m.ν) m.shiftMatrix ε t (y t) =
          physJ (matX m.field m.point) m.shiftMatrix (smA1 m.field m.point m.Vh m.z)
            (fun ε t => ∑' n, ε ^ n • R n t) (2 * m.ν) ε t) ∧
      m.kappa R 0 = 0 ∧ m.kappa R 1 = 0 ∧ m.kappa R 2 = 0 ∧
      ∃ c, 0 ≤ c ∧
        (∀ k, 3 ≤ k → (∀ j, 3 ≤ j → j < k → m.kappa R j = 0) →
          (m.kappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
              (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
              (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
                m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) +
                  ε • (m.shiftMatrix *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → Fin 3 → ℝ),
                IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
                  m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
                  (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < m.kappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
              (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
              (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
                m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) +
                  ε • (m.shiftMatrix *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
                  m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
                  (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖)) ∧
        ((∀ k, m.kappa R k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
            (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
            (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
              m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
            (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => smJ m.field m.point m.Vh
              (2 * m.ν) m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ m.field m.point m.Vh (2 * m.ν)
              m.shiftMatrix ε t (y t)) (2 * Real.pi / (2 * m.ν)) 0).map (algebraMap ℝ ℂ)),
              ‖μ‖ ≤ 1) := by
  obtain ⟨R, hRc, hRb, hRJ, k0, k1, -, hk2, c, hc, hverd, hflat⟩ :=
    m.orbit_threshold_all_orders hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  have k2 : m.kappa R 2 = 0 := by rw [hk2, hΔ₃, mul_zero, zero_div, neg_zero]
  refine ⟨R, hRc, hRb, hRJ, k0, k1, k2, c, hc, fun k hk3 hk => hverd k fun j hj => ?_, hflat⟩
  rcases lt_or_ge j 3 with h3 | h3
  · interval_cases j
    exacts [k0, k1, k2]
  · exact hk j h3 hj

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
