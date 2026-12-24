import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedFifthResponse
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThree
import theorem.ParametricResonance.SmoothForcedOrbitFifthBounds

/-! # The loaded one-axis machine: `κ₄` of the critical exponent in harmonic closed form

`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean` gives `κ₃` of the pumped
loaded one-axis machine in the doubly degenerate case `Q = Δ₃ = 0`
(`Loaded.orbit_doubly_degenerate`, `Loaded.kappa3_harmonic`). In the triply degenerate case,
where in addition `κ₃ = 0` (`harmG harmData4 3 = 0`), the forced orbit is decided by `κ₄` (if
nonzero). This file gives `κ₄` through the graded harmonic recursion of the explicit remainders:
* the remainder data `Rh5` (`|h| ≤ 5`, `ForcedOrbitFifth.trigCoeffs5`): grade `0` the harmonics
  of `A₂ = R2` (`Loaded.R2_harmonic`), grade `1` those of `A₃` (`Loaded.R3_harmonic`), grade `2`
  those of `A₄` (`Loaded.R4_harmonic`), grade `3` those of
  `A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`Loaded.R5_harmonic`), all real data of the machine; and the
  recursion `harmData5 = physCoupledN P Q (−σ) 2ν A₀' A₁ 5 Rh5` in the machine's modal
  coordinates;
* `harmG harmData5 4 = ‖a₃‖² − ‖b₃‖² + mixedDet(G₁, G₅) + mixedDet(G₂, G₄)`,
  `G_j = realify2(a_j, b_j)` (`harmData5_four`, `CoupledAllOrders.harmG_pairs`);
* the fourth remainder coefficient of the variational series is `A₅` (`R 3 = A₅`,
  `ForcedOrbitFifth.jacobian_coeff_five` with `Loaded.fifth_order_response`), and, when also
  `harmG harmData4 3 = 0`: `κ₃ = 0`, `harmG harmData5 j = 0` for `j ≤ 3` and
  `κ₄ = −T harmG harmData5 4/(2s)` with `T = π/ν`, `s = (D̂/(4H))(σ/τ + ν²)/(σ² + ν²)`;
  `harmG harmData5 4 > 0`: the forced orbit is locally exponentially stable for all small
  `ε > 0`, `harmG harmData5 4 < 0`: it is unstable from every initial time
  (`kappa4_harmonic`; `CoupledAllOrders.coupled_kappa` at `k ≤ 4`).

Scope.
* The loaded one-axis machine in the triply degenerate case: the hypotheses of
  `Loaded.kappa3_harmonic` (the Hopf point, the threshold in closed form, `Q = 0`,
  `harmG harmData 2 = 0`) and `harmG harmData4 3 = 0` (`κ₃ = 0`). For this machine the case
  never occurs: `harmG harmData4 3 < 0` on the whole doubly degenerate set
  (`Loaded.harmG_four_three_ne_zero`, `Loaded.kappa3_pos`,
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThreeLocus.lean`); `κ₄` is kept as the
  general statement.
* `R₀ = A₂`, `R₁ = A₃`, `R₂ = A₄` and `R₃ = A₅` are identified
  (`SmoothAllOrders.jacobian_coeff_low`, `ForcedOrbitFourth.jacobian_coeff_four`,
  `ForcedOrbitFifth.jacobian_coeff_five`); `κ₅` would need `R₄` (sixth-order data) and is not
  reached here.
* `harmG harmData5 4` is a definition-level closed form in the machine data, not expanded into
  one rational expression.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedKappaThree.lean`
(Scope: "`κ₄` would need `R₃` (fifth-order data)"); `Loaded.orbit_doubly_degenerate`,
`Loaded.fifth_order_response`, `Loaded.R5_harmonic`, `Loaded.R4_harmonic`,
`Loaded.R3_harmonic`, `Loaded.R2_harmonic`, `SmoothAllOrders.jacobian_coeff_low`,
`ForcedOrbitFourth.jacobian_coeff_four`, `ForcedOrbitFifth.jacobian_coeff_five`,
`CoupledAllOrders.coupled_kappa`, `CoupledAllOrders.harmG_pairs`,
`CoupledOrbitMixed.first_coeffs`, `ForcedOrbitFifth.trig_five`, `ForcedOrbitFourth.trig_four`.

Results.
* `Loaded.Rh5`, `Loaded.harmData5` — the graded harmonic data of `A₂`, `A₃`, `A₄`, `A₅`.
* `Loaded.harmData5_four` — `harmG harmData5 4` by pairs.
* `Loaded.kappa4_harmonic` — `R₃ = A₅`, `κ₄ = −T harmG harmData5 4/(2s)` and its verdict.

Corrections.
None: an extension (`κ₄` of `OneAxisFieldLoadedAllOrders`).

Family and connection conclusions.
None: static evidence on the nonlinear driven machine (forced orbit, local exponential stability
and instability); no family membership is stated.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

set_option maxSynthPendingDepth 4

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator ContDiff
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (matX smDx smA1 smJ)
open powerlib.ParametricResonance.BlockAveraging (physLeft physRight physJ modalP modalQ expS)
open powerlib.ParametricResonance.SeriesAllOrders (seriesKappa physSeries)
open Transform (complexSymm)

namespace Loaded

variable (m : Loaded)

/-- The harmonic data `R̂` of the remainders with `|h| ≤ 5`: grade `0` the harmonics of `A₂`,
grade `1` those of `A₃`, grade `2` those of `A₄`, grade `3` those of `A₅`
(`ForcedOrbitFifth.trigCoeffs5`). -/
def Rh5 (n : ℕ) : ℤ → Matrix (Fin 3) (Fin 3) ℂ :=
  if n = 0 then ForcedOrbitFifth.trigCoeffs5 m.R2c m.R2f m.R2s 0 0 0
  else if n = 1 then ForcedOrbitFifth.trigCoeffs5 m.R3c m.R3f m.R3s m.R3t 0 0
  else if n = 2 then
    ForcedOrbitFifth.trigCoeffs5 m.R4c (m.r4Mat 1) (m.r4Mat 2) (m.r4Mat 3) (m.r4Mat 4) 0
  else ForcedOrbitFifth.trigCoeffs5 m.R5c (m.r5Mat 1) (m.r5Mat 2) (m.r5Mat 3) (m.r5Mat 4)
    (m.r5Mat 5)

/-- The graded harmonic recursion of the loaded machine with the remainders `A₂`, …, `A₅`
(`CoupledAllOrders.physCoupledN` in its modal coordinates, `ω = 2ν`, `L = 5`). -/
def harmData5 : GradedHarmonic.GData (Fin 1) :=
  CoupledAllOrders.physCoupledN (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft)
    !![-m.sigma] (2 * m.ν) m.shiftMatrix (smA1 m.field m.point m.Vh m.z) 5 m.Rh5

/-- **`harmG harmData5 4` by pairs**: `‖a₃‖² − ‖b₃‖² + mixedDet(G₁, G₅) + mixedDet(G₂, G₄)`,
`G_j = realify2(a_j, b_j)` (`CoupledAllOrders.harmG_pairs`). -/
@[tmio M, powerlib_domain] theorem harmData5_four :
    CoupledThirdOrder.harmG m.harmData5 4 =
      ‖m.harmData5.aG 3‖ ^ 2 - ‖m.harmData5.bG 3‖ ^ 2 +
        (Boundary.mixedDet
          (BlockThirdOrderClosedForm.realify2 (m.harmData5.aG 1) (m.harmData5.bG 1))
          (BlockThirdOrderClosedForm.realify2 (m.harmData5.aG 5) (m.harmData5.bG 5)) +
        Boundary.mixedDet
          (BlockThirdOrderClosedForm.realify2 (m.harmData5.aG 2) (m.harmData5.bG 2))
          (BlockThirdOrderClosedForm.realify2 (m.harmData5.aG 4) (m.harmData5.bG 4))) := by
  have h := (CoupledAllOrders.harmG_pairs m.harmData5 2).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  exact h

/-- **`κ₄` of the loaded machine in the triply degenerate case.** At the Hopf point, for
`D̂ > 0` on the threshold in closed form with `Q = 0`, `harmG harmData 2 = 0` and
`harmG harmData4 3 = 0` (the hypotheses of `kappa3_harmonic` and `κ₃ = 0`): the variational
series `R` of the forced orbits has `κ₀ = κ₁ = κ₂ = κ₃ = 0`, `R₀ = A₂ = R2`,
`R₁ = A₃ = D_x(∂ₓF)(q₀) y₃ + B₃`, `R₂ = A₄ = D_x(∂ₓF)(q₀) y₄ + B₄` and
`R₃ = A₅ = D_x(∂ₓF)(q₀) y₅ + B₅` (`ForcedOrbitFifth.jacobian_coeff_five` with
`fifth_order_response`), and for the graded harmonic recursion `G = harmData5` of `A₂`, …, `A₅`:
`harmG G j = 0` for `j ≤ 3`, `κ₄ = −T harmG G 4/(2s)` (`T = π/ν`,
`s = (D̂/(4H))(σ/τ + ν²)/(σ² + ν²)`), and `harmG G 4 > 0`: the forced orbit is locally
exponentially stable for all small `ε > 0`; `harmG G 4 < 0`: it is unstable from every initial
time (`CoupledAllOrders.coupled_kappa` for `harmData4` at `k ≤ 3` and for `harmData5` at
`k ≤ 4`, `orbit_doubly_degenerate`). -/
@[tmio M, powerlib_domain] theorem kappa4_harmonic (hH : 0 < m.H) (hT : 0 < m.Td0)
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
    (hQ : m.thresholdQuad = 0) (hΔ₃ : CoupledThirdOrder.harmG m.harmData 2 = 0)
    (hΔ₄ : CoupledThirdOrder.harmG m.harmData4 3 = 0) :
    ∃ R : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) → (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) →
        ∀ t, smJ m.field m.point m.Vh (2 * m.ν) m.shiftMatrix ε t (y t) =
          physJ (matX m.field m.point) m.shiftMatrix (smA1 m.field m.point m.Vh m.z)
            (fun ε t => ∑' n, ε ^ n • R n t) (2 * m.ν) ε t) ∧
      m.kappa R 0 = 0 ∧ m.kappa R 1 = 0 ∧ m.kappa R 2 = 0 ∧ m.kappa R 3 = 0 ∧ R 0 = m.R2 ∧
      R 1 = (fun t => smDx m.field m.point (m.y3 t) +
        ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) ∧
      R 2 = (fun t => smDx m.field m.point (m.y4 t) +
          ForcedOrbitFourth.smB4 m.field m.point m.Vh (2 * m.ν) m.z m.y2 m.y3 t) ∧
      R 3 = (fun t => smDx m.field m.point (m.y5 t) +
          ForcedOrbitFifth.smB5 m.field m.point m.Vh (2 * m.ν) m.z m.y2 m.y3 m.y4 t) ∧
        CoupledThirdOrder.harmG m.harmData5 0 = 0 ∧ CoupledThirdOrder.harmG m.harmData5 1 = 0 ∧
        CoupledThirdOrder.harmG m.harmData5 2 = 0 ∧ CoupledThirdOrder.harmG m.harmData5 3 = 0 ∧
        m.kappa R 4 = -(2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData5 4 /
          (2 * (m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2))))) ∧
        ∃ c, 0 ≤ c ∧
          (0 < CoupledThirdOrder.harmG m.harmData5 4 →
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
          (CoupledThirdOrder.harmG m.harmData5 4 < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
              (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
              (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
                m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) +
                  ε • (m.shiftMatrix *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
                  m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
                  (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨R, hRc, ⟨C, r, hr0, hRb⟩, hRJ, k0, k1, k2, c, hc, hverd, -⟩ :=
    m.orbit_doubly_degenerate hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ hΔ₃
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
  have hF : AnalyticAt ℝ m.field m.point :=
    (m.contDiff_field ha.ne' hq.ne' (n := ω)).contDiffAt.analyticAt
  obtain ⟨Minv, hML, hMR⟩ := ForcedOrbit.exists_minv_of_modal hω2 hPQ hQP _ hA0 hsr
  obtain ⟨hyp, hyd⟩ := m.second_order_response hH hT ha hq hd hν hβ hγ hσ
  obtain ⟨h3p, h3d⟩ := m.third_order_response hH hT ha hq hd hν hβ hγ hσ
  obtain ⟨hR0, hR1⟩ := SmoothAllOrders.jacobian_coeff_low hF m.field_point hω2 m.shiftMatrix hML
    hMR hz hyp hyd h3p h3d hr0 hRb hRJ
  have hR0' : R 0 = m.R2 := by
    rw [hR0]; exact funext (m.R2_eq ha.ne' hq.ne' hH.ne' hT.ne')
  obtain ⟨h4p, h4d⟩ := m.fourth_order_response hH hT ha hq hd hν hβ hγ hσ
  have hR2 := ForcedOrbitFourth.jacobian_coeff_four hF m.field_point hω2 m.shiftMatrix hML hMR hz
    hyp hyd h3p h3d h4p h4d hr0 hRb hRJ
  obtain ⟨h5p, h5d⟩ := m.fifth_order_response hH hT ha hq hd hν hβ hγ hσ
  have hR3 := ForcedOrbitFifth.jacobian_coeff_five hF m.field_point hω2 m.shiftMatrix hML hMR hz
    hyp hyd h3p h3d h4p h4d h5p h5d hr0 hRb hRJ
  -- the remainders as trigonometric polynomials of degree `4` and `5` in `2νt`
  have hm0 : ∀ w t, TwoToOne.modReal (0 : Matrix (Fin 3) (Fin 3) ℂ) w t = 0 :=
    fun w t => by ext i j; simp [TwoToOne.modReal, NormalForm.pumpRe]
  have hRh4 : ∀ n < 3, ∀ t, (R n t).map (algebraMap ℝ ℂ) = ∑ h ∈ BlockAllOrdersHarmonic.hR 4,
      Complex.exp (I * (h : ℂ) * ((2 * m.ν : ℝ) : ℂ) * (t : ℂ)) • m.Rh4 n h := by
    intro n hn t
    interval_cases n
    · have e : R 0 t = m.R2c + TwoToOne.modReal m.R2f (2 * m.ν) t +
          TwoToOne.modReal m.R2s (2 * (2 * m.ν)) t + TwoToOne.modReal 0 (3 * (2 * m.ν)) t +
          TwoToOne.modReal 0 (4 * (2 * m.ν)) t := by
        rw [hm0, hm0, add_zero, add_zero, hR0', m.R2_harmonic]
      rw [e, ForcedOrbitFourth.trig_four]
      rfl
    · have e : R 1 t = m.R3c + TwoToOne.modReal m.R3f (2 * m.ν) t +
          TwoToOne.modReal m.R3s (2 * (2 * m.ν)) t + TwoToOne.modReal m.R3t (3 * (2 * m.ν)) t +
          TwoToOne.modReal 0 (4 * (2 * m.ν)) t := by
        rw [hm0, add_zero, hR1]
        exact m.R3_harmonic ha.ne' hq.ne' hH.ne' hT.ne' t
      rw [e, ForcedOrbitFourth.trig_four]
      rfl
    · rw [hR2]
      beta_reduce
      rw [m.R4_harmonic ha.ne' hq.ne' hH.ne' hT.ne', ForcedOrbitFourth.trig_four]
      rfl
  have hRh5 : ∀ n < 4, ∀ t, (R n t).map (algebraMap ℝ ℂ) = ∑ h ∈ BlockAllOrdersHarmonic.hR 5,
      Complex.exp (I * (h : ℂ) * ((2 * m.ν : ℝ) : ℂ) * (t : ℂ)) • m.Rh5 n h := by
    intro n hn t
    interval_cases n
    · have e : R 0 t = m.R2c + TwoToOne.modReal m.R2f (2 * m.ν) t +
          TwoToOne.modReal m.R2s (2 * (2 * m.ν)) t + TwoToOne.modReal 0 (3 * (2 * m.ν)) t +
          TwoToOne.modReal 0 (4 * (2 * m.ν)) t + TwoToOne.modReal 0 (5 * (2 * m.ν)) t := by
        rw [hm0, hm0, hm0, add_zero, add_zero, add_zero, hR0', m.R2_harmonic]
      rw [e, ForcedOrbitFifth.trig_five]
      rfl
    · have e : R 1 t = m.R3c + TwoToOne.modReal m.R3f (2 * m.ν) t +
          TwoToOne.modReal m.R3s (2 * (2 * m.ν)) t + TwoToOne.modReal m.R3t (3 * (2 * m.ν)) t +
          TwoToOne.modReal 0 (4 * (2 * m.ν)) t + TwoToOne.modReal 0 (5 * (2 * m.ν)) t := by
        rw [hm0, hm0, add_zero, add_zero, hR1]
        exact m.R3_harmonic ha.ne' hq.ne' hH.ne' hT.ne' t
      rw [e, ForcedOrbitFifth.trig_five]
      rfl
    · have e : R 2 t = m.R4c + TwoToOne.modReal (m.r4Mat 1) (2 * m.ν) t +
          TwoToOne.modReal (m.r4Mat 2) (2 * (2 * m.ν)) t +
          TwoToOne.modReal (m.r4Mat 3) (3 * (2 * m.ν)) t +
          TwoToOne.modReal (m.r4Mat 4) (4 * (2 * m.ν)) t +
          TwoToOne.modReal 0 (5 * (2 * m.ν)) t := by
        rw [hm0, add_zero, hR2]
        exact m.R4_harmonic ha.ne' hq.ne' hH.ne' hT.ne' t
      rw [e, ForcedOrbitFifth.trig_five]
      rfl
    · rw [hR3]
      beta_reduce
      rw [m.R5_harmonic ha.ne' hq.ne' hH.ne' hT.ne', ForcedOrbitFifth.trig_five]
      rfl
  -- the first coefficients (`CoupledOrbitMixed.first_coeffs`)
  obtain ⟨ha1, -, hG0⟩ := CoupledOrbitMixed.first_coeffs (modalP m.rightVec m.fieldRight)
    (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
    (smA1 m.field m.point m.Vh m.z) (L := 4) (by norm_num) m.Rh4
  obtain ⟨ha1', -, hG0'⟩ := CoupledOrbitMixed.first_coeffs (modalP m.rightVec m.fieldRight)
    (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
    (smA1 m.field m.point m.Vh m.z) (L := 5) (by norm_num) m.Rh5
  have hA1 := m.smA1_point ha.ne' hq.ne' hH.ne' hT.ne' m.z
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
  have hbd : ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (m.shiftMatrix.map (algebraMap ℝ ℂ) *ᵥ
      physRight (modalP m.rightVec m.fieldRight))‖ ^ 2 =
      ‖physLeft (modalQ m.leftVec m.fieldLeft) ⬝ᵥ (smA1 m.field m.point m.Vh m.z *ᵥ
        star (physRight (modalP m.rightVec m.fieldRight))) / 2‖ ^ 2 := by
    rw [hL, hR, hnorm, hA1]
    exact hthr.symm
  set s := m.Dh / (4 * m.H) * ((m.sigma / m.tau + m.ν ^ 2) / (m.sigma ^ 2 + m.ν ^ 2)) with hsdef
  have hs0 : 0 < s := by positivity
  have hre1 : (m.harmData4.aG 1).re = -s := by
    rw [harmData4, ha1, hL, hR, hre, hsdef, neg_mul]
  have hre1' : (m.harmData5.aG 1).re = -s := by
    rw [harmData5, ha1', hL, hR, hre, hsdef, neg_mul]
  have hh0 : CoupledThirdOrder.harmG m.harmData4 0 = 0 := by
    rw [harmData4, hG0, hbd, sub_self]
  have hh0' : CoupledThirdOrder.harmG m.harmData5 0 = 0 := by
    rw [harmData5, hG0', hbd, sub_self]
  have han : (m.harmData4.aG 1).re ≠ 0 := by rw [hre1]; exact neg_ne_zero.2 hs0.ne'
  have han' : (m.harmData5.aG 1).re ≠ 0 := by rw [hre1']; exact neg_ne_zero.2 hs0.ne'
  have hT0 : 2 * Real.pi / (2 * m.ν) ≠ 0 := by positivity
  have h2s : (2 : ℝ) * -s ≠ 0 := mul_ne_zero two_ne_zero (neg_ne_zero.2 hs0.ne')
  -- `κₖ = T harmG G k/(2 Re a₁)` (`CoupledAllOrders.coupled_kappa`)
  have hk : ∀ k, 1 ≤ k → k ≤ 3 → (∀ i < k, CoupledThirdOrder.harmG m.harmData4 i = 0) →
      m.kappa R k = 2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData4 k /
        (2 * -s) := fun k hk1 hk3 hK => by
    rw [← hre1]
    exact (CoupledAllOrders.coupled_kappa hω2 hPQ hQP _ hA0 m.shiftMatrix
      (smA1 m.field m.point m.Vh m.z) hsr (by norm_num : 1 ≤ 4) hRc hRh4 hk1 hk3 han hK).2
  have hk' : ∀ k, 1 ≤ k → k ≤ 4 → (∀ i < k, CoupledThirdOrder.harmG m.harmData5 i = 0) →
      m.kappa R k = 2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData5 k /
        (2 * -s) := fun k hk1 hk4 hK => by
    rw [← hre1']
    exact (CoupledAllOrders.coupled_kappa hω2 hPQ hQP _ hA0 m.shiftMatrix
      (smA1 m.field m.point m.Vh m.z) hsr (by norm_num : 1 ≤ 5) hRc hRh5 hk1 hk4 han' hK).2
  have hzero : ∀ k, 1 ≤ k → k ≤ 3 → (∀ i < k, CoupledThirdOrder.harmG m.harmData4 i = 0) →
      m.kappa R k = 0 → CoupledThirdOrder.harmG m.harmData4 k = 0 := fun k hk1 hk3 hK h0 => by
    rw [hk k hk1 hk3 hK] at h0
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right h2s) with h | h
    · exact absurd h hT0
    · exact h
  have hzero' : ∀ k, 1 ≤ k → k ≤ 4 → (∀ i < k, CoupledThirdOrder.harmG m.harmData5 i = 0) →
      m.kappa R k = 0 → CoupledThirdOrder.harmG m.harmData5 k = 0 := fun k hk1 hk4 hK h0 => by
    rw [hk' k hk1 hk4 hK] at h0
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right h2s) with h | h
    · exact absurd h hT0
    · exact h
  -- `κ₃ = 0` from `harmG harmData4 3 = 0`
  have hh1 : CoupledThirdOrder.harmG m.harmData4 1 = 0 :=
    hzero 1 le_rfl (by norm_num) (fun i hi => by interval_cases i; exact hh0) k1
  have hh2 : CoupledThirdOrder.harmG m.harmData4 2 = 0 :=
    hzero 2 (by norm_num) (by norm_num) (fun i hi => by interval_cases i; exacts [hh0, hh1]) k2
  have k3 : m.kappa R 3 = 0 := by
    rw [hk 3 (by norm_num) le_rfl (fun i hi => by interval_cases i; exacts [hh0, hh1, hh2]), hΔ₄,
      mul_zero, zero_div]
  -- the harmonic data of `harmData5`
  have hg1 : CoupledThirdOrder.harmG m.harmData5 1 = 0 :=
    hzero' 1 le_rfl (by norm_num) (fun i hi => by interval_cases i; exact hh0') k1
  have hg2 : CoupledThirdOrder.harmG m.harmData5 2 = 0 :=
    hzero' 2 (by norm_num) (by norm_num) (fun i hi => by interval_cases i; exacts [hh0', hg1]) k2
  have hg3 : CoupledThirdOrder.harmG m.harmData5 3 = 0 :=
    hzero' 3 (by norm_num) (by norm_num)
      (fun i hi => by interval_cases i; exacts [hh0', hg1, hg2]) k3
  have hk4 : m.kappa R 4 = -(2 * Real.pi / (2 * m.ν) * CoupledThirdOrder.harmG m.harmData5 4 /
      (2 * s)) := by
    rw [hk' 4 (by norm_num) le_rfl
      (fun i hi => by interval_cases i; exacts [hh0', hg1, hg2, hg3])]
    rw [mul_neg, div_neg]
  obtain ⟨hneg, hpos⟩ := hverd 4 (by norm_num) fun j h3 hj => by
    interval_cases j; exact k3
  have hT1 : 0 < 2 * Real.pi / (2 * m.ν) := by positivity
  refine ⟨R, hRc, ⟨C, r, hr0, hRb⟩, hRJ, k0, k1, k2, k3, hR0', hR1, hR2, hR3, hh0', hg1, hg2,
    hg3, hk4, c, hc, fun h => hneg ?_, fun h => hpos ?_⟩
  · rw [hk4, neg_lt_zero]
    exact div_pos (mul_pos hT1 h) (mul_pos two_pos hs0)
  · rw [hk4, neg_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hT1 h) (mul_pos two_pos hs0)

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
