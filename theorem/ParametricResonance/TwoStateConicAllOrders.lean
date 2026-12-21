import theorem.ParametricResonance.TwoStateCounterexampleOrbit
import theorem.ParametricResonance.SmoothForcedOrbitAllOrders

/-! # The two-state family at every order: the conic `Δ₃ = 0`

`TwoStateCounterexampleOrbit.two_state_family_L0` decides the forced orbit of the family
`ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ` (the polynomial field
`TwoStateCounterexampleOrbit.cexField`, modal coordinates `z = (x, −ẋ)`, `ω = 2`, `T = π`,
`σ = 1/2`) by the sign of `Δ₃(b, d) = π²(5563 − 1728b + 8640d + 6480b² − 17280bd + 11520d²)/11520`
(`TwoStateCounterexample.cexDelta3`) and leaves the conic `Δ₃(b, d) = 0` open. This file
decides the family at every order, through `SmoothAllOrders.smooth_orbit_all_orders`:

* the field is analytic (`PolynomialField.contDiff_polyField`, `ContDiffAt.analyticAt`), and its
  smooth data are those of `TwoStateCounterexampleOrbit.cex_smooth_data`;
* `two_state_family_all_orders`: for every `(b, d)` the variational matrix along the forced orbit
  is a power series `A + ε(A₀' + Re{A₁ e^{2jt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`A₁ = cexA1c`), and its
  critical exponent has the coefficients `κ₀ = 0`, `κ₁ = −Δ/(2σ) = 0` and `κ₂ = −Δ₃/(2σT) =
  −Δ₃(b, d)/π` (`SmoothAllOrders.analytic_kappa_low`, with `R₀ = cexR2`, `R₁ = cexR3`); the
  first nonvanishing `κₖ` decides the nonlinear forced orbit for all small `ε > 0`: `κₖ < 0`
  locally exponentially stable, `κₖ > 0` unstable; if every `κₖ` vanishes, `−1` is an exact
  multiplier;
* `two_state_conic_all_orders`: on the conic `Δ₃(b, d) = 0` the first three coefficients vanish
  and the first nonvanishing `κₖ` with `k ≥ 3` decides; `two_state_degenerate_all_orders`: the
  point `b = −5563/4752`, `d = −5563/6336` (`Δ = Δ₃ = 0`, `TwoStateCounterexample.cexDelta3`)
  lies on the conic.

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model. The coefficients `κₖ`
  (`cexKappa`) are those of `SeriesAllOrders.seriesKappa` for the unique coefficient series `R`
  of the field (`SmoothAllOrders.jacobian_series_unique`).
* `κₖ` for `k ≥ 3` is not reduced to closed form here (`κ₃ = 0`: `TwoStateReversible`; `κ₄`:
  `TwoStateKappaFour.two_state_kappa_four_closed`). Numerically (a research note, not a
  theorem: complex-`ε` shooting of the forced orbit and Cauchy integrals in `ε`, wave 11) the
  critical multiplier at the degenerate point is `μ_c = −1 + 1.25405 ε⁵ + 0.35208 ε⁷ + ⋯`, i.e.
  `κ₃ = 0` and `κ₄ ≈ −1.254 < 0`: stable (exactly `κ₄ = −1346088576661π/3372171264000`,
  `TwoStateKappaFour.two_state_degenerate_stable`; on the conic `κ₄ > 0` exactly for
  `3b − 4d > u₀ ≈ 1.20297`, `TwoStateKappaFour.two_state_conic_kappa_four_region`). The
  vanishing of `κ₃` is structural: the oscillator is reversible (`F(Sz, w) = −S F(z, w)`,
  `S = diag(1, −1)`), so the system at `−ε` is the time-reversed system at `ε` shifted by `T/2`,
  and `μ_c(ε) μ_c(−ε) = 1`; at order `ε⁴` this reads `2κ₃ + κ₁² = 0`, at order `ε⁶`
  `2κ₅ + 2κ₁κ₃ − κ₂² = 0`. Both orders (hence `κ₃ = 0`, and `κ₅ = 0` on the conic) are proved in
  `theorem/ParametricResonance/TwoStateReversible.lean`.
* Conclusions for all sufficiently small `ε > 0`; the constants and radii are existential.

Source: the open item of `theorem/ParametricResonance/TwoStateCounterexampleOrbit.lean` (Scope:
"the conic `Δ₃(b, d) = 0` … decided at the next order"); `SmoothAllOrders.smooth_orbit_all_orders`,
`SmoothAllOrders.analytic_kappa_low`, `TwoStateCounterexampleOrbit.cex_smooth_data`,
`TwoStateCounterexample.two_state_family`, `PolynomialField.contDiff_polyField`, Mathlib
`ContDiffAt.analyticAt`.

Results.
* `cexKappa` — the coefficients of the critical exponent of the family.
* `two_state_family_all_orders` — every `(b, d)` at every order, with `κ₀ = κ₁ = 0`,
  `κ₂ = −Δ₃/π`.
* `two_state_conic_all_orders` — the conic `Δ₃ = 0`: `κ₀ = κ₁ = κ₂ = 0`, decided by the first
  nonvanishing `κₖ`, `k ≥ 3`.
* `two_state_degenerate_all_orders` — the degenerate point of `TwoStateCounterexample`.

Corrections.
None: an extension (every order of `TwoStateCounterexampleOrbit.two_state_family_L0`).

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers, local
exponential stability and instability).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateConicAllOrders

set_option maxSynthPendingDepth 3

open Matrix Set Filter Topology Complex
open scoped Matrix.Norms.Operator
open PolynomialField
open TwoStateCounterexample
open TwoStateCounterexampleOrbit
open ForcedOrbit (matX smJ smA1)
open SeriesAllOrders (seriesKappa physSeries)
open Transform (complexSymm)
open BlockAveraging (physJ physLeft physRight expS)

local notation "X₂" => Fin 2 ⊕ Empty

/-- The coefficients `κₖ` of the critical exponent of the family for a coefficient series `R` of
its variational matrix (`SeriesAllOrders.seriesKappa` in the modal coordinates `P = Q = I`, no
stable block, `ω = 2`, `T = π`, `A₁ = cexA1c`). -/
def cexKappa (R : ℕ → ℝ → Matrix X₂ X₂ ℝ) (k : ℕ) : ℝ :=
  seriesKappa (physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R)
    Real.pi (expS (0 : Matrix Empty Empty ℝ) Real.pi) k

set_option maxHeartbeats 4000000 in
/-- **The two-state family at every order.** For every `(b, d)` the variational matrix along the
small forced `π`-periodic orbits `y` of `ż = F(z, 3ε cos 2t) + εA₀' z` (`F = cexField b d`) is
`A + ε(A₀' + Re{A₁ e^{2jt}}) + ε² ∑ₙ εⁿ Rₙ(t)` (`A = ∂ₓF(0) = complexSymm(0, 1)`, `A₁ = cexA1c`) for
a
geometrically bounded continuous `R`, the coefficients of its critical exponent are `κ₀ = κ₁ = 0`
and `κ₂ = −Δ₃(b, d)/π` (`κ₁ = −Δ/(2σ)`, `κ₂ = −Δ₃/(2σT)`, `σ = 1/2`, `T = π`), and the first
nonvanishing `κₖ` decides for all small `ε > 0`: if `κ₀ = ⋯ = κ_{k−1} = 0` and `κₖ < 0`, the
forced orbit exists in the ball `‖y‖ ≤ cε` and is locally exponentially stable; if `κₖ > 0` it
exists and is unstable from every initial time; if every `κₖ` vanishes, `−1` is an exact Floquet
multiplier of the orbit (real eigenvector, no multiplier of modulus `> 1`)
(`SmoothAllOrders.smooth_orbit_all_orders`, `SmoothAllOrders.analytic_kappa_low`,
`TwoStateCounterexampleOrbit.cex_smooth_data`, `TwoStateCounterexample.two_state_family`). -/
@[tmio T, powerlib_foundation] theorem two_state_family_all_orders (b d : ℝ) :
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) →
        ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
          physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t)
              2
            ε t) ∧
      cexKappa R 0 = 0 ∧ cexKappa R 1 = 0 ∧ cexKappa R 2 = -(cexDelta3 b d / Real.pi) ∧
      ∃ c, 0 ≤ c ∧
        (∀ k, (∀ j < k, cexKappa R j = 0) →
          (cexKappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < cexKappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Icc s t) ∧
                ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖)) ∧
        ((∀ k, cexKappa R k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
            (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
              ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
            (∃ v : X₂ → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => matX (cexField b d)
              (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b d)
              (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)),
              ‖μ‖ ≤ 1) := by
  have hF : AnalyticAt ℝ (cexField b d) (0, 0) :=
    (contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)).contDiffAt.analyticAt
  obtain ⟨hF0, hmat, hw, -, hA1, h2p, h2d, h3p, h3d, hR2, hR3⟩ := cex_smooth_data b d
  have hω : (0 : ℝ) < 2 := by norm_num
  have hA0 : (1 : Matrix X₂ X₂ ℝ) * matX (cexField b d) (0, 0) * 1 =
      fromBlocks (complexSymm 0 (2 / 2)) 0 0 (0 : Matrix Empty Empty ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one, hmat]
    norm_num
  have hsr : spectralRadius ℂ ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) < 1 := by
    rw [Subsingleton.elim ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  have hz : (((2 : ℝ) : ℂ) * I) • cexZ - (matX (cexField b d) (0, 0)).map (algebraMap ℝ ℂ) *ᵥ
      cexZ = ((3 : ℝ) : ℂ) • fun i => ((fderiv ℝ (cexField b d) (0, 0) (0, 1) i : ℝ) : ℂ) := by
    rw [hmat, hw]
    funext i
    rcases i with i | i
    · fin_cases i <;> simp [cexZ, u1, Transform.complexSymm, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks]
      all_goals (ring_nf; simp [Complex.ext_iff]; try norm_num)
    · exact i.elim
  have hs : (physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix X₂ X₂ ℝ))).re < 0 := by
    rw [(two_state_family 0 0).1]
    norm_num
  have hbd : ‖physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix X₂ X₂ ℝ))‖ ^ 2 =
      ‖physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (smA1 (cexField b d) (0, 0) 3 cexZ *ᵥ
        star (physRight (1 : Matrix X₂ X₂ ℝ))) / 2‖ ^ 2 := by
    rw [hA1, (two_state_family b d).1, (two_state_family b d).2.1]
    simp
  obtain ⟨R, hRc, hRb, hRJ, c, hc, hverd, hflat⟩ :=
    SmoothAllOrders.smooth_orbit_all_orders hF hF0 hω (Matrix.one_mul 1) (Matrix.one_mul 1)
      (0 : Matrix Empty Empty ℝ) hA0 hsr hz cexA0' hs hbd
  obtain ⟨C, r, hr, hRb'⟩ := hRb
  obtain ⟨k1, k2⟩ := SmoothAllOrders.analytic_kappa_low hF hF0 hω (Matrix.one_mul 1)
    (Matrix.one_mul 1) (0 : Matrix Empty Empty ℝ) hA0 hsr hz cexA0' h2p h2d h3p h3d hs hRc hr
    hRb' hRJ
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  rw [hR2, hA1, (two_state_family b d).2.2.1, zero_div, neg_zero, hπ] at k1
  rw [hR2, hR3, hA1, (two_state_family b d).2.2.1, (two_state_family b d).2.2.2,
    (two_state_family b d).1, hπ] at k2
  have k2' := k2 rfl
  have hden : 2 * -((-1 / 2 : ℂ)).re * Real.pi = Real.pi := by norm_num
  rw [hden] at k2'
  simp only [smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hπ, hA1, hmat] at hRJ hverd hflat
  have k0 : cexKappa R 0 = 0 := by rw [cexKappa, seriesKappa, CriticalBranch.kappaCoeff]
  refine ⟨R, hRc, ⟨C, r, hr, hRb'⟩, hRJ, k0, k1, k2', c, hc, hverd, hflat⟩

/-- **The conic `Δ₃(b, d) = 0` at every order.** On the conic the second- and third-order
verdicts of `TwoStateCounterexampleOrbit.two_state_family_L0` are silent: `κ₀ = κ₁ = κ₂ = 0`
(`two_state_family_all_orders`). The first nonvanishing coefficient `κₖ`, `k ≥ 3`, of the critical
exponent decides for all small `ε > 0`: `κₖ < 0` the forced orbit (in the ball `‖y‖ ≤ cε`) is
locally exponentially stable, `κₖ > 0` it is unstable from every initial time; if every `κₖ`
vanishes, `−1` is an exact Floquet multiplier of the orbit with no multiplier of modulus `> 1`. -/
@[tmio T, powerlib_foundation] theorem two_state_conic_all_orders {b d : ℝ}
    (h : cexDelta3 b d = 0) :
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) →
        ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
          physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t)
              2
            ε t) ∧
      cexKappa R 0 = 0 ∧ cexKappa R 1 = 0 ∧ cexKappa R 2 = 0 ∧
      ∃ c, 0 ≤ c ∧
        (∀ k, 3 ≤ k → (∀ j, 3 ≤ j → j < k → cexKappa R j = 0) →
          (cexKappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < cexKappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Icc s t) ∧
                ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖)) ∧
        ((∀ k, cexKappa R k = 0) →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
            (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
              ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
            (∃ v : X₂ → ℝ, v ≠ 0 ∧ Periodic.monodromy (fun t => matX (cexField b d)
              (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0 *ᵥ v = -v) ∧
            ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b d)
              (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)),
              ‖μ‖ ≤ 1) := by
  obtain ⟨R, hRc, hRb, hRJ, k0, k1, k2, c, hc, hverd, hflat⟩ := two_state_family_all_orders b d
  rw [h, zero_div, neg_zero] at k2
  refine ⟨R, hRc, hRb, hRJ, k0, k1, k2, c, hc, fun k hk3 hk => hverd k fun j hj => ?_, hflat⟩
  rcases lt_or_ge j 3 with h3 | h3
  · interval_cases j
    exacts [k0, k1, k2]
  · exact hk j h3 hj

/-- **The degenerate point lies on the conic.** At `b = −5563/4752`, `d = −5563/6336`
(`TwoStateCounterexample.two_state_family`, `TwoStateCounterexample.cexDelta3`) `Δ₃ = 0`, so
`two_state_conic_all_orders` applies: `κ₀ = κ₁ = κ₂ = 0` and the first nonvanishing `κₖ`,
`k ≥ 3`, decides the forced orbit (`κ₃ = 0`, `κ₄ < 0`: stable,
`TwoStateKappaFour.two_state_degenerate_stable`). -/
@[tmio T, powerlib_foundation] theorem two_state_degenerate_all_orders :
    cexDelta3 (-5563 / 4752) (-5563 / 6336) = 0 ∧
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ,
      cexKappa R 0 = 0 ∧ cexKappa R 1 = 0 ∧ cexKappa R 2 = 0 ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (cexField (-5563 / 4752) (-5563 / 6336) (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        ∀ t, matX (cexField (-5563 / 4752) (-5563 / 6336)) (y t, ε * (3 * Real.cos (2 * t))) +
          ε • cexA0' = physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c
            (fun ε t => ∑' n, ε ^ n • R n t) 2 ε t) := by
  have h : cexDelta3 (-5563 / 4752) (-5563 / 6336) = 0 := by
    rw [cexDelta3]; norm_num
  obtain ⟨R, -, -, hRJ, k0, k1, k2, -⟩ := two_state_conic_all_orders h
  exact ⟨h, R, k0, k1, k2, hRJ⟩

end powerlib.ParametricResonance.TwoStateConicAllOrders
