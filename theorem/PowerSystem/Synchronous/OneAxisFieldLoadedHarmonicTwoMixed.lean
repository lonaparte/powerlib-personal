import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoStable

/-! # The loaded one-axis machine: the sign of `harmG harmData 2` on `Q = 0` for `D₀ > 0`

At the Hopf point on the threshold with `Q = thresholdQuad = 0`, the third-order verdict of
`orbit_at_threshold_third` is the sign of `Δ₃ = (π/ν)² harmG harmData 2`, and on the threshold
`harmG harmData 2` is a positive multiple of `G̃ = gTil(e, s, ν, t, x)` (`Loaded.harmG_two_locus`;
`e = −1/τ`, `s = σ`, `t = cot δ₀`, `x = ω₀K₁δ/(2H)`). For `D₀ < 0` (`e + s < 0`) it is positive
(`OneAxisFieldLoadedHarmonicTwoStable`). This file decides the case `D₀ > 0` (`−s < e < 0`):
there the sign is not constant, and it is described exactly.
* On `Q = 0` the pseudo-division `a³ G̃ = A Q + C (q₁ t x + q₀)` (`HarmTwoLocus.division`) gives
  `harmG harmData 2 = F · (q₁ t x + q₀)` with an explicit `F > 0` (`Loaded.harmG_two_remainder`),
  for either sign of `D₀`: the sign of `Δ₃` is the sign of the remainder `L = q₁ t x + q₀`
  (`remQ1`, `remQ0`), a polynomial of degree one in `x`.
* The sign of `L` at a root `x` of `Q = a x² + b′ x t + c′ t² + q` (`HarmTwoSign.gTil_sign_rule`,
  any `u = −e − s`): with `w = 2 a x + b′ t` (`w² = discQ`, so `w = ±√discQ` selects the root),
  `2 a L = 4608 mSum + q₁ t w` and `a L(x) L(x′) = 5308416 s⁵ν⁴(41s² + 324ν²)³ P*`; hence
  `sign G̃ = sign mSum` where `P* > 0` (both roots of the same sign), `sign G̃ = sign (q₁ t w)`
  where `P* < 0` (the two roots of opposite signs), and `G̃ = 0` only where `P* = 0`. For `u > 0`
  (`D₀ < 0`) `P* > 0`, `mSum > 0` (`pStar_pos`, `mSum_pos`); for `u < 0` all regimes occur.
* All three fibre types occur for `D₀ > 0` (`HarmTwoSign.gTil_fiber_signs`): `(e, s, ν, t)` with
  `G̃ > 0` at both roots of `Q` (`(−37/20, 2, 1, 400/63)`), with `G̃ < 0` at both roots
  (`(−27/200, 9/10, 1, 60300/4153)`), and with one root of each sign (`(−1/8, 1/2, 1, 80/21)`).
* Every reduced point with `e < 0`, `s, ν > 0`, `e + s ≠ 0`, `t ≠ 0` is a physical machine
  (`Loaded.ofReduced`, `Loaded.ofReduced_spec`: `H = 1/2`, `ω₀ = 1`, `X_e = 0`, `V = √(1 + t²)`,
  `δ₀ = π/2 − arctan t`, the reactances, `E₀`, `T'_{d0}` and `D̂` solved from the Hopf relations
  and the threshold). Hence (`Loaded.exists_threshold_harmG_two_sign`) for each sign there is a
  machine with `D₀ > 0` on the threshold and `Q = 0` satisfying all hypotheses of
  `orbit_at_threshold_third` whose `harmG harmData 2` has that sign: positive and negative at the
  two roots `x = −2689/196`, `x = −64313/5348` over `(e, s, ν, t) = (−1/8, 1/2, 1, 80/21)`, and
  zero (by the intermediate value theorem in `t ∈ [3, 80/21]`, with `x = −q₀/(q₁ t)`).
* The verdicts (`Loaded.orbit_at_threshold_third_remainder`): `L > 0` gives `Δ₃ > 0` and a locally
  exponentially stable forced orbit, `L < 0` gives `Δ₃ < 0` and an unstable forced orbit (the
  second branch of `orbit_at_threshold_third`), `L = 0` gives `harmG harmData 2 = 0`, the doubly
  degenerate case decided by `κ₃` (`Loaded.kappa3_harmonic`, `Loaded.orbit_doubly_degenerate`).

Scope.
* The loaded one-axis machine at its Hopf point on the threshold with `D̂ > 0`, `Q = 0`, under the
  hypotheses of `orbit_at_threshold_third`; the sign rule is a polynomial statement in
  `s, u, ν, t, x`. The regions `{P* ≷ 0}`, `{mSum ≷ 0}` of `(s, u, ν, t²)` are given by these
  explicit polynomials; their shape is described here numerically (exact samples, `D₀ > 0`:
  for `σ ≳ 1.065 ν` every real root of `Q` has `G̃ > 0`, with `P* > 0` and `mSum > 0` wherever
  `discQ ≥ 0` (`P*` itself vanishes at `q₁ = q₀ = 0`, inside `discQ < 0`, for
  `1.35 ν ≲ σ ≲ 2.1 ν`); for `σ ≲ 1.06 ν` all three fibre types occur, real roots needing
  `1/τ ≲ 0.4 σ` for `σ ≲ 1.1 ν`; the sharp threshold is `cStar ≈ 1.0627 ν`,
  `Loaded.harmG_two_pos_iff_cStar`, `OneAxisFieldLoadedHarmonicTwoSharp.lean`). A certified
  sub-region: for `σ ≥ 11/10 ν` every root of `Q` has `G̃ > 0` and the forced orbit is stable
  (`Loaded.harmG_two_pos_region`,
  `Loaded.orbit_at_threshold_third_region`, `OneAxisFieldLoadedHarmonicTwoRegion.lean`).
  A doubly degenerate machine is decided by `κ₃` (`Loaded.kappa3_harmonic`): `κ₃ > 0` there, the
  forced orbit is unstable (`Loaded.kappa3_pos`, `OneAxisFieldLoadedKappaThreeLocus.lean`).

Source: `Loaded.harmG_two_locus` (`OneAxisFieldLoadedHarmonicTwoLocus`); `HarmTwoLocus.division`
(`OneAxisFieldLoadedHarmonicTwoDivision`); `HarmTwoSign.mProd_eq`, `HarmTwoSign.mSum_eq`,
`HarmTwoSign.discQ_eq` (`OneAxisFieldLoadedHarmonicTwoRoots`); `Loaded.orbit_at_threshold_third`,
`Loaded.thresholdSign_eq` (`OneAxisFieldLoaded`); `Loaded.delta3_harmonic`,
`Loaded.third_order_response` (`OneAxisFieldLoadedThird`); P. Kundur, *Power System Stability and
Control* (1994) §12.3 (the one-axis coefficients `K₁ … K₄`).

Results.
* `Loaded.ofReduced_spec` — every reduced point is realized by a machine satisfying the hypotheses.
* `HarmTwoSign.gTil_sign_rule` — the sign of `G̃` at a root of `Q` through `P*`, `mSum`, `q₁ t w`.
* `HarmTwoSign.gTil_fiber_signs` — fibres with both roots positive, both negative, mixed.
* `Loaded.harmG_two_remainder` — `harmG harmData 2 = F (q₁ t x + q₀)`, `F > 0`, on `Q = 0`.
* `Loaded.orbit_at_threshold_third_remainder` — stable / unstable / degenerate by the sign of `L`.
* `Loaded.exists_threshold_harmG_two_sign` — machines with `D₀ > 0` and each sign of
  `harmG harmData 2` on the threshold with `Q = 0`.

Corrections.
None: an extension (the sign of `Δ₃` for `D₀ > 0`, left open in
`OneAxisFieldLoadedHarmonicTwoStable`). It confirms numerically found doubly degenerate points
with `X_d < X'_d` (`D₀ > 0`): `Q = Δ₃ = 0` does occur for machines satisfying all hypotheses.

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
open Loaded (machineQuad quadXX quadXT quadTT quadOne)



namespace Loaded

/-- The Hopf value `κ = ω₀K₁/(2H) = ν² + (s + e) e` of the realized machine. -/
def rzK (e s ν : ℝ) : ℝ := ν ^ 2 + (s + e) * e

/-- `B = (X_q − X'_d)/((X_q + X_e)(X'_d + X_e)) = (κ + x t)/(3t² + 1)` of the realized machine. -/
def rzB (e s ν t x : ℝ) : ℝ := (rzK e s ν + x * t) / (3 * t ^ 2 + 1)

/-- `P = ω₀K₂K₃K₄/(2H) = κ + s ν²/e` of the realized machine (the Hopf relation). -/
def rzP (e s ν : ℝ) : ℝ := rzK e s ν + s * ν ^ 2 / e

/-- `g = X'_d + X_e = 1/(1 + B² + P²)` of the realized machine (so `B g < 1`, `g P < 1`). -/
def rzG (e s ν t x : ℝ) : ℝ := 1 / (1 + rzB e s ν t x ^ 2 + rzP e s ν ^ 2)

/-- **The machine of a reduced point** `(e, s, ν, t, x)`: `H = 1/2`, `ω₀ = 1`, `D₀ = s + e`,
`X_e = 0`, `X'_d = g`, `X_q = g/(1 − B g)`, `X_d = g/(1 − g P)`, `T'_{d0} = −1/(e (1 − g P))`,
`V = √(1 + t²)`, `δ₀ = π/2 − arctan t`, `E₀ = (4tB − x) g`, `V̂ = 1` and `D̂` from the threshold
(`rzK`, `rzB`, `rzP`, `rzG`). -/
def ofReduced (e s ν t x : ℝ) : Loaded where
  H := 1 / 2
  D0 := s + e
  ω₀ := 1
  Td0 := -1 / (e * (1 - rzG e s ν t x * rzP e s ν))
  Xd := rzG e s ν t x / (1 - rzG e s ν t x * rzP e s ν)
  Xd' := rzG e s ν t x
  Xq := rzG e s ν t x / (1 - rzB e s ν t x * rzG e s ν t x)
  Xe := 0
  V := Real.sqrt (1 + t ^ 2)
  δ0 := Real.pi / 2 - Real.arctan t
  E0 := (4 * t * rzB e s ν t x - x) * rzG e s ν t x
  ν := ν
  Dh := Real.sqrt (wL e s ν t x / wD s ν) /
    (rzG e s ν t x * (-1 / (e * (1 - rzG e s ν t x * rzP e s ν))))
  Vh := 1

/-- **Every reduced point is a machine.** For `e < 0`, `s, ν > 0`, `e + s ≠ 0`, `t ≠ 0`, the
machine `ofReduced e s ν t x` satisfies the hypotheses of `orbit_at_threshold_third` except
`Q = 0` (positivity of `H`, `T'_{d0}`, `X'_d + X_e`, `X_q + X_e`, `X_d + X_e`, `ω₀`, `ν`, `σ`,
`D̂`; the Hopf relations `hβ`, `hγ`; the threshold `hthr'`), with `D₀ = 2H(s + e)`, `−1/τ = e`,
`σ = s`, `cot δ₀ = t`, `ω₀K₁δ/(2H) = x`, so `thresholdQuad = machineQuad e s ν x t`. -/
@[tmio M, powerlib_domain] theorem ofReduced_spec (e s ν t x : ℝ) (he : e < 0) (hs : 0 < s)
    (hν : 0 < ν) (hes : e + s ≠ 0)
    (ht : t ≠ 0) (m : Loaded) (hm : m = ofReduced e s ν t x) :
    0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧ 0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧
    0 < m.ν ∧ m.D0 = 2 * m.H * (s + e) ∧
    m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
    m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
    0 < m.sigma ∧ 0 < m.Dh ∧
    (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
    -1 / m.tau = e ∧ m.sigma = s ∧ m.ν = ν ∧ Real.cos m.δ0 / Real.sin m.δ0 = t ∧
    m.ω₀ * (m.K1δ / (2 * m.H)) = x ∧ m.thresholdQuad = machineQuad e s ν x t := by
  -- the auxiliary quantities
  obtain ⟨B, hB⟩ : ∃ B, B = rzB e s ν t x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = rzP e s ν := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = rzG e s ν t x := ⟨_, rfl⟩
  have hg' : g = 1 / (1 + B ^ 2 + P ^ 2) := by rw [hg, hB, hP, rzG]
  have hD : 0 < 1 + B ^ 2 + P ^ 2 := by positivity
  have hg0 : 0 < g := by rw [hg']; positivity
  have hBg : 0 < 1 - B * g := by
    rw [hg', sub_pos, mul_one_div, div_lt_one hD]; nlinarith [sq_nonneg (B - 1), sq_nonneg P]
  have hPg : 0 < 1 - g * P := by
    rw [hg', sub_pos, one_div_mul_eq_div, div_lt_one hD]; nlinarith [sq_nonneg (P - 1), sq_nonneg B]
  have he0 : e ≠ 0 := he.ne
  have hP3 : 0 < 3 * t ^ 2 + 1 := by positivity
  -- the trigonometric data
  have hr : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsin : Real.sin (Real.pi / 2 - Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan]
  have hcos : Real.cos (Real.pi / 2 - Real.arctan t) = t / Real.sqrt (1 + t ^ 2) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hBdef : B * (3 * t ^ 2 + 1) = rzK e s ν + x * t := by
    rw [hB, rzB]; field_simp
  have hPdef : P * e = rzK e s ν * e + s * ν ^ 2 := by
    rw [hP, rzP]; field_simp
  have hVs : Real.sqrt (1 + t ^ 2) * Real.sin (Real.pi / 2 - Real.arctan t) = 1 := by
    rw [hsin]; field_simp
  have hVc : Real.sqrt (1 + t ^ 2) * Real.cos (Real.pi / 2 - Real.arctan t) = t := by
    rw [hcos]; field_simp
  have hcot : Real.cos (Real.pi / 2 - Real.arctan t) / Real.sin (Real.pi / 2 - Real.arctan t) =
      t := by
    rw [hsin, hcos]; field_simp
  subst hm
  have hK2 : (ofReduced e s ν t x).K2 = 1 / g := by
    simp only [K2, base, OneAxis.Machine.K₂, ofReduced, ← hg, add_zero]
    rw [hVs]
  have hK3 : (ofReduced e s ν t x).K3 = 1 - g * P := by
    simp only [K3, base, OneAxis.Machine.K₃, ofReduced, ← hg, ← hP, add_zero]
    field_simp
  have hK4 : (ofReduced e s ν t x).K4 = g * P / (1 - g * P) := by
    simp only [K4, base, OneAxis.Machine.K₄, ofReduced, ← hg, ← hP, add_zero]
    rw [mul_assoc, hVs]; field_simp; ring
  have htau : (ofReduced e s ν t x).tau = -1 / e := by
    simp only [tau, hK3]; simp only [ofReduced, ← hg, ← hP]; field_simp
  have hK1 : (ofReduced e s ν t x).K1 = rzK e s ν := by
    simp only [K1, base, OneAxis.Machine.K₁, ofReduced, ← hg, ← hB, add_zero, Real.cos_two_mul]
    rw [hcos]
    field_simp
    rw [hr2]; linear_combination g * hBdef
  have hK1δ : (ofReduced e s ν t x).K1δ = x := by
    simp only [K1δ, ofReduced, ← hg, ← hB, add_zero, Real.sin_two_mul]
    rw [hcos, hsin]
    field_simp
    ring
  have hσ : (ofReduced e s ν t x).sigma = s := by
    simp only [sigma, htau]; simp only [ofReduced]; field_simp; ring
  have hTd : 0 < (ofReduced e s ν t x).Td0 := by
    simp only [ofReduced, ← hg, ← hP]
    exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos he hPg)
  have hWL : 0 < wL e s ν t x := by
    simp only [wL]
    have : 0 < 4 * ν ^ 2 * (e + s) ^ 2 * t ^ 2 := by positivity
    positivity
  have hWD : 0 < wD s ν := by simp only [wD]; positivity
  have hDh : (ofReduced e s ν t x).Dh =
      Real.sqrt (wL e s ν t x / wD s ν) / (g * (ofReduced e s ν t x).Td0) := by
    simp only [ofReduced, ← hg, ← hP]
  have hDh0 : 0 < (ofReduced e s ν t x).Dh := by
    rw [hDh]; exact div_pos (Real.sqrt_pos.2 (div_pos hWL hWD)) (mul_pos hg0 hTd)
  have hδ : Real.cos (ofReduced e s ν t x).δ0 / Real.sin (ofReduced e s ν t x).δ0 = t := by
    simp only [ofReduced]; exact hcot
  have hx : (ofReduced e s ν t x).ω₀ * ((ofReduced e s ν t x).K1δ / (2 * (ofReduced e s ν t x).H)) =
      x := by
    rw [hK1δ]; simp only [ofReduced]; ring
  have hHH : 2 * (ofReduced e s ν t x).H = 1 := by simp only [ofReduced]; norm_num
  have hω1 : (ofReduced e s ν t x).ω₀ = 1 := rfl
  have hν1 : (ofReduced e s ν t x).ν = ν := rfl
  have hD1 : (ofReduced e s ν t x).D0 = s + e := rfl
  have hV1 : (ofReduced e s ν t x).Vh = 1 := rfl
  refine ⟨by simp only [ofReduced]; norm_num, hTd, ?_, ?_, ?_, by simp only [ofReduced]; norm_num,
    hν, ?_, ?_, ?_, by rw [hσ]; exact hs, hDh0, ?_, ?_, hσ, hν1, hδ, hx, ?_⟩
  · simp only [ofReduced, ← hg, add_zero]; exact hg0
  · simp only [ofReduced, ← hg, ← hB, add_zero]; exact div_pos hg0 hBg
  · simp only [ofReduced, ← hg, ← hP, add_zero]; exact div_pos hg0 hPg
  · rw [hD1, hHH]; ring
  · rw [hK1, htau, hHH, hω1, hν1, hD1]; simp only [rzK]; field_simp; ring
  · rw [hK1, hK2, hK3, hK4, htau, hHH, hω1, hν1, hσ]
    have hprod : 1 / g * (1 - g * P) * (g * P / (1 - g * P)) = P := by
      field_simp
    rw [hprod]
    have : rzK e s ν = P - s * ν ^ 2 / e := by rw [hP, rzP]; ring
    rw [this]; field_simp; ring
  · rw [hHH, hDh, hV1, hω1, hK2, hK1δ, hν1, hσ, htau, hD1, hδ]
    simp only [div_one, one_pow, one_mul, mul_one]
    rw [div_pow (Real.sqrt _), Real.sq_sqrt (div_nonneg hWL.le hWD.le)]
    simp only [wL, wD] at hWD ⊢
    field_simp
    ring
  · rw [htau]; field_simp
  · simp only [thresholdQuad, htau, hσ, hν1, hδ]
    rw [hx]; congr 1; field_simp

end Loaded




namespace HarmTwoSign

/-- **The sign of `G̃` at a root of `Q`.** For `s, ν > 0`, any `u` (`e = −s − u`), and `x` a root
of `Q = machineQuad e s ν x t`, with `L = q₁ t x + q₀` and `w = 2 a x + b′ t` (`a = quadXX`,
`b′ = quadXT`): `sign G̃ = sign L`; `2 a L = 4608 mSum + q₁ t w`; `w² = discQ`; if `P* > 0` then
`sign G̃ = sign mSum`; if `P* < 0` then `sign G̃ = sign (q₁ t w)`; and `G̃ = 0` forces `P* = 0`
(`P* = pStar(s, u, ν, t²)`). -/
@[tmio M, powerlib_domain] theorem gTil_sign_rule (s u ν t x : ℝ) (hs : 0 < s) (hν : 0 < ν)
    (hQ : machineQuad (-s - u) s ν x t = 0) :
    SignType.sign (gTil (-s - u) s ν t x) =
      SignType.sign (remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t) ∧
    2 * quadXX s ν * (remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t) =
      4608 * mSum s u ν (t ^ 2) +
        remQ1 (-s - u) s ν t * t * (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ∧
    (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ^ 2 = discQ s u ν (t ^ 2) ∧
    (0 < pStar s u ν (t ^ 2) →
      SignType.sign (gTil (-s - u) s ν t x) = SignType.sign (mSum s u ν (t ^ 2))) ∧
    (pStar s u ν (t ^ 2) < 0 →
      SignType.sign (gTil (-s - u) s ν t x) = SignType.sign (remQ1 (-s - u) s ν t * t *
        (2 * quadXX s ν * x + quadXT (-s - u) s ν * t))) ∧
    (gTil (-s - u) s ν t x = 0 → pStar s u ν (t ^ 2) = 0) := by
  have hQ' : quadXX s ν * x ^ 2 + quadXT (-s - u) s ν * x * t + quadTT (-s - u) s ν * t ^ 2 +
      quadOne s ν = 0 := by
    rw [← hQ]; simp only [machineQuad, quadXX, quadXT, quadTT, quadOne]; ring
  have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
  have hK : 0 < 5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 := by positivity
  have hdiv := division (-s - u) s ν t x
  rw [hQ, mul_zero, zero_add] at hdiv
  have hC : 0 < divC s ν := by simp only [divC]; positivity
  have hsg : SignType.sign (gTil (-s - u) s ν t x) =
      SignType.sign (remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t) := by
    have h3 : 0 < quadXX s ν ^ 3 := pow_pos ha 3
    have hG : gTil (-s - u) s ν t x = divC s ν / quadXX s ν ^ 3 *
        (remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t) := by
      rw [div_mul_eq_mul_div, eq_div_iff h3.ne', ← hdiv]; ring
    rw [hG, sign_mul, sign_pos (div_pos hC h3), one_mul]
  have hLz : gTil (-s - u) s ν t x = 0 →
      remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t = 0 := by
    intro hG
    rw [hG, mul_zero] at hdiv
    exact (mul_eq_zero.1 hdiv.symm).resolve_left hC.ne'
  have hD := discQ_eq s u ν t
  have hPr := mProd_eq s u ν t
  have hS := mSum_eq s u ν t
  rw [hsg]
  generalize remQ1 (-s - u) s ν t = q1 at hPr hS hLz ⊢
  generalize remQ0 (-s - u) s ν t = q0 at hPr hS hLz ⊢
  generalize quadXX s ν = a at hPr hS hQ' ha hD ⊢
  generalize quadXT (-s - u) s ν = b at hPr hS hQ' hD ⊢
  generalize quadTT (-s - u) s ν = c at hPr hQ' hD
  generalize quadOne s ν = q at hPr hQ' hD
  generalize 5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 = k at hPr hK
  -- `L'' = a L(x′)` with `x′ = −b t/a − x`
  have hsum : a * (q1 * t * x + q0) + (q1 * t * (-(b * t) - a * x) + a * q0) =
      4608 * mSum s u ν (t ^ 2) := by
    rw [hS]; ring
  have hdif : a * (q1 * t * x + q0) - (q1 * t * (-(b * t) - a * x) + a * q0) =
      q1 * t * (2 * a * x + b * t) := by ring
  have hprod : (q1 * t * x + q0) * (q1 * t * (-(b * t) - a * x) + a * q0) =
      k * pStar s u ν (t ^ 2) := by
    rw [hPr]; linear_combination (-(q1 ^ 2 * t ^ 2)) * hQ'
  refine ⟨rfl, by rw [hS]; ring, by rw [hD]; linear_combination (4 * a) * hQ', ?_, ?_, ?_⟩
  · intro hP
    have h2 : 0 < (q1 * t * x + q0) * (q1 * t * (-(b * t) - a * x) + a * q0) := by
      rw [hprod]; exact mul_pos hK hP
    rcases lt_trichotomy (q1 * t * x + q0) 0 with hL | hL | hL
    · have h3 : q1 * t * (-(b * t) - a * x) + a * q0 < 0 := by nlinarith
      have h4 : mSum s u ν (t ^ 2) < 0 := by nlinarith
      rw [sign_neg hL, sign_neg h4]
    · rw [hL, zero_mul] at h2; exact absurd h2 (lt_irrefl 0)
    · have h3 : 0 < q1 * t * (-(b * t) - a * x) + a * q0 := by nlinarith
      have h4 : 0 < mSum s u ν (t ^ 2) := by nlinarith
      rw [sign_pos hL, sign_pos h4]
  · intro hP
    have h2 : (q1 * t * x + q0) * (q1 * t * (-(b * t) - a * x) + a * q0) < 0 := by
      rw [hprod]; exact mul_neg_of_pos_of_neg hK hP
    rcases lt_trichotomy (q1 * t * x + q0) 0 with hL | hL | hL
    · have h3 : 0 < q1 * t * (-(b * t) - a * x) + a * q0 := by nlinarith
      have h4 : q1 * t * (2 * a * x + b * t) < 0 := by rw [← hdif]; nlinarith
      rw [sign_neg hL, sign_neg h4]
    · rw [hL, zero_mul] at h2; exact absurd h2 (lt_irrefl 0)
    · have h3 : q1 * t * (-(b * t) - a * x) + a * q0 < 0 := by nlinarith
      have h4 : 0 < q1 * t * (2 * a * x + b * t) := by rw [← hdif]; nlinarith
      rw [sign_pos hL, sign_pos h4]
  · intro hG
    have h0 := hprod
    rw [hLz hG, zero_mul] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left hK.ne'

/-- **All three fibre types occur for `D₀ > 0`.** There are `(e, s, ν, t)` with `e < 0 < e + s`,
`ν > 0`, `t ≠ 0` and two distinct real roots of `Q` such that `G̃ > 0` at every root of `Q`
(`(−37/20, 2, 1, 400/63)`), such that `G̃ < 0` at every root (`(−27/200, 9/10, 1, 60300/4153)`),
and with `G̃ > 0` at one root and `G̃ < 0` at the other (`(−1/8, 1/2, 1, 80/21)`). -/
@[tmio M, powerlib_domain] theorem gTil_fiber_signs :
    (∃ e s ν t : ℝ, e < 0 ∧ 0 < e + s ∧ 0 < ν ∧ t ≠ 0 ∧
      (∃ x₁ x₂, x₁ ≠ x₂ ∧ machineQuad e s ν x₁ t = 0 ∧ machineQuad e s ν x₂ t = 0) ∧
      ∀ x, machineQuad e s ν x t = 0 → 0 < gTil e s ν t x) ∧
    (∃ e s ν t : ℝ, e < 0 ∧ 0 < e + s ∧ 0 < ν ∧ t ≠ 0 ∧
      (∃ x₁ x₂, x₁ ≠ x₂ ∧ machineQuad e s ν x₁ t = 0 ∧ machineQuad e s ν x₂ t = 0) ∧
      ∀ x, machineQuad e s ν x t = 0 → gTil e s ν t x < 0) ∧
    (∃ e s ν t x₁ x₂ : ℝ, e < 0 ∧ 0 < e + s ∧ 0 < ν ∧ t ≠ 0 ∧
      machineQuad e s ν x₁ t = 0 ∧ machineQuad e s ν x₂ t = 0 ∧
      0 < gTil e s ν t x₁ ∧ gTil e s ν t x₂ < 0) := by
  -- on `Q = 0`, `a³ G̃ = C (q₁ t x + q₀)` (`division`)
  have red : ∀ e s ν t x : ℝ, 0 < s → 0 < ν → machineQuad e s ν x t = 0 →
      gTil e s ν t x = divC s ν / quadXX s ν ^ 3 * (remQ1 e s ν t * t * x + remQ0 e s ν t) := by
    intro e s ν t x hs hν hQ
    have hdiv := division e s ν t x
    rw [hQ, mul_zero, zero_add] at hdiv
    have h3 : 0 < quadXX s ν ^ 3 := by simp only [quadXX]; positivity
    rw [div_mul_eq_mul_div, eq_div_iff h3.ne', ← hdiv]; ring
  have pos : ∀ s ν : ℝ, 0 < s → 0 < ν → 0 < divC s ν / quadXX s ν ^ 3 := by
    intro s ν hs hν
    simp only [divC, quadXX]; positivity
  refine ⟨⟨-37 / 20, 2, 1, 400 / 63, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨-71807 / 1281, -755 / 21, by norm_num, by norm_num [machineQuad],
      by norm_num [machineQuad]⟩, ?_⟩,
    ⟨-27 / 200, 9 / 10, 1, 60300 / 4153, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨-5117595517 / 104655600, -1617900799 / 34885200, by norm_num,
        by norm_num [machineQuad], by norm_num [machineQuad]⟩, ?_⟩,
    ⟨-1 / 8, 1 / 2, 1, 80 / 21, -2689 / 196, -64313 / 5348, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num [machineQuad], by norm_num [machineQuad], ?_, ?_⟩⟩
  · intro x hQ
    have hf : machineQuad (-37 / 20) 2 1 x (400 / 63) =
        quadXX 2 1 * (x - -71807 / 1281) * (x - -755 / 21) := by
      simp only [machineQuad, quadXX]; ring
    rw [red _ _ _ _ _ (by norm_num) (by norm_num) hQ]
    rw [hf] at hQ
    rcases mul_eq_zero.1 hQ with h | h
    · rcases mul_eq_zero.1 h with h | h
      · simp only [quadXX] at h; norm_num at h
      · rw [sub_eq_zero.1 h]
        exact mul_pos (pos _ _ (by norm_num) (by norm_num)) (by
          norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])
    · rw [sub_eq_zero.1 h]
      exact mul_pos (pos _ _ (by norm_num) (by norm_num)) (by
        norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])
  · intro x hQ
    have hf : machineQuad (-27 / 200) (9 / 10) 1 x (60300 / 4153) =
        quadXX (9 / 10) 1 * (x - -5117595517 / 104655600) * (x - -1617900799 / 34885200) := by
      simp only [machineQuad, quadXX]; ring
    rw [red _ _ _ _ _ (by norm_num) (by norm_num) hQ]
    rw [hf] at hQ
    rcases mul_eq_zero.1 hQ with h | h
    · rcases mul_eq_zero.1 h with h | h
      · simp only [quadXX] at h; norm_num at h
      · rw [sub_eq_zero.1 h]
        exact mul_neg_of_pos_of_neg (pos _ _ (by norm_num) (by norm_num)) (by
          norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])
    · rw [sub_eq_zero.1 h]
      exact mul_neg_of_pos_of_neg (pos _ _ (by norm_num) (by norm_num)) (by
        norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])
  · rw [red _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num [machineQuad])]
    exact mul_pos (pos _ _ (by norm_num) (by norm_num)) (by
      norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])
  · rw [red _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num [machineQuad])]
    exact mul_neg_of_pos_of_neg (pos _ _ (by norm_num) (by norm_num)) (by
      norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8])

end HarmTwoSign




namespace Loaded

variable (m : Loaded)

set_option maxHeartbeats 1000000 in
/-- **On `Q = 0`, `harmG harmData 2` is a positive multiple of the remainder.** At the Hopf point,
on the threshold `hthr'` with `D̂ > 0` and `Q = thresholdQuad = 0` (either sign of `D₀`):
`harmG harmData 2 = F (q₁ t x + q₀)` with `F > 0`, `q₁ = remQ1 e s ν t`, `q₀ = remQ0 e s ν t`,
`e = −1/τ`, `s = σ`, `t = cot δ₀`, `x = ω₀K₁δ/(2H)` (`harmG_two_locus`, `division`). -/
@[tmio M, powerlib_domain] theorem harmG_two_remainder (hH : 0 < m.H) (hT : 0 < m.Td0)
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
    ∃ F, 0 < F ∧ harmG m.harmData 2 = F *
      (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) := by
  have hwcv : m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0) ≠ 0 := by
    intro h0
    have hr : 0 < 36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 := by
      positivity
    rw [← hthr', show (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 =
      (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 2 by ring, h0] at hr
    simp at hr
  rw [m.harmG_two_locus hH hT ha hq hd hω hν hD0 hβ hγ hσ hthr']
  have hdiv := division (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H)))
  simp only [thresholdQuad] at hQ
  rw [hQ, mul_zero, zero_add] at hdiv
  have h4 : 0 < (m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 4 :=
    Even.pow_pos ⟨2, rfl⟩ hwcv
  have hK : 0 < locK (-1 / m.tau) m.sigma m.ν := by simp only [locK]; positivity
  have hW : 0 < wD m.sigma m.ν := by simp only [wD]; positivity
  have hq' : 0 < qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν := by
    simp only [qHD, fS1, fS4, fS9, fS16]; positivity
  have hC : 0 < divC m.sigma m.ν := by simp only [divC]; positivity
  have h3 : 0 < quadXX m.sigma m.ν ^ 3 := by simp only [quadXX]; positivity
  have hP : 0 < 3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1 := by positivity
  refine ⟨(m.ω₀ * (-m.K2 / (2 * m.H)) * (m.Vh / m.Td0)) ^ 4 * locK (-1 / m.tau) m.sigma m.ν *
      (divC m.sigma m.ν / quadXX m.sigma m.ν ^ 3) /
      (wD m.sigma m.ν ^ 2 * (3 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2 + 1) ^ 2 *
        qHD m.ω₀ (-m.K2 / (2 * m.H)) (-1 / m.tau) m.sigma m.ν), by positivity, ?_⟩
  have hG : gTil (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
      (m.ω₀ * (m.K1δ / (2 * m.H))) = divC m.sigma m.ν / quadXX m.sigma m.ν ^ 3 *
      (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) := by
    rw [div_mul_eq_mul_div, eq_div_iff h3.ne', ← hdiv]; ring
  rw [hG]; ring

/-- **The threshold orbit on `Q = 0` by the sign of the remainder.** Under the hypotheses of
`orbit_at_threshold_third`, with `L = q₁ t x + q₀` as in `harmG_two_remainder`: if `L > 0` then
`Δ₃ > 0` along `y₃ = m.y3` and for all small `ε > 0` the `π/ν`-periodic forced orbit of size
`O(ε)` is locally exponentially stable; if `L < 0` then `Δ₃ < 0` and the forced orbit is unstable
(from every initial time some solution starting arbitrarily close leaves a fixed neighbourhood);
if `L = 0` then `harmG harmData 2 = 0` (the doubly degenerate case, `kappa3_harmonic`). -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold_third_remainder (hH : 0 < m.H)
    (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe)
    (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) :
    (0 < (remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) →
      0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight)
          (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
          (smA1 m.field m.point m.Vh m.z) m.R2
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
            ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
    ((remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) < 0 →
      RemainderThird.physThird (modalP m.rightVec m.fieldRight)
          (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
          (smA1 m.field m.point m.Vh m.z) m.R2
          (fun t => smDx m.field m.point (m.y3 t) +
            ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) < 0 ∧
      ∃ c, 0 ≤ c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 3 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * m.ν)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        (∀ t, HasDerivAt y (m.field (m.point.1 + y t,
          m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ y t)) t) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → Fin 3 → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => m.field (m.point.1 + v,
            m.point.2 + ε * (m.Vh * Real.cos (2 * m.ν * t))) + ε • (m.shiftMatrix *ᵥ v))
            (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) ∧
    ((remQ1 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0) *
          (Real.cos m.δ0 / Real.sin m.δ0) * (m.ω₀ * (m.K1δ / (2 * m.H))) +
        remQ0 (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)) = 0 →
      harmG m.harmData 2 = 0) := by
  obtain ⟨F, hF, hG⟩ := m.harmG_two_remainder hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  obtain ⟨-, -, h⟩ := m.orbit_at_threshold_third hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  obtain ⟨h3p, h3d⟩ := m.third_order_response hH hT ha hq hd hν hβ hγ hσ
  obtain ⟨-, c, hc, hstab, hunst⟩ := h m.y3 h3p h3d
  obtain ⟨-, -, hphys⟩ :=
    m.delta3_harmonic hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
  have hpi : 0 < (2 * Real.pi / (2 * m.ν)) ^ 2 := by positivity
  refine ⟨fun hL => ?_, fun hL => ?_, fun hL => by rw [hG, hL, mul_zero]⟩
  · have hpos : 0 < RemainderThird.physThird (modalP m.rightVec m.fieldRight)
          (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
          (smA1 m.field m.point m.Vh m.z) m.R2
          (fun t => smDx m.field m.point (m.y3 t) +
            ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) := by
      rw [hphys, hG]; exact mul_pos hpi (mul_pos hF hL)
    exact ⟨hpos, c, hc, hstab hpos⟩
  · have hneg : RemainderThird.physThird (modalP m.rightVec m.fieldRight)
          (modalQ m.leftVec m.fieldLeft) !![-m.sigma] (2 * m.ν) m.shiftMatrix
          (smA1 m.field m.point m.Vh m.z) m.R2
          (fun t => smDx m.field m.point (m.y3 t) +
            ForcedOrbitThird.smB3 m.field m.point m.Vh (2 * m.ν) m.z m.y2 t) < 0 := by
      rw [hphys, hG]; exact mul_neg_of_pos_of_neg hpi (mul_neg_of_pos_of_neg hF hL)
    exact ⟨hneg, c, hc, hunst hneg⟩

set_option maxHeartbeats 1000000 in
/-- **The sign of `harmG harmData 2` on `Q = 0` is not constant for `D₀ > 0`.** For each sign
`σ'` there is a machine with `D₀ > 0` satisfying the hypotheses of `orbit_at_threshold_third`
(the Hopf point, the threshold with `D̂ > 0`, `Q = 0`) with `sign (harmG harmData 2) = σ'`:
`ofReduced (−1/8) (1/2) 1 (80/21) x` with `x = −2689/196` (positive) or `x = −64313/5348`
(negative), and `x = −q₀/(q₁ t)` at a zero `t ∈ [3, 80/21]` of `P*` (zero; then
`kappa3_harmonic` applies). -/
@[tmio M, powerlib_domain] theorem exists_threshold_harmG_two_sign (σ' : SignType) :
    ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧ 0 < m.Xd + m.Xe ∧
      0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧
      SignType.sign (harmG m.harmData 2) = σ' := by
  -- every reduced point on `Q = 0` with `e < 0 < e + s` is a machine on the threshold
  have key : ∀ e s ν t x : ℝ, e < 0 → 0 < ν → 0 < e + s → t ≠ 0 → machineQuad e s ν x t = 0 →
      ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧ 0 < m.Xd + m.Xe ∧
        0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
        m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
        m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
        0 < m.sigma ∧ 0 < m.Dh ∧
        (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
            ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
              (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
              4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
          36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
        m.thresholdQuad = 0) ∧
        SignType.sign (harmG m.harmData 2) =
          SignType.sign (remQ1 e s ν t * t * x + remQ0 e s ν t) := by
    intro e s ν t x he hν hes ht hQ
    have hs : 0 < s := by linarith
    obtain ⟨hH, hT, ha, hq, hd, hω, hν', hD0, hβ, hγ, hσ, hDh, hthr, hτ, hσs, hνν, hcot, hx,
      hQm⟩ := ofReduced_spec e s ν t x he hs hν hes.ne' ht (ofReduced e s ν t x) rfl
    have hD0' : 0 < (ofReduced e s ν t x).D0 := by
      rw [hD0]; exact mul_pos (mul_pos two_pos hH) (by linarith)
    have hQ' : (ofReduced e s ν t x).thresholdQuad = 0 := by rw [hQm, hQ]
    refine ⟨ofReduced e s ν t x,
      ⟨hH, hT, ha, hq, hd, hω, hν', hD0', hβ, hγ, hσ, hDh, hthr, hQ'⟩, ?_⟩
    obtain ⟨F, hF, hG⟩ := (ofReduced e s ν t x).harmG_two_remainder hH hT ha hq hd hω hν'
      hD0'.ne' hβ hγ hσ hDh hthr hQ'
    rw [hG, hτ, hσs, hνν, hcot, hx, sign_mul, sign_pos hF, one_mul]
  have Q1 := key (-1 / 8) (1 / 2) 1 (80 / 21) (-2689 / 196) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [machineQuad])
  have Q2 := key (-1 / 8) (1 / 2) 1 (80 / 21) (-64313 / 5348) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [machineQuad])
  rcases σ' with _ | _ | _
  · -- zero: the intermediate value theorem in `t`, with `x = −q₀/(q₁ t)`
    set f : ℝ → ℝ := fun t => remQ1 (-1 / 8) (1 / 2) 1 t ^ 2 * t ^ 2 *
      (quadTT (-1 / 8) (1 / 2) 1 * t ^ 2 + quadOne (1 / 2) 1) -
      remQ1 (-1 / 8) (1 / 2) 1 t * remQ0 (-1 / 8) (1 / 2) 1 t * quadXT (-1 / 8) (1 / 2) 1 * t ^ 2 +
      quadXX (1 / 2) 1 * remQ0 (-1 / 8) (1 / 2) 1 t ^ 2 with hf
    have hcont : Continuous f := by
      simp only [hf, remQ1, remQ0]; fun_prop
    have h1 : 0 < f 3 := by
      simp only [hf]
      norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8,
        quadTT, quadOne, quadXT, quadXX]
    have h2 : f (80 / 21) < 0 := by
      simp only [hf]
      norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8,
        quadTT, quadOne, quadXT, quadXX]
    obtain ⟨t0, ⟨ht3, -⟩, hft⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 80 / 21)
      hcont.continuousOn ⟨h2.le, h1.le⟩
    have hq1 : remQ1 (-1 / 8) (1 / 2) 1 t0 < 0 := by
      have hc : remQ1 (-1 / 8) (1 / 2) 1 t0 = -(236659798350870889599 / 4194304) * (t0 ^ 2) ^ 3 -
          191482536984696488133 / 2097152 * (t0 ^ 2) ^ 2 -
          147657082473842674311 / 4194304 * t0 ^ 2 + 3923933386017769425 / 131072 := by
        simp only [remQ1]; norm_num [rq1t0, rq1t2, rq1t4, rq1t6]; ring
      have hT : 9 ≤ t0 ^ 2 := by nlinarith
      rw [hc]; nlinarith [pow_nonneg (sq_nonneg t0) 2, pow_nonneg (sq_nonneg t0) 3]
    have ht0 : t0 ≠ 0 := by intro h; rw [h] at ht3; norm_num at ht3
    have hft' : f t0 = 0 := hft
    simp only [hf] at hft'
    obtain ⟨q1, hq1d⟩ : ∃ q, q = remQ1 (-1 / 8) (1 / 2) 1 t0 := ⟨_, rfl⟩
    obtain ⟨q0, hq0d⟩ : ∃ q, q = remQ0 (-1 / 8) (1 / 2) 1 t0 := ⟨_, rfl⟩
    rw [← hq1d, ← hq0d] at hft'
    rw [← hq1d] at hq1
    have hq1ne : q1 ≠ 0 := hq1.ne
    obtain ⟨m, hm, hsgn⟩ := key (-1 / 8) (1 / 2) 1 t0 (-q0 / (q1 * t0)) (by norm_num)
      (by norm_num) (by norm_num) ht0 (by
        have hQe : machineQuad (-1 / 8) (1 / 2) 1 (-q0 / (q1 * t0)) t0 =
            quadXX (1 / 2) 1 * (-q0 / (q1 * t0)) ^ 2 +
              quadXT (-1 / 8) (1 / 2) 1 * (-q0 / (q1 * t0)) * t0 +
              quadTT (-1 / 8) (1 / 2) 1 * t0 ^ 2 + quadOne (1 / 2) 1 := by
          simp only [machineQuad, quadXX, quadXT, quadTT, quadOne]; ring
        rw [hQe]
        generalize quadXX (1 / 2) 1 = a at hft' ⊢
        generalize quadXT (-1 / 8) (1 / 2) 1 = b at hft' ⊢
        generalize quadTT (-1 / 8) (1 / 2) 1 = c at hft' ⊢
        generalize quadOne (1 / 2) 1 = q at hft' ⊢
        field_simp
        linear_combination hft')
    refine ⟨m, hm, ?_⟩
    rw [hsgn, ← hq1d, ← hq0d]
    have hcanc : q1 * t0 * (-q0 / (q1 * t0)) = -q0 := by field_simp
    rw [hcanc, neg_add_cancel]
    exact sign_zero
  · -- negative: the root `x = −64313/5348`
    obtain ⟨m, hm, hsgn⟩ := Q2
    refine ⟨m, hm, ?_⟩
    rw [hsgn]; apply sign_neg
    norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8]
  · -- positive: the root `x = −2689/196`
    obtain ⟨m, hm, hsgn⟩ := Q1
    refine ⟨m, hm, ?_⟩
    rw [hsgn]; apply sign_pos
    norm_num [remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8]

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
