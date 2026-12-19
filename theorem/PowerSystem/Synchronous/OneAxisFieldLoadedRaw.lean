import theorem.PowerSystem.Synchronous.OneAxisFieldLoaded

/-! # The loaded one-axis threshold quadratic with the Hopf damping implicit

`OneAxisFieldLoaded.Loaded.thresholdSign_eq` reduces the verdict of the loaded one-axis machine on
its threshold to the sign of `D₀ Q`, `Q = thresholdQuad = machineQuad (−1/τ) σ ν x t`
(`x = ω₀K₁δ/(2H)`, `t = cot δ₀`), with the Hopf data `σ = 1/τ + D₀/(2H)` and
`ν² = ω₀K₁/(2H) + D₀/(2Hτ)` kept. This file removes `σ` and `ν`: in
`e = −1/τ`, `κ = D₀/(2H)`, `w = ω₀K₁/(2H)`, `g = ω₀K₂K₃K₄/(2H)` (all explicit in the machine
data except `κ`)
* the Hopf condition `ω₀(K₁ − K₂K₃K₄)/(2Hτ) = σν²` is the quadratic
  `e κ² − (w + e²) κ + e g = 0` for `κ` (`D₀` is one of its roots, not polynomial in the data);
* `(1/τ)² Q = A + B κ` with `A = rawQuadA e w g x t`, `B = rawQuadB e w g x t` polynomials in the
  machine data, so `Q` has the sign of `A + B D₀/(2H)`, linear in `D₀`;
* `Q = 0` forces the `D₀`-free resultant `e A² + A B (w + e²) + e B² g = 0`
  (`rawQuadRes`): where it does not vanish, `orbit_at_threshold` decides
  (`thresholdQuad_raw`).

Scope.
* The loaded one-axis machine of `Synchronous.OneAxisFieldPumped.Loaded` at a Hopf point
  (`ν² = ω₀K₁/(2H) + D₀/(2Hτ)`, `ω₀(K₁ − K₂K₃K₄)/(2Hτ) = σν²`); `τ > 0` for the sign statements.
* `D₀` stays implicit (a root of the Hopf quadratic); the explicit root
  `κ = ((w + e²) ± √((w + e²)² − 4e²g))/(2e)` and the choice of the branch are not used.
* Not covered: the sign of `Q` in the raw data alone (it needs the branch of `D₀`), and the
  centre-edge cases of `OneAxisFieldLoaded`.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean` (Model boundary:
"`σ` and `ν` are kept as the Hopf data"); `Loaded.thresholdQuad`, `Loaded.machineQuad`,
`Loaded.orbit_at_threshold`.

Results.
* `Loaded.rawQuadA`, `Loaded.rawQuadB`, `Loaded.rawQuadRes` — the coefficients of `Q` in
  `D₀/(2H)` and the `D₀`-free resultant.
* `Loaded.thresholdQuad_raw` — the Hopf quadratic of `D₀/(2H)`, `(1/τ)² Q = A + B D₀/(2H)`, the
  sign and zero of `Q` by `A + B D₀/(2H)`, and `Q = 0 → rawQuadRes = 0`.

Corrections.
None: an extension (the raw-parameter form left open by `OneAxisFieldLoaded`).

Family and connection conclusions.
None: algebraic identities of the threshold quadratic; no family membership is stated.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

namespace Loaded

/-- The `κ`-free part `A` of `(1/τ)² Q = A + B κ` (`κ = D₀/(2H)`), in `e = −1/τ`,
`w = ω₀K₁/(2H)`, `g = ω₀K₂K₃K₄/(2H)`, `x = ω₀K₁δ/(2H)`, `t = cot δ₀`. -/
def rawQuadA (e w g x t : ℝ) : ℝ :=
  -13680*e ^ 7*g*t ^ 2 + 48*e ^ 7*g - 72*e ^ 7*t ^ 2*w - 24*e ^ 7*t*x - 48*e ^ 7*w -
    13236*e ^ 5*g ^ 2*t ^ 2 - 2496*e ^ 5*g ^ 2 + 37428*e ^ 5*g*t ^ 2*w + 2748*e ^ 5*g*t*x +
    3120*e ^ 5*g*w - 2313*e ^ 5*t ^ 2*w ^ 2 - 702*e ^ 5*t*w*x - 624*e ^ 5*w ^ 2 - 41*e ^ 5*x ^ 2 +
    116*e ^ 3*g ^ 3*t ^ 2 + 48*e ^ 3*g ^ 3 + 1456*e ^ 3*g ^ 2*t ^ 2*w - 444*e ^ 3*g ^ 2*t*x +
    48*e ^ 3*g ^ 2*w + 282*e ^ 3*g*t ^ 2*w ^ 2 + 1536*e ^ 3*g*t*w*x + 1632*e ^ 3*g*w ^ 2 +
    406*e ^ 3*g*x ^ 2 - 9540*e ^ 3*t ^ 2*w ^ 3 - 3384*e ^ 3*t*w ^ 2*x - 1728*e ^ 3*w ^ 3 -
    324*e ^ 3*w*x ^ 2 - 116*e*g ^ 2*t ^ 2*w ^ 2 - 48*e*g ^ 2*w ^ 2 - 325*e*g*t ^ 2*w ^ 3 +
    270*e*g*t*w ^ 2*x + 48*e*g*w ^ 3 - 41*e*g*w*x ^ 2

/-- The coefficient `B` of `κ = D₀/(2H)` in `(1/τ)² Q = A + B κ`. -/
def rawQuadB (e w g x t : ℝ) : ℝ :=
  13824*e ^ 8*t ^ 2 - 5904*e ^ 6*g*t ^ 2 + 1680*e ^ 6*g - 16632*e ^ 6*t ^ 2*w - 1704*e ^ 6*t*x -
    1680*e ^ 6*w + 2100*e ^ 4*g ^ 2*t ^ 2 + 720*e ^ 4*g ^ 2 + 1188*e ^ 4*g*t ^ 2*w -
    4596*e ^ 4*g*t*x - 3024*e ^ 4*g*w + 5937*e ^ 4*t ^ 2*w ^ 2 + 6006*e ^ 4*t*w*x +
    2304*e ^ 4*w ^ 2 + 41*e ^ 4*x ^ 2 - 232*e ^ 2*g ^ 2*t ^ 2*w - 96*e ^ 2*g ^ 2*w -
    1665*e ^ 2*g*t ^ 2*w ^ 2 + 714*e ^ 2*g*t*w*x + 48*e ^ 2*g*w ^ 2 - 41*e ^ 2*g*x ^ 2 +
    943*e ^ 2*t ^ 2*w ^ 3 - 150*e ^ 2*t*w ^ 2*x + 48*e ^ 2*w ^ 3 - 41*e ^ 2*w*x ^ 2 +
    116*g*t ^ 2*w ^ 3 + 48*g*w ^ 3 + 325*t ^ 2*w ^ 4 - 270*t*w ^ 3*x - 48*w ^ 4 + 41*w ^ 2*x ^ 2

/-- The `D₀`-free resultant `e A² + A B (w + e²) + e B² g` of `A + B κ` and the Hopf quadratic
`e κ² − (w + e²) κ + e g` (`e` times the product of `A + B κ` over both roots). -/
def rawQuadRes (e w g x t : ℝ) : ℝ :=
  e * rawQuadA e w g x t ^ 2 + rawQuadA e w g x t * rawQuadB e w g x t * (w + e ^ 2) +
    e * rawQuadB e w g x t ^ 2 * g

/-- The reduction of `machineQuad` modulo the Hopf relations
`ν² = w − eκ`, `eκ² − (w + e²)κ + eg = 0` (`σ = κ − e`). -/
@[tmio T, powerlib_foundation] private theorem raw_core (e κ w g ν x t : ℝ)
    (hβ : ν ^ 2 = w - e * κ) (hH : e * κ ^ 2 - (w + e ^ 2) * κ + e * g = 0) :
    e ^ 2 * machineQuad e (κ - e) ν x t = rawQuadA e w g x t + rawQuadB e w g x t * κ := by
  have h4 : ν ^ 4 = (w - e * κ) ^ 2 := by rw [← hβ]; ring
  have h6 : ν ^ 6 = (w - e * κ) ^ 3 := by rw [← hβ]; ring
  unfold machineQuad rawQuadA rawQuadB
  rw [h4, h6, hβ]
  linear_combination (
    13680*e ^ 6*t ^ 2 - 48*e ^ 6 + 19140*e ^ 5*κ*t ^ 2 + 816*e ^ 5*κ + 13236*e ^ 4*g*t ^ 2 +
      2496*e ^ 4*g - 15452*e ^ 4*κ ^ 2*t ^ 2 - 3264*e ^ 4*κ ^ 2 - 37428*e ^ 4*t ^ 2*w -
      2748*e ^ 4*t*x - 3120*e ^ 4*w - 2216*e ^ 3*g*κ*t ^ 2 - 768*e ^ 3*g*κ +
      2332*e ^ 3*κ ^ 3*t ^ 2 + 816*e ^ 3*κ ^ 3 + 10592*e ^ 3*κ*t ^ 2*w + 5040*e ^ 3*κ*t*x +
      5472*e ^ 3*κ*w - 116*e ^ 2*g ^ 2*t ^ 2 - 48*e ^ 2*g ^ 2 + 116*e ^ 2*g*κ ^ 2*t ^ 2 +
      48*e ^ 2*g*κ ^ 2 - 1456*e ^ 2*g*t ^ 2*w + 444*e ^ 2*g*t*x - 48*e ^ 2*g*w -
      116*e ^ 2*κ ^ 4*t ^ 2 - 48*e ^ 2*κ ^ 4 - 644*e ^ 2*κ ^ 2*t ^ 2*w - 444*e ^ 2*κ ^ 2*t*x -
      672*e ^ 2*κ ^ 2*w - 282*e ^ 2*t ^ 2*w ^ 2 - 1536*e ^ 2*t*w*x - 1632*e ^ 2*w ^ 2 -
      406*e ^ 2*x ^ 2 + 116*e*g*κ*t ^ 2*w + 48*e*g*κ*w + 325*e*κ*t ^ 2*w ^ 2 - 270*e*κ*t*w*x -
      48*e*κ*w ^ 2 + 41*e*κ*x ^ 2 + 116*g*t ^ 2*w ^ 2 + 48*g*w ^ 2 + 325*t ^ 2*w ^ 3 -
      270*t*w ^ 2*x - 48*w ^ 3 + 41*w*x ^ 2) * hH

/-- `Q = 0` on a root of the Hopf quadratic forces the resultant: if `A + B κ = 0` and
`e κ² − (w + e²) κ + e g = 0`, then `e A² + A B (w + e²) + e B² g = 0`. -/
@[tmio T, powerlib_foundation] private theorem raw_res (e κ w g A B : ℝ)
    (hH : e * κ ^ 2 - (w + e ^ 2) * κ + e * g = 0) (hA : A + B * κ = 0) :
    e * A ^ 2 + A * B * (w + e ^ 2) + e * B ^ 2 * g = 0 := by
  linear_combination (e * A - e * B * κ + B * (w + e ^ 2)) * hA + B ^ 2 * hH

variable (m : Loaded)

/-- **The threshold quadratic with `D₀` implicit.** At the Hopf point, with `e = −1/τ`,
`κ = D₀/(2H)`, `w = ω₀K₁/(2H)`, `g = ω₀K₂K₃K₄/(2H)`, `x = ω₀K₁δ/(2H)`, `t = cot δ₀`:
`κ` is a root of the Hopf quadratic `e κ² − (w + e²) κ + e g = 0`; `(1/τ)² Q = A + B κ` for the
polynomials `A = rawQuadA e w g x t`, `B = rawQuadB e w g x t` (`Q = thresholdQuad`, `σ` and `ν`
eliminated); for `τ > 0` the sign and the zero of `Q` are those of `A + B κ`, and `Q = 0`
forces the `D₀`-free resultant `rawQuadRes e w g x t = e A² + A B (w + e²) + e B² g` to vanish.
-/
@[tmio M, powerlib_domain] theorem thresholdQuad_raw (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe)
    (hd : 0 < m.Xd + m.Xe)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    -1 / m.tau * (m.D0 / (2 * m.H)) ^ 2 -
        (m.ω₀ * m.K1 / (2 * m.H) + (-1 / m.tau) ^ 2) * (m.D0 / (2 * m.H)) +
        -1 / m.tau * (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H)) = 0 ∧
    (1 / m.tau) ^ 2 * m.thresholdQuad =
      rawQuadA (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) +
        rawQuadB (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) * (m.D0 / (2 * m.H)) ∧
    (0 < m.thresholdQuad ↔ 0 <
      rawQuadA (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) +
        rawQuadB (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) * (m.D0 / (2 * m.H))) ∧
    (m.thresholdQuad = 0 ↔
      rawQuadA (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) +
        rawQuadB (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) * (m.D0 / (2 * m.H)) = 0) ∧
    (m.thresholdQuad = 0 →
      rawQuadRes (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H))
        (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H)) (m.ω₀ * (m.K1δ / (2 * m.H)))
        (Real.cos m.δ0 / Real.sin m.δ0) = 0) := by
  have hH : -1 / m.tau * (m.D0 / (2 * m.H)) ^ 2 -
      (m.ω₀ * m.K1 / (2 * m.H) + (-1 / m.tau) ^ 2) * (m.D0 / (2 * m.H)) +
      -1 / m.tau * (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H)) = 0 := by
    simp only [sigma] at hγ
    linear_combination hγ + (1 / m.tau + m.D0 / (2 * m.H)) * hβ
  have hβ' : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) - -1 / m.tau * (m.D0 / (2 * m.H)) := by
    rw [hβ]; ring
  have hs : m.sigma = m.D0 / (2 * m.H) - -1 / m.tau := by simp only [sigma]; ring
  have hq : (1 / m.tau) ^ 2 * m.thresholdQuad =
      rawQuadA (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) +
        rawQuadB (-1 / m.tau) (m.ω₀ * m.K1 / (2 * m.H)) (m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H))
          (m.ω₀ * (m.K1δ / (2 * m.H))) (Real.cos m.δ0 / Real.sin m.δ0) * (m.D0 / (2 * m.H)) := by
    rw [show (1 / m.tau) ^ 2 = (-1 / m.tau) ^ 2 by ring, thresholdQuad, hs]
    exact raw_core _ _ _ _ _ _ _ hβ' hH
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have hp : 0 < (1 / m.tau) ^ 2 := by positivity
  refine ⟨hH, hq, ?_, ?_, fun h0 => ?_⟩
  · rw [← hq]; exact (mul_pos_iff_of_pos_left hp).symm
  · rw [← hq]
    exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hp.ne'⟩
  · unfold rawQuadRes
    exact raw_res _ _ _ _ _ _ hH (by rw [← hq, h0, mul_zero])

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
