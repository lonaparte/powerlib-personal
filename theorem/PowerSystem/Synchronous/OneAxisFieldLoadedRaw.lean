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
  (`thresholdQuad_raw`);
* with `σ > 0`, `ν ≠ 0` the branch is fixed: `w − g = τσν² > 0`, so the other root has `ν² < 0`
  and `D₀/(2H) = ((w + e²) − √((w + e²)² − 4e²g))/(2e)`; `D₀ < 0 ↔ K₂K₃K₄ > 0`; and the sign of
  `Q` is a polynomial condition: `R = rawQuadRes > 0` gives `sign Q = sign B`, `R < 0` gives
  `sign Q = −sign S` (`S = rawQuadS = 2 e A + B (w + e²)`), `R = 0` gives `Q = 0 ↔ B S ≥ 0`
  (`thresholdQuad_raw_sign`; `e R` is the product, `e S` the sum, of `A + B κ` over both roots).

Scope.
* The loaded one-axis machine of `Synchronous.OneAxisFieldPumped.Loaded` at a Hopf point
  (`ν² = ω₀K₁/(2H) + D₀/(2Hτ)`, `ω₀(K₁ − K₂K₃K₄)/(2Hτ) = σν²`); `τ > 0` for the sign statements.
* `thresholdQuad_raw` keeps `D₀` implicit (a root of the Hopf quadratic);
  `thresholdQuad_raw_sign` selects the branch by `σ > 0`, `ν ≠ 0` (the Model boundary of
  `OneAxisFieldLoaded`) and states the sign of `Q` through the resultant `R`, `B` and `S`.
* Not covered: the centre-edge cases of `OneAxisFieldLoaded`.

Source: the open item of `theorem/PowerSystem/Synchronous/OneAxisFieldLoaded.lean` (Model boundary:
"`σ` and `ν` are kept as the Hopf data"); `Loaded.thresholdQuad`, `Loaded.machineQuad`,
`Loaded.orbit_at_threshold`.

Results.
* `Loaded.rawQuadA`, `Loaded.rawQuadB`, `Loaded.rawQuadRes` — the coefficients of `Q` in
  `D₀/(2H)` and the `D₀`-free resultant.
* `Loaded.thresholdQuad_raw` — the Hopf quadratic of `D₀/(2H)`, `(1/τ)² Q = A + B D₀/(2H)`, the
  sign and zero of `Q` by `A + B D₀/(2H)`, and `Q = 0 → rawQuadRes = 0`.
* `Loaded.rawQuadS`, `Loaded.thresholdQuad_raw_sign` — the Hopf branch of `D₀/(2H)`, the sign of
  `D₀` by `K₂K₃K₄`, and the sign of `Q` by `rawQuadRes`, `rawQuadB`, `rawQuadS`.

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

/-- The coefficient `S = 2 e A + B (w + e²)`: `e` times the sum of `A + B κ` over both roots of
the Hopf quadratic. -/
def rawQuadS (e w g x t : ℝ) : ℝ :=
  2 * e * rawQuadA e w g x t + rawQuadB e w g x t * (w + e ^ 2)

/-- The branch of the Hopf root and the sign of `A + B κ` on it. If `e < 0`, `κ` is a root of
`e κ² − (w + e²) κ + e g = 0` with `w − e κ > 0` and `g < w`, then `κ` is the root
`((w + e²) − √((w + e²)² − 4e²g))/(2e)`; `κ < 0 ↔ 0 < g`, `0 < κ ↔ g < 0`; and with
`R = e A² + A B (w + e²) + e B² g`, `S = 2 e A + B (w + e²)`: `R > 0` gives `A + B κ ≠ 0` with
the sign of `B`; `R < 0` gives `A + B κ ≠ 0` with the sign of `−S`; `R = 0` gives
`A + B κ = 0 ↔ 0 ≤ B S` and `0 < A + B κ ↔ 0 < B ∧ S < 0`. -/
@[tmio T, powerlib_foundation] private theorem raw_branch (e κ w g A B : ℝ) (he : e < 0)
    (hH : e * κ ^ 2 - (w + e ^ 2) * κ + e * g = 0) (hν : 0 < w - e * κ) (hg : g < w) :
    κ = ((w + e ^ 2) - Real.sqrt ((w + e ^ 2) ^ 2 - 4 * e ^ 2 * g)) / (2 * e) ∧
    (κ < 0 ↔ 0 < g) ∧ (0 < κ ↔ g < 0) ∧
    (0 < e * A ^ 2 + A * B * (w + e ^ 2) + e * B ^ 2 * g →
      (0 < A + B * κ ↔ 0 < B) ∧ A + B * κ ≠ 0) ∧
    (e * A ^ 2 + A * B * (w + e ^ 2) + e * B ^ 2 * g < 0 →
      (0 < A + B * κ ↔ 2 * e * A + B * (w + e ^ 2) < 0) ∧ A + B * κ ≠ 0) ∧
    (e * A ^ 2 + A * B * (w + e ^ 2) + e * B ^ 2 * g = 0 →
      (A + B * κ = 0 ↔ 0 ≤ B * (2 * e * A + B * (w + e ^ 2))) ∧
      (0 < A + B * κ ↔ 0 < B ∧ 2 * e * A + B * (w + e ^ 2) < 0)) := by
  have he0 : e ≠ 0 := he.ne
  -- the other root `k` and the gap `κ − k > 0`
  obtain ⟨k, hk⟩ : ∃ k, k = (w + e ^ 2) / e - κ := ⟨_, rfl⟩
  have hs : e * (κ + k) = w + e ^ 2 := by rw [hk]; field_simp; ring
  have hp : κ * k = g := by
    have : e * (κ * k) = e * g := by linear_combination κ * hs - hH
    exact mul_left_cancel₀ he0 this
  have h4 : e * (κ - e) < 0 := by
    have h2 : (w - e * κ) * (e * (κ - e)) = e ^ 2 * (g - w) := by linear_combination (-e) * hH
    have h3 : e ^ 2 * (g - w) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    by_contra h5
    have := mul_nonneg hν.le (le_of_not_gt h5)
    linarith
  have hd : 0 < κ - k := by
    have : e * (κ - k) < 0 := by linarith
    nlinarith
  obtain ⟨L, hL⟩ : ∃ L, L = A + B * κ := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L', L' = A + B * k := ⟨_, rfl⟩
  rw [← hL]
  have hR : e * (L * L') = e * A ^ 2 + A * B * (w + e ^ 2) + e * B ^ 2 * g := by
    rw [hL, hL', ← hp]; linear_combination A * B * hs
  have hS : e * (L + L') = 2 * e * A + B * (w + e ^ 2) := by
    rw [hL, hL']; linear_combination B * hs
  have hD : L - L' = B * (κ - k) := by rw [hL, hL']; ring
  rw [← hR, ← hS]
  refine ⟨?_, ?_, ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · have hq : (w + e ^ 2) ^ 2 - 4 * e ^ 2 * g = (-(e * (κ - k))) ^ 2 := by
      rw [← hp, ← hs]; ring
    have hpos : 0 ≤ -(e * (κ - k)) := by nlinarith
    rw [hq, Real.sqrt_sq hpos]
    field_simp
    linear_combination hs
  · rw [← hp]
    constructor
    · intro h; nlinarith
    · intro h
      by_contra h2
      have : 0 < k := by nlinarith
      nlinarith
  · rw [← hp]
    constructor
    · intro h; nlinarith
    · intro h
      by_contra h2
      have : k < 0 := by nlinarith
      nlinarith
  · have hn : L * L' < 0 := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg he.le (le_of_not_gt h)
      linarith
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => by rw [h, zero_mul] at hn; exact lt_irrefl _ hn⟩
    · have : L' < 0 := by
        by_contra h2
        have := mul_nonneg h.le (le_of_not_gt h2)
        linarith
      by_contra h2
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h2) hd.le
      linarith
    · by_contra h2
      have h3 : L' < L := by
        have := mul_pos h hd
        linarith
      have h5 : L' < 0 := lt_of_lt_of_le h3 (le_of_not_gt h2)
      have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h2) h5.le
      linarith
  · have hn : 0 < L * L' := by
      by_contra h
      have := mul_nonneg_of_nonpos_of_nonpos he.le (le_of_not_gt h)
      linarith
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => by rw [h, zero_mul] at hn; exact lt_irrefl _ hn⟩
    · have : 0 < L' := by
        by_contra h2
        have := mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt h2)
        linarith
      exact mul_neg_of_neg_of_pos he (by linarith)
    · have h3 : 0 < L + L' := by
        by_contra h2
        have := mul_nonneg_of_nonpos_of_nonpos he.le (le_of_not_gt h2)
        linarith
      by_contra h2
      have h5 : 0 < L' := by linarith [le_of_not_gt h2]
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h2) h5.le
      linarith
  · have hz : L * L' = 0 := (mul_eq_zero.1 hr).resolve_left he0
    rcases mul_eq_zero.1 hz with h0 | h0
    · have hL'v : L' = -(B * (κ - k)) := by linear_combination h0 - hD
      have hBS : B * (e * (L + L')) = -(e * B ^ 2 * (κ - k)) := by rw [h0, hL'v]; ring
      refine ⟨⟨fun _ => ?_, fun _ => h0⟩, ⟨fun h => absurd h0 (ne_of_gt h), fun ⟨h1, h2⟩ => ?_⟩⟩
      · rw [hBS]; nlinarith [sq_nonneg B]
      · rw [h0, hL'v] at h2; nlinarith
    · have hLv : L = B * (κ - k) := by linear_combination hD + h0
      have hBS : B * (e * (L + L')) = e * B ^ 2 * (κ - k) := by rw [h0, hLv]; ring
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun ⟨h1, _⟩ => ?_⟩⟩
      · rw [h] at hLv
        rcases mul_eq_zero.1 hLv.symm with hB | hB
        · rw [hBS, hB]; simp
        · exact absurd hB hd.ne'
      · rw [hBS] at h
        have hB : B = 0 := by
          by_contra hB
          have : 0 < B ^ 2 := by positivity
          nlinarith [mul_pos this hd]
        rw [hLv, hB, zero_mul]
      · have h1 : 0 < B := by
          rw [hLv] at h; by_contra h1; nlinarith
        refine ⟨h1, ?_⟩
        rw [h0, add_zero, hLv]; nlinarith
      · rw [hLv]; exact mul_pos h1 hd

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

/-- **The sign of `Q` in the machine data.** With `σ > 0`, `ν ≠ 0` (and `H, ω₀, τ > 0`) the
Hopf damping is the branch `D₀/(2H) = ((w + e²) − √((w + e²)² − 4e²g))/(2e)` of the Hopf
quadratic (the other root has `ν² < 0`, as `w − g = τσν² > 0`), `D₀ < 0 ↔ K₂K₃K₄ > 0` and
`D₀ > 0 ↔ K₂K₃K₄ < 0`; and with `R = rawQuadRes`, `B = rawQuadB`,
`S = rawQuadS = 2 e A + B (w + e²)`, all at `e = −1/τ`, `w = ω₀K₁/(2H)`, `g = ω₀K₂K₃K₄/(2H)`,
`x = ω₀K₁δ/(2H)`, `t = cot δ₀` (named by the hypotheses `he`, …, `ht`):
* `R > 0`: `Q ≠ 0` and `Q > 0 ↔ B > 0`;
* `R < 0`: `Q ≠ 0` and `Q > 0 ↔ S < 0`;
* `R = 0`: `Q = 0 ↔ B S ≥ 0`, and `Q > 0 ↔ B > 0 ∧ S < 0`.
So the verdict `sign(D₀ Q)` of `orbit_at_threshold` is decided by polynomials in the data. -/
@[tmio M, powerlib_domain] theorem thresholdQuad_raw_sign (hH : 0 < m.H) (hω : 0 < m.ω₀)
    (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe) (hd : 0 < m.Xd + m.Xe) (hν : m.ν ≠ 0)
    (hσ : 0 < m.sigma)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (e w g x t : ℝ) (he : e = -1 / m.tau) (hw : w = m.ω₀ * m.K1 / (2 * m.H))
    (hg : g = m.ω₀ * (m.K2 * m.K3 * m.K4) / (2 * m.H)) (hx : x = m.ω₀ * (m.K1δ / (2 * m.H)))
    (ht : t = Real.cos m.δ0 / Real.sin m.δ0) :
    m.D0 / (2 * m.H) = (w + e ^ 2 - Real.sqrt ((w + e ^ 2) ^ 2 - 4 * e ^ 2 * g)) / (2 * e) ∧
    (m.D0 < 0 ↔ 0 < m.K2 * m.K3 * m.K4) ∧ (0 < m.D0 ↔ m.K2 * m.K3 * m.K4 < 0) ∧
    (0 < rawQuadRes e w g x t →
      (0 < m.thresholdQuad ↔ 0 < rawQuadB e w g x t) ∧ m.thresholdQuad ≠ 0) ∧
    (rawQuadRes e w g x t < 0 →
      (0 < m.thresholdQuad ↔ rawQuadS e w g x t < 0) ∧ m.thresholdQuad ≠ 0) ∧
    (rawQuadRes e w g x t = 0 →
      (m.thresholdQuad = 0 ↔ 0 ≤ rawQuadB e w g x t * rawQuadS e w g x t) ∧
      (0 < m.thresholdQuad ↔ 0 < rawQuadB e w g x t ∧ rawQuadS e w g x t < 0)) := by
  obtain ⟨hH2, -, hpos, hzero, -⟩ := m.thresholdQuad_raw hT ha hd hβ hγ
  rw [← he, ← hw, ← hg] at hH2
  rw [← he, ← hw, ← hg, ← hx, ← ht] at hpos hzero
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have he0 : e < 0 := he ▸ div_neg_of_neg_of_pos (by norm_num) hτ
  have hν2 : 0 < w - e * (m.D0 / (2 * m.H)) := by
    have : w - e * (m.D0 / (2 * m.H)) = m.ν ^ 2 := by
      rw [hβ, he, hw]; field_simp; ring
    rw [this]; positivity
  have hgw : g < w := by
    have h1 : 0 < m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) := by
      rw [hγ]; positivity
    have h2 : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = (w - g) / m.tau := by
      rw [hw, hg]; field_simp
    rw [h2] at h1
    linarith [(div_pos_iff_of_pos_right hτ).1 h1]
  obtain ⟨hk, hneg, hposκ, h1, h2, h3⟩ :=
    raw_branch _ _ _ _ (rawQuadA e w g x t) (rawQuadB e w g x t) he0 hH2 hν2 hgw
  have hc : 0 < 2 * m.H := by positivity
  have hcg : 0 < m.ω₀ / (2 * m.H) := by positivity
  have hgK : g = m.ω₀ / (2 * m.H) * (m.K2 * m.K3 * m.K4) := by rw [hg]; ring
  have hD : m.D0 = 2 * m.H * (m.D0 / (2 * m.H)) := by field_simp
  have hk1 : m.D0 < 0 ↔ m.D0 / (2 * m.H) < 0 :=
    ⟨fun h => div_neg_of_neg_of_pos h hc, fun h => by rw [hD]; exact mul_neg_of_pos_of_neg hc h⟩
  have hk2 : 0 < m.D0 ↔ 0 < m.D0 / (2 * m.H) := (div_pos_iff_of_pos_right hc).symm
  have hg1 : 0 < g ↔ 0 < m.K2 * m.K3 * m.K4 := by
    rw [hgK]; exact mul_pos_iff_of_pos_left hcg
  have hg2 : g < 0 ↔ m.K2 * m.K3 * m.K4 < 0 := by
    rw [hgK]
    exact ⟨fun h => by
      by_contra h'; exact absurd h (not_lt.2 (mul_nonneg hcg.le (le_of_not_gt h'))),
      fun h => mul_neg_of_pos_of_neg hcg h⟩
  refine ⟨hk, by rw [hk1, hneg, hg1], by rw [hk2, hposκ, hg2], fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · unfold rawQuadRes at h
    exact ⟨hpos.trans (h1 h).1, fun h0 => (h1 h).2 (hzero.1 h0)⟩
  · unfold rawQuadRes at h
    unfold rawQuadS
    exact ⟨hpos.trans (h2 h).1, fun h0 => (h2 h).2 (hzero.1 h0)⟩
  · unfold rawQuadRes at h
    unfold rawQuadS
    rw [hpos, hzero]; exact h3 h

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
