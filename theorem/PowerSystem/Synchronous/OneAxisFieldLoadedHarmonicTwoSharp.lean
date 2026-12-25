import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoBranch
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoSharpCertG
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoSharpCertP
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoSharpCertM

/-! # The loaded one-axis machine: the sharp constant `cStar` of `harmG harmData 2 > 0` for `D₀ > 0`

On the threshold with `Q = 0` and `D₀ > 0` the sign of `Δ₃ = (π/ν)² harmG harmData 2` is not
constant (`Loaded.exists_threshold_harmG_two_sign`); it is positive for `σ ≥ 11/10 ν`
(`Loaded.harmG_two_pos_region`). This file determines the sharp constant:
`HarmTwoSharp.cStar` is the supremum of `σ/ν` over the machines at their Hopf point on the
threshold with `D₀ > 0`, `Q = 0` and `harmG harmData 2 ≤ 0`, and
* `Loaded.harmG_two_pos_iff_cStar`: "`σ ≥ c ν` forces `harmG harmData 2 > 0` on every such
  machine" holds iff `c ≥ cStar`;
* `Loaded.harmG_two_pos_cStar`: `σ ≥ cStar ν` gives `harmG harmData 2 > 0` (the supremum is not
  attained), and `Loaded.exists_harmG_two_neg_below`: for every `c < cStar` a machine with
  `c ν < σ < cStar ν` and `harmG harmData 2 < 0`;
* `HarmTwoSharp.cStar_bounds`: `8219/7734 < cStar ≤ 6321/5948` (an interval of width
  `4.3 · 10⁻⁸` around `cStar ≈ 1.0627101267`); `Loaded.harmG_two_pos_sharp`,
  `Loaded.orbit_at_threshold_third_sharp`: `harmG harmData 2 > 0`, `Δ₃ > 0` and a locally
  exponentially stable forced orbit for `σ ≥ 6321/5948 ν` (replacing `11/10`);
  `Loaded.exists_harmG_two_neg_near`: a machine with every hypothesis of
  `orbit_at_threshold_third`, `D₀ > 0`, `σ = 8219/7734 ν` and `harmG harmData 2 < 0`;
* `Loaded.doubly_degenerate_lt_cStar`: the doubly degenerate set `Q = 0 = harmG harmData 2`
  lies in `σ < cStar ν`.

The mechanism (reduced variables `s = σ`, `u = −e − s`, `T = t²`, `p₈` the coefficient of `T⁸`
in `P*`): on `53/50 ≤ σ/ν ≤ 11/10` real roots of `Q` force `−u ≥ 47/50 s`, `T ≥ 13`, `d₁ > 0`,
and there `mSum > 0` (`HarmTwoSharp.region_box`, `HarmTwoSharp.mSum_pos_box`); `P* > 0` for
`−u ≥ 24/25 s` and `P* = T⁸ p₈ + R₇` with `R₇ > 0` otherwise (`HarmTwoSharp.cert_P`,
`HarmTwoSharp.cert_R`). Hence `harmG harmData 2 ≤ 0` at a ratio `σ/ν ≥ 53/50` forces `p₈ < 0`
at that ratio (`HarmTwoSharp.gTil_fail`), and conversely `p₈ < 0 < d₁` gives, for large `T`,
`P* < 0` and a root with `G̃ < 0` (`HarmTwoSharp.neg_of_p8`, `Loaded.exists_neg_of_p8`). Since
`p₈ > 0` for `σ ≥ 6321/5948 ν` (`HarmTwoSharp.cert_p8`) and `p₈ < 0 < d₁` at a point with
`σ = 8219/7734 ν` (`HarmTwoSharp.p8_low`, `HarmTwoSharp.d1_low`), and `{p₈ < 0 < d₁}` is open,
the set of failing ratios is bounded by `6321/5948`, contains `8219/7734` and is open above
`53/50`.

Scope.
* The loaded one-axis machine at its Hopf point on the threshold with `D̂ > 0`, `Q = 0`,
  `D₀ > 0`, under the hypotheses of `orbit_at_threshold_third`.
* Not proved here: the algebraic value of `cStar`. Exactly: `cStar²` is the unique positive root
  in `((8219/7734)², (6321/5948)²)` of an irreducible integer polynomial of degree `117` (a factor
  of the discriminant of `p₈` in `−u/s`), `cStar = 1.06271012666881…`, reached at
  `−u/s = 0.951686…`; this was computed exactly outside Lean and is not stated as a theorem.

Source: `HarmTwoSign.gTil_sign_rule`, `Loaded.harmG_two_remainder`, `Loaded.ofReduced_spec`
(`OneAxisFieldLoadedHarmonicTwoMixed`); `HarmTwoSign.gTil_sign_branch`,
`Loaded.harmG_two_sign_gTil`, `Loaded.ofReduced_harmG_sign`
(`OneAxisFieldLoadedHarmonicTwoBranch`); `HarmTwoSign.region_pos`
(`OneAxisFieldLoadedHarmonicTwoRegion`); the certificates of
`OneAxisFieldLoadedHarmonicTwoSharpCertG`, `…SharpCertP`, `…SharpCertM`;
`Loaded.orbit_at_threshold_third`, `Loaded.delta3_harmonic` (`OneAxisFieldLoaded`,
`OneAxisFieldLoadedThird`); P. Kundur, *Power System Stability and Control* (1994) §12.3 (the
one-axis coefficients `K₁ … K₄`).

Results.
* `HarmTwoSharp.sharp_pos`, `HarmTwoSharp.gTil_pos_sharp` — `P*, mSum > 0`, `G̃ > 0` for
  `σ ≥ 6321/5948 ν`.
* `HarmTwoSharp.fail_p8`, `HarmTwoSharp.gTil_fail`, `HarmTwoSharp.neg_of_p8` — failure forces
  `p₈ < 0`, and `p₈ < 0 < d₁` gives failure.
* `HarmTwoSharp.cStar`, `HarmTwoSharp.cStar_bounds` — the sharp constant.
* `Loaded.exists_neg_of_p8`, `Loaded.harmG_two_pos_cStar`, `Loaded.harmG_two_pos_iff_cStar`,
  `Loaded.exists_harmG_two_neg_below`, `Loaded.harmG_two_pos_sharp`,
  `Loaded.orbit_at_threshold_third_sharp`, `Loaded.exists_harmG_two_neg_near`,
  `Loaded.doubly_degenerate_lt_cStar` — the machine statements.

Corrections.
None: an extension (the sharp constant of the certified region `σ ≥ 11/10 ν` of
`OneAxisFieldLoadedHarmonicTwoRegion`, whose threshold was known numerically only).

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
open powerlib.Dynamics.SparsePolyCertificate

namespace HarmTwoSharp

open HarmTwoSign

/-- **`P* > 0` and `mSum > 0` for `σ ≥ 6321/5948 ν`** where `Q` has real roots: for `ν > 0`,
`6321 ν ≤ 5948 s`, `u < 0 < s + u`, `T ≥ 0`, `discQ ≥ 0`. -/
@[tmio M, powerlib_domain] theorem sharp_pos (T ν s u : ℝ) (hν : 0 < ν) (hc : 6321 * ν ≤ 5948 * s)
    (hu : u < 0) (hsu : 0 < s + u) (hT : 0 ≤ T) (hd : 0 ≤ discQ s u ν T) :
    0 < pStar s u ν T ∧ 0 < mSum s u ν T := by
  rcases le_total (10 * s) (11 * ν) with h₂ | h₂
  · have h₁ : 53 * ν ≤ 50 * s := by linarith
    obtain ⟨hr, hT13, -⟩ := region_box T ν s u hν h₁ h₂ hu hsu hT hd
    refine ⟨?_, mSum_pos_box T ν s u hν h₁ h₂ hr (by linarith) hT13 hd⟩
    rw [pStar_eval]
    rcases le_total (24 * s) (-(25 * u)) with hw | hw
    · exact cert_P T ν s u hν h₁ h₂ hw (by linarith) hT13
    · rw [pStar_split]
      have hR := cert_R T ν s u hν h₁ h₂ hr hw hT13
      have hp := cert_p8 ν s u hν hc h₂ hr hw
      have : 0 ≤ T ^ 8 * eval [ν, s, u] p8Data := by positivity
      linarith
  · exact region_pos s u ν T hν (by linarith) hu hsu hT hd

/-- **`G̃ > 0` on `Q = 0` for `e < 0 < e + s`, `σ ≥ 6321/5948 ν`.** -/
@[tmio M, powerlib_domain] theorem gTil_pos_sharp (e s ν t x : ℝ) (hν : 0 < ν)
    (hc : 6321 * ν ≤ 5948 * s) (he : e < 0) (hes : 0 < e + s) (hQ : machineQuad e s ν x t = 0) :
    0 < gTil e s ν t x := by
  obtain ⟨u, rfl⟩ : ∃ u, e = -s - u := ⟨-s - e, by ring⟩
  have hs : 0 < s := by nlinarith
  obtain ⟨-, -, hw, hP, -, -⟩ := HarmTwoSign.gTil_sign_rule s u ν t x hs hν hQ
  have hd : 0 ≤ HarmTwoSign.discQ s u ν (t ^ 2) := by rw [← hw]; positivity
  obtain ⟨hP', hM'⟩ := sharp_pos (t ^ 2) ν s u hν hc (by linarith) (by linarith) (by positivity) hd
  have h := hP hP'
  rw [sign_pos hM'] at h
  exact sign_eq_one_iff.1 h

/-- **Failure forces `p₈ < 0`.** On `53/50 ν ≤ s ≤ 11/10 ν`, `u < 0 < s + u`, `T ≥ 0`,
`discQ ≥ 0`: if `P* ≤ 0` then `p₈ < 0` and `d₁ > 0`. -/
@[tmio M, powerlib_domain] theorem fail_p8 (T ν s u : ℝ) (hν : 0 < ν) (h₁ : 53 * ν ≤ 50 * s)
    (h₂ : 10 * s ≤ 11 * ν) (hu : u < 0) (hsu : 0 < s + u) (hT : 0 ≤ T)
    (hd : 0 ≤ discQ s u ν T) (hP : pStar s u ν T ≤ 0) :
    eval [ν, s, u] p8Data < 0 ∧ 0 < eval [ν, s, u] d1Data := by
  obtain ⟨hr, hT13, hd1⟩ := region_box T ν s u hν h₁ h₂ hu hsu hT hd
  refine ⟨?_, hd1⟩
  rw [pStar_eval] at hP
  rcases le_total (24 * s) (-(25 * u)) with hw | hw
  · have := cert_P T ν s u hν h₁ h₂ hw (by linarith) hT13
    linarith
  · rw [pStar_split] at hP
    have hR := cert_R T ν s u hν h₁ h₂ hr hw hT13
    have hT8 : 0 < T ^ 8 := by positivity
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hT8.le hc]

/-- **`G̃ ≤ 0` at a root forces `p₈ < 0`.** For `ν > 0`, `53/50 ν ≤ s ≤ 11/10 ν`,
`e < 0 < e + s`, `Q = 0` and `G̃ ≤ 0`: `p₈ < 0 < d₁` at `(ν, s, −e − s)`. -/
@[tmio M, powerlib_domain] theorem gTil_fail (e s ν t x : ℝ) (hν : 0 < ν) (h₁ : 53 * ν ≤ 50 * s)
    (h₂ : 10 * s ≤ 11 * ν) (he : e < 0) (hes : 0 < e + s) (hQ : machineQuad e s ν x t = 0)
    (hG : gTil e s ν t x ≤ 0) :
    eval [ν, s, -e - s] p8Data < 0 ∧ 0 < eval [ν, s, -e - s] d1Data := by
  obtain ⟨u, rfl⟩ : ∃ u, e = -s - u := ⟨-s - e, by ring⟩
  have hs : 0 < s := by nlinarith
  have hus : -(-s - u) - s = u := by ring
  rw [hus]
  obtain ⟨-, -, hw, hP, -, -⟩ := HarmTwoSign.gTil_sign_rule s u ν t x hs hν hQ
  have hd : 0 ≤ HarmTwoSign.discQ s u ν (t ^ 2) := by rw [← hw]; positivity
  obtain ⟨hr, hT13, -⟩ := region_box (t ^ 2) ν s u hν h₁ h₂ (by linarith) (by linarith)
    (by positivity) hd
  have hM := mSum_pos_box (t ^ 2) ν s u hν h₁ h₂ hr (by linarith) hT13 hd
  refine fail_p8 (t ^ 2) ν s u hν h₁ h₂ (by linarith) (by linarith) (by positivity) hd ?_
  by_contra hc; push Not at hc
  have h := hP hc
  rw [sign_pos hM, sign_eq_one_iff] at h
  linarith

/-- **`p₈ < 0 < d₁` gives a root with `G̃ < 0`.** For `ν, s > 0` and any `u` with
`p₈(ν, s, u) < 0` and `d₁(ν, s, u) > 0` there are `t ≠ 0` and a root `x` of `Q` at
`e = −s − u` with `G̃ < 0`: for large `T = t²`, `P* < 0` (`exists_neg_deg8`) and `discQ > 0`,
the two roots of `Q` carry values of opposite signs. -/
@[tmio M, powerlib_domain] theorem neg_of_p8 (ν s u : ℝ) (hν : 0 < ν) (hs : 0 < s)
    (hp8 : eval [ν, s, u] p8Data < 0) (hd1 : 0 < eval [ν, s, u] d1Data) :
    ∃ t x : ℝ, t ≠ 0 ∧ machineQuad (-s - u) s ν x t = 0 ∧ gTil (-s - u) s ν t x < 0 := by
  have h8 : (fun k => eval [ν, s, u] (blk psData k)) 8 < 0 := by
    simp only [block_eight]; exact hp8
  obtain ⟨T, hTM, hT1, hneg⟩ := exists_neg_deg8 (fun k => eval [ν, s, u] (blk psData k)) h8
    (-(eval [ν, s, u] d0Data) / eval [ν, s, u] d1Data + 1)
  have hP : pStar s u ν T < 0 := by rw [pStar_eval, pStar_blocks]; exact hneg
  have hD : 0 < discQ s u ν T := by
    rw [discQ_split]
    have : -(eval [ν, s, u] d0Data) / eval [ν, s, u] d1Data < T := by linarith
    rw [div_lt_iff₀ hd1] at this
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt T := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.2 (by linarith)
  have hTt : T = t ^ 2 := by rw [ht, Real.sq_sqrt (by linarith)]
  rw [hTt] at hP hD
  -- `q₁ t ≠ 0`
  have hz : remQ1 (-s - u) s ν t * t ≠ 0 := by
    intro hz
    have hK : 0 < 5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 := by positivity
    have h0 : 5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * pStar s u ν (t ^ 2) =
        quadXX s ν * remQ0 (-s - u) s ν t ^ 2 := by
      rw [mProd_eq]
      linear_combination (remQ1 (-s - u) s ν t * t * (quadTT (-s - u) s ν * t ^ 2 +
        quadOne s ν) - remQ0 (-s - u) s ν t * quadXT (-s - u) s ν * t) * hz
    have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
    have : 0 ≤ quadXX s ν * remQ0 (-s - u) s ν t ^ 2 := by positivity
    nlinarith [mul_neg_of_pos_of_neg hK hP]
  have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
  have hr0 : 0 < Real.sqrt (discQ s u ν (t ^ 2)) := Real.sqrt_pos.2 hD
  -- the branch with `B = q₁ t ε √discQ < 0`
  obtain ⟨ε, hε, hB⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      remQ1 (-s - u) s ν t * t * ε * Real.sqrt (discQ s u ν (t ^ 2)) < 0 := by
    rcases lt_or_gt_of_ne hz with hz' | hz'
    · exact ⟨1, Or.inl rfl, by rw [mul_one]; exact mul_neg_of_neg_of_pos hz' hr0⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : remQ1 (-s - u) s ν t * t * -1 * Real.sqrt (discQ s u ν (t ^ 2)) =
          -(remQ1 (-s - u) s ν t * t * Real.sqrt (discQ s u ν (t ^ 2))) := by ring
      rw [this]; exact neg_neg_of_pos (mul_pos hz' hr0)
  refine ⟨t, (-(quadXT (-s - u) s ν * t) + ε * Real.sqrt (discQ s u ν (t ^ 2))) /
    (2 * quadXX s ν), ht0.ne', ?_⟩
  have ha' : quadXX s ν ≠ 0 := ha.ne'
  have hx : 2 * quadXX s ν * ((-(quadXT (-s - u) s ν * t) + ε * Real.sqrt (discQ s u ν (t ^ 2))) /
      (2 * quadXX s ν)) + quadXT (-s - u) s ν * t = ε * Real.sqrt (discQ s u ν (t ^ 2)) := by
    field_simp; ring
  obtain ⟨hQ, -, i₂, -⟩ := gTil_sign_branch s u ν t _ ε hs hν hε hD.le hx
  exact ⟨hQ, i₂.2 (Or.inr (Or.inr ⟨hB, hP⟩))⟩

end HarmTwoSharp

namespace Loaded

open HarmTwoSharp

set_option maxHeartbeats 1000000 in
/-- **A machine with `harmG harmData 2 < 0` from `p₈ < 0 < d₁`.** For `ν, s > 0`,
`u < 0 < s + u`, `p₈(ν, s, u) < 0 < d₁(ν, s, u)`: a machine at its Hopf point on the threshold
with `D₀ > 0`, `Q = 0` (all hypotheses of `orbit_at_threshold_third`), `σ = s`, `ν = ν` and
`harmG harmData 2 < 0`. -/
@[tmio M, powerlib_domain] theorem exists_neg_of_p8 (ν s u : ℝ) (hν : 0 < ν) (hs : 0 < s)
    (hu : u < 0) (hsu : 0 < s + u) (hp8 : eval [ν, s, u] p8Data < 0)
    (hd1 : 0 < eval [ν, s, u] d1Data) :
    ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ m.sigma = s ∧ m.ν = ν ∧ harmG m.harmData 2 < 0 := by
  obtain ⟨t, x, ht, hQ, hG⟩ := neg_of_p8 ν s u hν hs hp8 hd1
  obtain ⟨m, hm, hσ, hνm, -, -, -, hsg⟩ := ofReduced_harmG_sign (-s - u) s ν t x (by linarith) hν
    (by linarith) ht hQ
  refine ⟨m, hm, hσ, hνm, ?_⟩
  rw [sign_neg hG] at hsg
  exact sign_eq_neg_one_iff.1 hsg

end Loaded

namespace HarmTwoSharp

/-- **The sharp constant**: the supremum of `σ/ν` over the machines at their Hopf point on the
threshold with `D̂ > 0`, `D₀ > 0`, `Q = 0` and `harmG harmData 2 ≤ 0`. -/
def cStar : ℝ :=
  sSup {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ}

/-- A ratio realised by `p₈ < 0 < d₁` belongs to the failing set. -/
@[tmio M, powerlib_domain] theorem mem_fail_of_p8 (ν s u : ℝ) (hν : 0 < ν) (hs : 0 < s) (hu : u < 0)
    (hsu : 0 < s + u) (hp8 : eval [ν, s, u] p8Data < 0) (hd1 : 0 < eval [ν, s, u] d1Data) :
    s / ν ∈ {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} := by
  obtain ⟨m, hm, hσ, hνm, hG⟩ := Loaded.exists_neg_of_p8 ν s u hν hs hu hsu hp8 hd1
  exact ⟨m, hm, hG.le, by rw [hσ, hνm]⟩

/-- Every failing ratio has `σ < 6321/5948 ν`. -/
@[tmio M, powerlib_domain] theorem fail_lt (ρ : ℝ)
    (h : ρ ∈ {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ}) :
    ρ < 6321 / 5948 := by
  obtain ⟨m, ⟨hH, hT, ha, hq, hd, hω, hν, hD0, hβ, hγ, hσ, hD, hthr', hQ⟩, hG, rfl⟩ := h
  rw [div_lt_iff₀ hν]
  by_contra hc; push Not at hc
  have hτ : 0 < m.tau := by
    simp only [Loaded.tau, Loaded.K3, Loaded.base, OneAxis.Machine.K₃]
    exact mul_pos (div_pos ha hd) hT
  have he : -1 / m.tau < 0 := div_neg_of_neg_of_pos (by norm_num) hτ
  have hes : 0 < -1 / m.tau + m.sigma := by
    have h2 : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [Loaded.sigma]; ring
    rw [h2]; positivity
  have hQ' := hQ
  simp only [Loaded.thresholdQuad] at hQ'
  have hGt := gTil_pos_sharp (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
    (m.ω₀ * (m.K1δ / (2 * m.H))) hν (by linarith) he hes hQ'
  have hsg := m.harmG_two_sign_gTil hH hT ha hq hd hω hν hD0.ne' hβ hγ hσ hD hthr' hQ
  rw [sign_pos hGt, sign_eq_one_iff] at hsg
  linarith

/-- A failing ratio `≥ 53/50` comes with `p₈ < 0 < d₁` at a point of that ratio. -/
@[tmio M, powerlib_domain] theorem fail_p8_of_mem (ρ : ℝ) (hρ : 53 / 50 ≤ ρ)
    (h : ρ ∈ {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ}) :
    ∃ ν s u : ℝ, 0 < ν ∧ 0 < s ∧ u < 0 ∧ 0 < s + u ∧ s = ρ * ν ∧
      eval [ν, s, u] p8Data < 0 ∧ 0 < eval [ν, s, u] d1Data := by
  have hlt := fail_lt ρ h
  obtain ⟨m, ⟨hH, hT, ha, hq, hd, hω, hν, hD0, hβ, hγ, hσ, hD, hthr', hQ⟩, hG, rfl⟩ := h
  have hτ : 0 < m.tau := by
    simp only [Loaded.tau, Loaded.K3, Loaded.base, OneAxis.Machine.K₃]
    exact mul_pos (div_pos ha hd) hT
  have he : -1 / m.tau < 0 := div_neg_of_neg_of_pos (by norm_num) hτ
  have hes : 0 < -1 / m.tau + m.sigma := by
    have h2 : -1 / m.tau + m.sigma = m.D0 / (2 * m.H) := by simp only [Loaded.sigma]; ring
    rw [h2]; positivity
  have hQ' := hQ
  simp only [Loaded.thresholdQuad] at hQ'
  have hsg := m.harmG_two_sign_gTil hH hT ha hq hd hω hν hD0.ne' hβ hγ hσ hD hthr' hQ
  have hGt : gTil (-1 / m.tau) m.sigma m.ν (Real.cos m.δ0 / Real.sin m.δ0)
      (m.ω₀ * (m.K1δ / (2 * m.H))) ≤ 0 := by
    by_contra hc; push Not at hc
    rw [sign_pos hc, sign_eq_one_iff] at hsg; linarith
  have hρν : m.sigma = m.sigma / m.ν * m.ν := by field_simp
  have h₁ : 53 * m.ν ≤ 50 * m.sigma := by
    rw [hρν]; nlinarith
  have h₂ : 10 * m.sigma ≤ 11 * m.ν := by
    rw [hρν]; nlinarith
  obtain ⟨hp, hd1⟩ := gTil_fail (-1 / m.tau) m.sigma m.ν _ _ hν h₁ h₂ he hes hQ' hGt
  exact ⟨m.ν, m.sigma, -(-1 / m.tau) - m.sigma, hν, hσ, by linarith, by
    have : 0 < 1 / m.tau := by positivity
    have e2 : m.sigma + (-(-1 / m.tau) - m.sigma) = 1 / m.tau := by ring
    linarith, hρν, hp, hd1⟩

/-- **The failing set is open above `53/50`**: a failing ratio `ρ ≥ 53/50` is followed by a larger
failing ratio, realised with `harmG harmData 2 < 0`. -/
@[tmio M, powerlib_domain] theorem fail_open (ρ : ℝ) (hρ : 53 / 50 ≤ ρ)
    (h : ρ ∈ {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ}) :
    ∃ ρ' > ρ, ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 < 0 ∧ m.sigma / m.ν = ρ' := by
  obtain ⟨ν, s, u, hν, hs, hu, hsu, hsρ, hp, hd1⟩ := fail_p8_of_mem ρ hρ h
  have hρ0 : 0 < ρ := by linarith
  set r := -u / s with hr
  have hus : u = -(r * s) := by rw [hr]; field_simp
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) hs
  have hr1 : r < 1 := by rw [hr, div_lt_one hs]; linarith
  have cp : Continuous fun x : ℝ => eval [ν, x * ν, -(r * (x * ν))] p8Data :=
    continuous_eval3 _ continuous_const (by fun_prop) (by fun_prop)
  have cd : Continuous fun x : ℝ => eval [ν, x * ν, -(r * (x * ν))] d1Data :=
    continuous_eval3 _ continuous_const (by fun_prop) (by fun_prop)
  have e1 : eval [ν, ρ * ν, -(r * (ρ * ν))] p8Data < 0 := by rw [← hsρ, ← hus]; exact hp
  have e2 : 0 < eval [ν, ρ * ν, -(r * (ρ * ν))] d1Data := by rw [← hsρ, ← hus]; exact hd1
  have ev : ∀ᶠ x in 𝓝 ρ, eval [ν, x * ν, -(r * (x * ν))] p8Data < 0 ∧
      0 < eval [ν, x * ν, -(r * (x * ν))] d1Data ∧ 0 < x :=
    (cp.continuousAt.eventually_lt continuousAt_const e1).and
      ((continuousAt_const.eventually_lt cd.continuousAt e2).and
        (continuousAt_const.eventually_lt continuousAt_id hρ0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ev
  have hdist : dist (ρ + δ / 2) ρ < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  obtain ⟨hpx, hdx, hx0⟩ := hball hdist
  have hxν : 0 < (ρ + δ / 2) * ν := mul_pos hx0 hν
  have hsu' : 0 < (ρ + δ / 2) * ν + -(r * ((ρ + δ / 2) * ν)) := by
    have h := mul_pos (sub_pos.2 hr1) hxν
    linarith [h, show (1 - r) * ((ρ + δ / 2) * ν) = (ρ + δ / 2) * ν - r * ((ρ + δ / 2) * ν) by ring]
  obtain ⟨m, hm, hσ, hνm, hG⟩ := Loaded.exists_neg_of_p8 ν ((ρ + δ / 2) * ν)
    (-(r * ((ρ + δ / 2) * ν))) hν hxν (by have := mul_pos hr0 hxν; linarith) hsu' hpx hdx
  refine ⟨ρ + δ / 2, by linarith, m, hm, hG, ?_⟩
  rw [hσ, hνm]; field_simp

/-- The ratio `8219/7734` fails. -/
@[tmio M, powerlib_domain] theorem c1_mem :
    (8219 / 7734 : ℝ) ∈
      {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} := by
  have h := mem_fail_of_p8 773400000 821900000 (-782194011) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) p8_low d1_low
  have e : (821900000 : ℝ) / 773400000 = 8219 / 7734 := by norm_num
  rwa [e] at h

/-- The failing set is bounded above by `6321/5948`. -/
@[tmio M, powerlib_domain] theorem fail_bdd :
    BddAbove {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} :=
  ⟨6321 / 5948, fun ρ h => (fail_lt ρ h).le⟩

/-- **The bounds of the sharp constant**: `8219/7734 < cStar ≤ 6321/5948`. -/
@[tmio M, powerlib_domain] theorem cStar_bounds : 8219 / 7734 < cStar ∧ cStar ≤ 6321 / 5948 := by
  refine ⟨?_, csSup_le ⟨_, c1_mem⟩ fun ρ h => (fail_lt ρ h).le⟩
  obtain ⟨ρ', hρ', m, hm, hG, hρm⟩ := fail_open (8219 / 7734) (by norm_num) c1_mem
  exact lt_of_lt_of_le hρ' (le_csSup fail_bdd ⟨m, hm, hG.le, hρm⟩)

/-- **The supremum is not attained**: `cStar` itself is not a failing ratio. -/
@[tmio M, powerlib_domain] theorem cStar_not_mem :
    cStar ∉ {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} := by
  intro h
  obtain ⟨ρ', hρ', m, hm, hG, hρm⟩ := fail_open cStar (by linarith [cStar_bounds.1]) h
  have h' : ρ' ≤ cStar := le_csSup fail_bdd ⟨m, hm, hG.le, hρm⟩
  linarith

end HarmTwoSharp

namespace Loaded

open HarmTwoSharp

variable (m : Loaded)

set_option maxHeartbeats 1000000 in
/-- **`harmG harmData 2 > 0` for `σ ≥ cStar ν`.** At the Hopf point, on the threshold `hthr'`
with `D̂ > 0`, `Q = 0` and `D₀ > 0`: `σ ≥ cStar ν` gives `harmG harmData 2 > 0`. -/
@[tmio M, powerlib_domain] theorem harmG_two_pos_cStar (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : 0 < m.D0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (hc : cStar * m.ν ≤ m.sigma) :
    0 < harmG m.harmData 2 := by
  by_contra hG; push Not at hG
  have hmem : m.sigma / m.ν ∈
      {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} :=
    ⟨m, ⟨hH, hT, ha, hq, hd, hω, hν, hD0, hβ, hγ, hσ, hD, hthr', hQ⟩, hG, rfl⟩
  have h1 := le_csSup fail_bdd hmem
  have h2 : cStar ≤ m.sigma / m.ν := by rw [le_div_iff₀ hν]; exact hc
  have e : m.sigma / m.ν = cStar := le_antisymm h1 h2
  exact cStar_not_mem (e ▸ hmem)

/-- **`cStar` is the sharp constant.** "`σ ≥ c ν` forces `harmG harmData 2 > 0` on every machine at
its Hopf point on the threshold with `D̂ > 0`, `D₀ > 0`, `Q = 0`" holds iff `cStar ≤ c`. -/
@[tmio M, powerlib_domain] theorem harmG_two_pos_iff_cStar (c : ℝ) :
    (∀ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) → c * m.ν ≤ m.sigma → 0 < harmG m.harmData 2) ↔ cStar ≤ c := by
  constructor
  · intro h
    by_contra hc; push Not at hc
    obtain ⟨ρ, ⟨m, hm, hG, hρ⟩, hcρ⟩ := exists_lt_of_lt_csSup ⟨_, c1_mem⟩ hc
    have hν := hm.2.2.2.2.2.2.1
    rw [← hρ, lt_div_iff₀ hν] at hcρ
    have := h m hm hcρ.le
    linarith
  · intro hc m hm hcm
    obtain ⟨hH, hT, ha, hq, hd, hω, hν, hD0, hβ, hγ, hσ, hD, hthr', hQ⟩ := hm
    exact m.harmG_two_pos_cStar hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ (by nlinarith)

/-- **Below `cStar` the sign fails.** For every `c < cStar` there is a machine at its Hopf point on
the threshold with `D̂ > 0`, `D₀ > 0`, `Q = 0` and `c ν < σ < cStar ν` with
`harmG harmData 2 < 0`. -/
@[tmio M, powerlib_domain] theorem exists_harmG_two_neg_below (c : ℝ) (hc : c < cStar) :
    ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ c * m.ν < m.sigma ∧ m.sigma < cStar * m.ν ∧
      harmG m.harmData 2 < 0 := by
  have hc' : max c (8219 / 7734) < cStar := max_lt hc cStar_bounds.1
  obtain ⟨ρ, hmem, hρ⟩ := exists_lt_of_lt_csSup ⟨_, c1_mem⟩ hc'
  have hρle : ρ ≤ cStar := le_csSup fail_bdd hmem
  have hρlt : ρ < cStar := lt_of_le_of_ne hρle fun h => cStar_not_mem (h ▸ hmem)
  have hm1 := le_max_left c (8219 / 7734)
  have hm2 := le_max_right c (8219 / 7734)
  have h53 : 53 / 50 ≤ ρ := by linarith
  obtain ⟨ν, s, u, hν, hs, hu, hsu, hsρ, hp, hd1⟩ := fail_p8_of_mem ρ h53 hmem
  obtain ⟨m, hm, hσ, hνm, hG⟩ := exists_neg_of_p8 ν s u hν hs hu hsu hp hd1
  refine ⟨m, hm, ?_, ?_, hG⟩
  · rw [hσ, hνm, hsρ]; exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hm1 hρ) hν
  · rw [hσ, hνm, hsρ]; exact mul_lt_mul_of_pos_right hρlt hν

set_option maxHeartbeats 1000000 in
/-- **`harmG harmData 2 > 0` for `σ ≥ 6321/5948 ν`** (`D₀ > 0`, on the threshold with `Q = 0`). -/
@[tmio M, powerlib_domain] theorem harmG_two_pos_sharp (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : 0 < m.D0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0) (hc : 6321 / 5948 * m.ν ≤ m.sigma) :
    0 < harmG m.harmData 2 :=
  m.harmG_two_pos_cStar hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ
    (by nlinarith [cStar_bounds.2])

/-- **The threshold orbit on `Q = 0` is stable for `D₀ > 0`, `σ ≥ 6321/5948 ν`.** At the Hopf
point, on the threshold `hthr'` with `D̂ > 0` and `Q = 0`: `Δ₃ > 0` along `y₃ = m.y3`
(`harmG_two_pos_sharp`, `delta3_harmonic`), and for all small `ε > 0` the `π/ν`-periodic forced
orbit of size `O(ε)` is locally exponentially stable (`orbit_at_threshold_third`). -/
@[tmio M, powerlib_domain] theorem orbit_at_threshold_third_sharp (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : 0 < m.D0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0)
    (hc : 6321 / 5948 * m.ν ≤ m.sigma) :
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
          ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖
 := by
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
      (m.harmG_two_pos_sharp hH hT ha hq hd hω hν hD0 hβ hγ hσ hD hthr' hQ hc)
  exact ⟨hpos, c, hc', hstab hpos⟩

/-- **A failing machine at `σ = 8219/7734 ν`**: all hypotheses of `orbit_at_threshold_third`,
`D₀ > 0`, and `harmG harmData 2 < 0` (`p₈ < 0 < d₁` at `(773400000, 821900000, −782194011)`). -/
@[tmio M, powerlib_domain] theorem exists_harmG_two_neg_near :
    ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ m.sigma = 8219 / 7734 * m.ν ∧ harmG m.harmData 2 < 0 := by
  obtain ⟨m, hm, hσ, hνm, hG⟩ := exists_neg_of_p8 773400000 821900000 (-782194011)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) p8_low d1_low
  exact ⟨m, hm, by rw [hσ, hνm]; norm_num, hG⟩

/-- **The doubly degenerate set lies in `σ < cStar ν`.** A machine at its Hopf point on the
threshold with `D̂ > 0`, `D₀ > 0`, `Q = 0` and `harmG harmData 2 = 0` has `σ < cStar ν`. -/
@[tmio M, powerlib_domain] theorem doubly_degenerate_lt_cStar (hH : 0 < m.H) (hT : 0 < m.Td0)
    (ha : 0 < m.Xd' + m.Xe) (hq : 0 < m.Xq + m.Xe) (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀)
    (hν : 0 < m.ν) (hD0 : 0 < m.D0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) (hD : 0 < m.Dh)
    (hthr' : (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
        ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
          (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
          4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
      36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2)
    (hQ : m.thresholdQuad = 0)
    (h0 : harmG m.harmData 2 = 0) : m.sigma < cStar * m.ν := by
  have hmem : m.sigma / m.ν ∈
      {ρ : ℝ | ∃ m : Loaded, (0 < m.H ∧ 0 < m.Td0 ∧ 0 < m.Xd' + m.Xe ∧ 0 < m.Xq + m.Xe ∧
      0 < m.Xd + m.Xe ∧ 0 < m.ω₀ ∧ 0 < m.ν ∧ 0 < m.D0 ∧
      m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau) ∧
      m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2 ∧
      0 < m.sigma ∧ 0 < m.Dh ∧
      (m.Vh / m.Td0) ^ 2 * m.ω₀ ^ 2 * (m.K2 / (2 * m.H)) ^ 2 *
          ((m.ω₀ * (m.K1δ / (2 * m.H)) - 3 * (Real.cos m.δ0 / Real.sin m.δ0) *
            (1 / m.tau ^ 2 - m.sigma / m.tau - m.ν ^ 2)) ^ 2 +
            4 * m.ν ^ 2 * (m.D0 / (2 * m.H)) ^ 2 * (Real.cos m.δ0 / Real.sin m.δ0) ^ 2) =
        36 * m.ν ^ 6 * (4 * m.ν ^ 2 + m.sigma ^ 2) * (m.Dh / (2 * m.H)) ^ 2 ∧
      m.thresholdQuad = 0) ∧ harmG m.harmData 2 ≤ 0 ∧ m.sigma / m.ν = ρ} :=
    ⟨m, ⟨hH, hT, ha, hq, hd, hω, hν, hD0, hβ, hγ, hσ, hD, hthr', hQ⟩, h0.le, rfl⟩
  have h1 := le_csSup fail_bdd hmem
  have h2 : m.sigma / m.ν < cStar := lt_of_le_of_ne h1 fun h => cStar_not_mem (h ▸ hmem)
  rwa [div_lt_iff₀ hν] at h2

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
