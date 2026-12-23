import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoRoots05

/-! # The loaded one-axis machine: the remainder of `G̃` at the roots of `Q`

The sign of `G̃` on the curve `Q = a x² + b′ x t + c′ t² + q = 0` is the sign of the remainder
`L(x) = q₁ t x + q₀` of the pseudo-division `a³ G̃ = A · Q + C L` (`HarmTwoLocus.division`).
For the two roots `x`, `x′` of `Q`, `a (L(x) + L(x′)) = Msum = −q₁ b′ t² + 2 a q₀ = 4608 · mSum`
and `a L(x) L(x′) = Mprod = q₁² t² (c′ t² + q) − q₁ q₀ b′ t² + a q₀²
= 5308416 s⁵ ν⁴ (41 s² + 324 ν²)³ · P*`, with `P* = pStar` and `mSum` the polynomials of
`OneAxisFieldLoadedHarmonicTwoSign`, written in `s = σ`, `u = −e − s` and `T = t²`. The `Mprod`
identity is split: `P*` collected by powers of `T` (`pStarPart0_T`, …), the products
`mP…` of the `T`-coefficients of `q₁` and `q₀` at `e = −s − u` (`imP…`), and one `ring` identity
per power of `T` (`iProdT…`).
This file completes the identities (`mProd_eq`, `mSum_eq`, `discQ_eq`) and concludes with the
positivity certificates `pStar_pos`, `mSum_pos`: `L(x) > 0` at every root `x` of `Q`
(`remainder_pos`), on `s > 0`, `ν > 0`, `e < −s`.

Scope.
* Polynomial identities and inequalities in `s, u, ν, t, x`; `u > 0` is `e < −s`, i.e.
  `D₀ < 0` at the Hopf point. The machine statement:
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoStable.lean`.

Source: `HarmTwoSign.pStar`, `HarmTwoSign.mSum`, `HarmTwoSign.discQ`, `HarmTwoSign.pStar_pos`,
`HarmTwoSign.mSum_pos` (`OneAxisFieldLoadedHarmonicTwoSign`); `HarmTwoLocus.division`,
`HarmTwoLocus.remQ1`, `HarmTwoLocus.remQ0` (`OneAxisFieldLoadedHarmonicTwoDivision`).

Results.
* `HarmTwoSign.iProdT6` … `iProdT8` — the last `T`-coefficients of `Mprod`.
* `HarmTwoSign.mProd_eq`, `HarmTwoSign.mSum_eq`, `HarmTwoSign.discQ_eq` — `Mprod`, `Msum` and the
  discriminant of `Q` through `q₁`, `q₀` (`remQ1`, `remQ0`) at `e = −s − u`.
* `HarmTwoSign.remainder_pos` — `q₁ t x + q₀ > 0` at every root `x` of `Q`, for `s, u, ν > 0`.

Corrections.
None: an extension (the sign of `harmG harmData 2` on the threshold).

Family and connection conclusions.
None: polynomial identities; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoSign

open HarmTwoLocus
open Loaded (machineQuad quadXX quadXT quadTT quadOne)

set_option maxRecDepth 100000 in
/-- The coefficient of `T^6` in `Mprod = q₁² T (c′ T + q) − q₁ q₀ b′ T + a q₀²` is
`5308416 s⁵ ν⁴ (41 s² + 324 ν²)³` times that of `P*`. -/
@[tmio M, powerlib_domain] theorem iProdT6 (s u ν : ℝ) :
    5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * (pStarPart0T6 s u ν + pStarRest0T6 s
        u ν + pStarRest1T6 s u ν + pStarRest2T6 s u ν) = quadTT (-s - u) s ν * (2 * mP11i1j3 s u ν +
        mP11i2j2 s u ν) + quadOne s ν * (2 * mP11i2j3 s u ν) - (quadXT (-s - u) s ν * (mP10i1j4 s u
        ν + mP10i2j3 s u ν + mP10i3j2 s u ν)) + quadXX s ν * (2 * mP00i2j4 s u ν + mP00i3j3 s u ν)
        := by
  simp only [mP00i2j4, mP00i3j3, mP10i1j4, mP10i2j3, mP10i3j2, mP11i1j3, mP11i2j2, mP11i2j3,
      pStarPart0T6, pStarRest0T6, pStarRest1T6, pStarRest2T6, quadTT, quadOne, quadXT, quadXX]; ring

set_option maxRecDepth 100000 in
/-- The coefficient of `T^7` in `Mprod = q₁² T (c′ T + q) − q₁ q₀ b′ T + a q₀²` is
`5308416 s⁵ ν⁴ (41 s² + 324 ν²)³` times that of `P*`. -/
@[tmio M, powerlib_domain] theorem iProdT7 (s u ν : ℝ) :
    5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * (pStarPart0T7 s u ν + pStarPart1T7 s
        u ν + pStarRest0T7 s u ν + pStarRest1T7 s u ν + pStarRest2T7 s u ν) = quadTT (-s - u) s ν *
        (2 * mP11i2j3 s u ν) + quadOne s ν * (mP11i3j3 s u ν) - (quadXT (-s - u) s ν * (mP10i2j4 s u
        ν + mP10i3j3 s u ν)) + quadXX s ν * (2 * mP00i3j4 s u ν) := by
  simp only [mP00i3j4, mP10i2j4, mP10i3j3, mP11i2j3, mP11i3j3, pStarPart0T7, pStarPart1T7,
      pStarRest0T7, pStarRest1T7, pStarRest2T7, quadTT, quadOne, quadXT, quadXX]; ring

set_option maxRecDepth 100000 in
/-- The coefficient of `T^8` in `Mprod = q₁² T (c′ T + q) − q₁ q₀ b′ T + a q₀²` is
`5308416 s⁵ ν⁴ (41 s² + 324 ν²)³` times that of `P*`. -/
@[tmio M, powerlib_domain] theorem iProdT8 (s u ν : ℝ) :
    5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * (pStarPart0T8 s u ν + pStarPart1T8 s
        u ν + pStarRest0T8 s u ν + pStarRest1T8 s u ν + pStarRest2T8 s u ν) = quadTT (-s - u) s ν *
        (mP11i3j3 s u ν) - (quadXT (-s - u) s ν * (mP10i3j4 s u ν)) + quadXX s ν * (mP00i4j4 s u ν)
        := by
  simp only [mP00i4j4, mP10i3j4, mP11i3j3, pStarPart0T8, pStarPart1T8, pStarRest0T8, pStarRest1T8,
      pStarRest2T8, quadTT, quadXT, quadXX]; ring

/-- **`Mprod` through the remainder.** With `e = −s − u`, `a = quadXX`, `b′ = quadXT`,
`c′ = quadTT`, `q = quadOne` and the remainder `q₁ t x + q₀` (`remQ1`, `remQ0`):
`q₁² t² (c′ t² + q) − q₁ q₀ b′ t² + a q₀² = 5308416 s⁵ ν⁴ (41 s² + 324 ν²)³ P*(s, u, ν, t²)`. -/
@[tmio M, powerlib_domain] theorem mProd_eq (s u ν t : ℝ) :
    5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * pStar s u ν (t ^ 2) =
      remQ1 (-s - u) s ν t ^ 2 * t ^ 2 * (quadTT (-s - u) s ν * t ^ 2 + quadOne s ν) -
        remQ1 (-s - u) s ν t * remQ0 (-s - u) s ν t * quadXT (-s - u) s ν * t ^ 2 +
        quadXX s ν * remQ0 (-s - u) s ν t ^ 2 := by
  have h0 := iProdT0 s u ν
  have h1 := iProdT1 s u ν
  have h2 := iProdT2 s u ν
  have h3 := iProdT3 s u ν
  have h4 := iProdT4 s u ν
  have h5 := iProdT5 s u ν
  have h6 := iProdT6 s u ν
  have h7 := iProdT7 s u ν
  have h8 := iProdT8 s u ν
  simp only [imP00i0j0, imP00i0j1, imP00i0j2, imP00i0j3, imP00i0j4, imP00i1j1, imP00i1j2, imP00i1j3,
      imP00i1j4, imP00i2j2, imP00i2j3, imP00i2j4, imP00i3j3, imP00i3j4, imP00i4j4, imP10i0j0,
      imP10i0j1, imP10i0j2, imP10i0j3, imP10i0j4, imP10i1j0, imP10i1j1, imP10i1j2, imP10i1j3,
      imP10i1j4, imP10i2j0, imP10i2j1, imP10i2j2, imP10i2j3, imP10i2j4, imP10i3j0, imP10i3j1,
      imP10i3j2, imP10i3j3, imP10i3j4, imP11i0j0, imP11i0j1, imP11i0j2, imP11i0j3, imP11i1j1,
      imP11i1j2, imP11i1j3, imP11i2j2, imP11i2j3, imP11i3j3] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp only [pStar, pStarPart0_T, pStarPart1_T, pStarPart2_T, pStarPart3_T, pStarPart4_T,
      pStarRest0_T, pStarRest1_T, pStarRest2_T, remQ1, remQ0]
  linear_combination h0 + (t ^ 2) ^ 1 * h1 + (t ^ 2) ^ 2 * h2 + (t ^ 2) ^ 3 * h3 + (t ^ 2) ^ 4 * h4
      + (t ^ 2) ^ 5 * h5 + (t ^ 2) ^ 6 * h6 + (t ^ 2) ^ 7 * h7 + (t ^ 2) ^ 8 * h8

set_option maxRecDepth 100000 in
/-- **`Msum` through the remainder**: `−q₁ b′ t² + 2 a q₀ = 4608 mSum(s, u, ν, t²)` at
`e = −s − u`. -/
@[tmio M, powerlib_domain] theorem mSum_eq (s u ν t : ℝ) :
    4608 * mSum s u ν (t ^ 2) = -(remQ1 (-s - u) s ν t * quadXT (-s - u) s ν * t ^ 2) +
      2 * quadXX s ν * remQ0 (-s - u) s ν t := by
  simp only [mSum, remQ1, remQ0, rq1t0, rq1t2, rq1t4, rq1t6, rq0t0, rq0t2, rq0t4, rq0t6, rq0t8,
      quadXT, quadXX]
  ring

/-- **The discriminant of `Q` in `x`**: `(b′ t)² − 4 a (c′ t² + q) = discQ(s, u, ν, t²)` at
`e = −s − u`. -/
@[tmio M, powerlib_domain] theorem discQ_eq (s u ν t : ℝ) :
    discQ s u ν (t ^ 2) = (quadXT (-s - u) s ν * t) ^ 2 -
      4 * quadXX s ν * (quadTT (-s - u) s ν * t ^ 2 + quadOne s ν) := by
  simp only [discQ, quadXT, quadXX, quadTT, quadOne]
  ring

/-- **The remainder is positive at the roots of `Q`.** For `s, u, ν > 0` (`e = −s − u < −s`) and
`Q(e, s, ν, x, t) = 0`: `q₁ t x + q₀ > 0`. With `x′ = −b′ t/a − x` the other root,
`a (L(x) + L(x′)) = 4608 mSum > 0` (`mSum_pos`; `discQ = (2 a x + b′ t)² ≥ 0` on `Q = 0`) and
`a L(x) L(x′) = 5308416 s⁵ ν⁴ (41 s² + 324 ν²)³ P* > 0` (`pStar_pos`), so `L(x) > 0`. -/
@[tmio M, powerlib_domain] theorem remainder_pos (s u ν t x : ℝ) (hs : 0 < s) (hu : 0 < u)
    (hν : 0 < ν) (hQ : machineQuad (-s - u) s ν x t = 0) :
    0 < remQ1 (-s - u) s ν t * t * x + remQ0 (-s - u) s ν t := by
  have hQ' : quadXX s ν * x ^ 2 + quadXT (-s - u) s ν * x * t + quadTT (-s - u) s ν * t ^ 2 +
      quadOne s ν = 0 := by
    rw [← hQ]; simp only [machineQuad, quadXX, quadXT, quadTT, quadOne]; ring
  have ha : 0 < quadXX s ν := by simp only [quadXX]; positivity
  have hP := pStar_pos s u ν (t ^ 2) hs hu hν (sq_nonneg t)
  have hM := mSum_pos s u ν (t ^ 2) hs hu hν (sq_nonneg t) (by
    rw [discQ_eq, show (quadXT (-s - u) s ν * t) ^ 2 - 4 * quadXX s ν *
        (quadTT (-s - u) s ν * t ^ 2 + quadOne s ν) =
        (2 * quadXX s ν * x + quadXT (-s - u) s ν * t) ^ 2 by
      linear_combination (-4 * quadXX s ν) * hQ']
    positivity)
  have hK : 0 < 5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 := by positivity
  have hPr := mProd_eq s u ν t
  have hS := mSum_eq s u ν t
  generalize remQ1 (-s - u) s ν t = q1 at hPr hS ⊢
  generalize remQ0 (-s - u) s ν t = q0 at hPr hS ⊢
  generalize quadXX s ν = a at hPr hS hQ' ha
  generalize quadXT (-s - u) s ν = b at hPr hS hQ'
  generalize quadTT (-s - u) s ν = c at hPr hQ'
  generalize quadOne s ν = q at hPr hQ'
  -- `L'' = a L(x′)` with `x′ = −b t/a − x`
  have hsum : a * (q1 * t * x + q0) + (q1 * t * (-(b * t) - a * x) + a * q0) =
      4608 * mSum s u ν (t ^ 2) := by
    rw [hS]; ring
  have hprod : (q1 * t * x + q0) * (q1 * t * (-(b * t) - a * x) + a * q0) =
      5308416 * s ^ 5 * ν ^ 4 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 3 * pStar s u ν (t ^ 2) := by
    rw [hPr]; linear_combination (-(q1 ^ 2 * t ^ 2)) * hQ'
  have h1 : 0 < a * (q1 * t * x + q0) + (q1 * t * (-(b * t) - a * x) + a * q0) := by
    rw [hsum]; exact mul_pos (by norm_num) hM
  have h2 : 0 < (q1 * t * x + q0) * (q1 * t * (-(b * t) - a * x) + a * q0) := by
    rw [hprod]; exact mul_pos hK hP
  by_contra hL
  have hL' := not_lt.1 hL
  have h3 : 0 < q1 * t * (-(b * t) - a * x) + a * q0 := by nlinarith
  nlinarith

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoSign
