import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThreeCertPi03

/-! # The loaded one-axis machine: `κ₃` on the doubly degenerate set, the sign of `N`

The numerator `N = nK3(e, s, ν, t, x)` of `κ₃` (`OneAxisFieldLoadedKappaThreeReduce`) is positive
at every root `x` of the threshold quadratic `Q = machineQuad e s ν x t` in the region
`e < 0 < e + s`, `s < 11/10 ν` (`D₀ > 0`, `σ < 11/10 ν`), for every `t`:
* at a root, `z = 2a x + b t` satisfies `z² = (b² − 4ac) t² − 4aq` (`Loaded.machineQuad_sign`),
  so `b² − 4ac > 0`, which excludes the triangle `2 s + 5 e ≤ 0` (`KappaThree.cert_d1`);
* on the remaining triangle `A > 0` (`KappaThree.apK3_pos`) and `Π′ > 0`
  (`KappaThree.piK3_pos`, from the certificates `cert_pi0` … `cert_pi10` of `(1 + t²)² Π′`);
* `2a(n₀ − t x n₁) = A − t n₁ z` (`KappaThree.apK3_eq`) and
  `A² − (t n₁ z)² = 16 s⁵ (41 s² + 324 ν²)⁴ Π′ > 0` (`KappaThree.pi_eq`), so `n₀ − t x n₁ > 0`;
* `quadXX³ N = F₊ (n₀ − t x n₁)` at the root (`KappaThree.reduce`) with `F₊ > 0`.
This is `KappaThree.nK3_pos`. The condition `harmG harmData 2 = 0` of the doubly degenerate set is
not used: the statement holds on the whole three-dimensional set `{Q = 0}` of the region.

Scope.
* A polynomial inequality on `{Q = 0}` for `e < 0 < e + s`, `s < 11/10 ν`, `ν > 0`, any `t`.
  The bound `11/10` is the one of `HarmTwoLocus.gTil_pos_region`
  (`OneAxisFieldLoadedHarmonicTwoRegion`), which puts the doubly degenerate set into
  `σ < 11/10 ν`; the sign of `N` beyond the region (numerically positive at both roots of `Q`
  up to `σ ≈ 14.5 ν`) is not claimed.

Source: `KappaThree.reduce`, `KappaThree.apK3_eq` (`OneAxisFieldLoadedKappaThreeReduce`),
`KappaThree.pi_eq` (`OneAxisFieldLoadedKappaThreePi`), `KappaThree.cert_d1`,
`KappaThree.apK3_pos` (`OneAxisFieldLoadedKappaThreeCertA`), `KappaThree.cert_pi0` …
`KappaThree.cert_pi10` (`OneAxisFieldLoadedKappaThreeCertPi01`, `…CertPi02`, `…CertPi03`),
`Loaded.machineQuad_sign` (`OneAxisFieldLoaded`).

Results.
* `KappaThree.piK3_pos` — `Π′ > 0` for `e < 0`, `10 s < 11 ν`, `2 s + 5 e > 0`, every `t`.
* `KappaThree.nK3_pos` — `N > 0` on `Q = 0` for `e < 0 < e + s`, `s < 11/10 ν`.

Corrections.
None: an extension (the sign of `κ₃` on the doubly degenerate set).

Family and connection conclusions.
None: a polynomial inequality; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

namespace KappaThree

open powerlib.Dynamics.SparsePolyCertificate
open Loaded (machineQuad quadXX quadXT quadTT quadOne)

/-- **`Π′ > 0` on the triangle `T₂`.** For `e < 0`, `10 s < 11 ν`, `2 s + 5 e > 0` and every `t`:
`piK3 e s ν t > 0` (`(1 + t²)² Π′ = Σₘ t²ᵐ Xₘ` with `X₀ > 0`, `Xₘ ≥ 0`: `cert_pi0` …
`cert_pi10`). -/
@[tmio M, powerlib_domain] theorem piK3_pos (e s ν t : ℝ) (he : e < 0) (hr : 10 * s < 11 * ν)
    (hg : 0 < 2 * s + 5 * e) : 0 < piK3 e s ν t := by
  have h0 := cert_pi0 ν s e he hr hg
  have h1 := cert_pi1 ν s e he.le hr.le hg.le
  have h2 := cert_pi2 ν s e he.le hr.le hg.le
  have h3 := cert_pi3 ν s e he.le hr.le hg.le
  have h4 := cert_pi4 ν s e he.le hr.le hg.le
  have h5 := cert_pi5 ν s e he.le hr.le hg.le
  have h6 := cert_pi6 ν s e he.le hr.le hg.le
  have h7 := cert_pi7 ν s e he.le hr.le hg.le
  have h8 := cert_pi8 ν s e he.le hr.le hg.le
  have h9 := cert_pi9 ν s e he.le hr.le hg.le
  have h10 := cert_pi10 ν s e he.le hr.le hg.le
  have q1 := mul_nonneg (pow_nonneg (sq_nonneg t) 1) h1
  have q2 := mul_nonneg (pow_nonneg (sq_nonneg t) 2) h2
  have q3 := mul_nonneg (pow_nonneg (sq_nonneg t) 3) h3
  have q4 := mul_nonneg (pow_nonneg (sq_nonneg t) 4) h4
  have q5 := mul_nonneg (pow_nonneg (sq_nonneg t) 5) h5
  have q6 := mul_nonneg (pow_nonneg (sq_nonneg t) 6) h6
  have q7 := mul_nonneg (pow_nonneg (sq_nonneg t) 7) h7
  have q8 := mul_nonneg (pow_nonneg (sq_nonneg t) 8) h8
  have q9 := mul_nonneg (pow_nonneg (sq_nonneg t) 9) h9
  have q10 := mul_nonneg (pow_nonneg (sq_nonneg t) 10) h10
  have key : (1 + t ^ 2) ^ 2 * piK3 e s ν t =
      (eval [ν, s, e] piT0) + (t ^ 2) ^ 1 * (eval [ν, s, e] piT1 + 2 * eval [ν, s, e] piT0) + (t ^
      2) ^ 2 * (eval [ν, s, e] piT2 + 2 * eval [ν, s, e] piT1 + eval [ν, s, e] piT0) + (t ^ 2) ^ 3 *
      (eval [ν, s, e] piT3 + 2 * eval [ν, s, e] piT2 + eval [ν, s, e] piT1) + (t ^ 2) ^ 4 * (eval
      [ν, s, e] piT4 + 2 * eval [ν, s, e] piT3 + eval [ν, s, e] piT2) + (t ^ 2) ^ 5 * (eval [ν, s,
      e] piT5 + 2 * eval [ν, s, e] piT4 + eval [ν, s, e] piT3) + (t ^ 2) ^ 6 * (eval [ν, s, e]
      piT6 + 2 * eval [ν, s, e] piT5 + eval [ν, s, e] piT4) + (t ^ 2) ^ 7 * (eval [ν, s, e] piT7 +
      2 * eval [ν, s, e] piT6 + eval [ν, s, e] piT5) + (t ^ 2) ^ 8 * (eval [ν, s, e] piT8 + 2 * eval
      [ν, s, e] piT7 + eval [ν, s, e] piT6) + (t ^ 2) ^ 9 * (2 * eval [ν, s, e] piT8 + eval [ν, s,
      e] piT7) + (t ^ 2) ^ 10 * (eval [ν, s, e] piT8) := by
    simp only [piK3]; ring
  have hpos : 0 < (1 + t ^ 2) ^ 2 * piK3 e s ν t := by
    rw [key]; linarith [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **`N > 0` at the roots of the threshold quadratic.** For `ν > 0`, `e < 0 < e + s`,
`s < 11/10 ν` and `machineQuad e s ν x t = 0`: `nK3 e s ν t x > 0`. -/
@[tmio M, powerlib_domain] theorem nK3_pos (e s ν t x : ℝ) (hν : 0 < ν) (he : e < 0)
    (hes : 0 < e + s) (hc : s < 11 / 10 * ν) (hQ : machineQuad e s ν x t = 0) :
    0 < nK3 e s ν t x := by
  have hs : 0 < s := by linarith
  obtain ⟨ha, hq, -, -, -, hQ0, -⟩ := Loaded.machineQuad_sign (e := e) hs hν.ne' x t
  have hz := hQ0.1 hQ
  have hr : 10 * s < 11 * ν := by linarith
  have hd1 : 0 < quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν := by
    by_contra hneg
    push Not at hneg
    have h1 : (quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg t)
    have h2 : 0 < 4 * quadXX s ν * quadOne s ν := by positivity
    nlinarith [sq_nonneg (2 * quadXX s ν * x + quadXT e s ν * t)]
  have hg : 0 < 2 * s + 5 * e := by
    by_contra hneg
    push Not at hneg
    have := cert_d1 ν s e hr.le (by linarith) (by linarith)
    linarith
  have hA := apK3_pos e s ν t he hr hg
  have hP := piK3_pos e s ν t he hr hg
  have hPi := pi_eq e s ν t
  have hAe := apK3_eq e s ν t
  have hred := reduce e s ν t x
  rw [hQ, mul_zero, zero_add] at hred
  have hS : 0 < 16 * s ^ 5 * (41 * s ^ 2 + 324 * ν ^ 2) ^ 4 * piK3 e s ν t := by positivity
  have hw : 0 < apK3 e s ν t ^ 2 -
      (t * n1K3 e s ν t * (2 * quadXX s ν * x + quadXT e s ν * t)) ^ 2 := by
    have : (t * n1K3 e s ν t * (2 * quadXX s ν * x + quadXT e s ν * t)) ^ 2 =
        t ^ 2 * n1K3 e s ν t ^ 2 *
          ((quadXT e s ν ^ 2 - 4 * quadXX s ν * quadTT e s ν) * t ^ 2 -
            4 * quadXX s ν * quadOne s ν) := by rw [← hz]; ring
    rw [this, ← hPi]; exact hS
  have hlt : t * n1K3 e s ν t * (2 * quadXX s ν * x + quadXT e s ν * t) < apK3 e s ν t := by
    nlinarith [hw, hA]
  have hy : 0 < 2 * quadXX s ν * (n0K3 e s ν t - t * x * n1K3 e s ν t) := by
    have : 2 * quadXX s ν * (n0K3 e s ν t - t * x * n1K3 e s ν t) = apK3 e s ν t -
        t * n1K3 e s ν t * (2 * quadXX s ν * x + quadXT e s ν * t) := by rw [hAe]; ring
    rw [this]; linarith
  have hy' : 0 < n0K3 e s ν t - t * x * n1K3 e s ν t := pos_of_mul_pos_right hy (by positivity)
  have hF : 0 < fPlus e s ν := by
    have h1 : 0 < s + e := by linarith
    rw [fPlus]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h1) hs)
      (by positivity)) (by positivity)) (by positivity)) (by positivity)
  have hN : 0 < quadXX s ν ^ 3 * nK3 e s ν t x := by rw [hred]; exact mul_pos hF hy'
  exact pos_of_mul_pos_right hN (by positivity)

end KappaThree

end powerlib.Synchronous.OneAxisFieldPumped
