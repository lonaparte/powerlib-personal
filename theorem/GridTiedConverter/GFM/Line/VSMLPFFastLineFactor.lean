import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineIncrement

/-! # The VSM with a power filter on a dynamic line, part `FastLineFactor`

Part `FastLineFactor` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `sandwich_factor` — The increment factor is at least `α/2` on `[−1, ∞)` for small `e`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSM
open Filter Topology Asymptotics

namespace FastLine

/-- The increment factor is at least `α/2` on `[−1, ∞)` for small `e`. -/
@[tmio T, powerlib_foundation] theorem sandwich_factor {α b1 b2 g1 g2 g3 e s t : ℝ}
    (hb2 : 0 < b2) (hg3 : 0 ≤ g3)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hA : e * (|b1| + |g1| + 2 * b2 + 2 * |g2|) ≤ α / 2)
    (hB : e * |g2| ≤ b2) (hs : -1 ≤ s) (ht : -1 ≤ t) :
    α / 2 ≤ α + e * (b1 + b2 * (s + t)) + e ^ 2 * (g1 + g2 * (s + t) +
      g3 * (s ^ 2 + s * t + t ^ 2)) := by
  have hq : 0 ≤ e ^ 2 * (g3 * (s ^ 2 + s * t + t ^ 2)) :=
    mul_nonneg (sq_nonneg e) (mul_nonneg hg3 (by nlinarith [sq_nonneg (s + t), sq_nonneg s]))
  have h1 : -(e * |b1|) ≤ e * b1 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le b1) he; linarith
  have hee : e ^ 2 ≤ e := by nlinarith
  have h2 : -(e * |g1|) ≤ e ^ 2 * g1 := by
    have a := mul_le_mul_of_nonneg_left (neg_abs_le g1) (sq_nonneg e)
    have b := mul_le_mul_of_nonneg_right hee (abs_nonneg g1)
    linarith
  have h3 : -(2 * (e * b2)) - 2 * (e * |g2|) ≤ e * (b2 * (s + t)) + e ^ 2 * (g2 * (s + t)) := by
    have hge : |e ^ 2 * (g2 * (s + t))| = e * (e * |g2|) * |s + t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]; ring
    have hlow := neg_abs_le (e ^ 2 * (g2 * (s + t)))
    rcases le_or_gt 0 (s + t) with hu | hu
    · rw [abs_of_nonneg hu] at hge
      have k1 : e * (e * |g2|) * (s + t) ≤ e * b2 * (s + t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB he) hu
      have k2 : 0 ≤ e * b2 := mul_nonneg he hb2.le
      have k3 : 0 ≤ e * |g2| := mul_nonneg he (abs_nonneg _)
      nlinarith
    · have hu2 : |s + t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have k1 : e * (e * |g2|) * |s + t| ≤ e * |g2| * 2 := by
        have : e * (e * |g2|) ≤ e * |g2| := by
          have := mul_le_mul_of_nonneg_right hee (abs_nonneg g2); nlinarith
        exact (mul_le_mul_of_nonneg_left hu2 (by positivity)).trans' (by
          have := mul_le_mul_of_nonneg_right this (abs_nonneg (s + t)); linarith)
      have k2 : -(2 * (e * b2)) ≤ e * (b2 * (s + t)) := by
        have h := mul_nonneg (mul_nonneg he hb2.le) (show (0 : ℝ) ≤ s + t + 2 by linarith)
        linarith
      linarith
  have hsum : e * (|b1| + |g1| + 2 * b2 + 2 * |g2|) =
      e * |b1| + e * |g1| + 2 * (e * b2) + 2 * (e * |g2|) := by ring
  nlinarith

end FastLine

end VSM

end powerlib.GFM.Line
