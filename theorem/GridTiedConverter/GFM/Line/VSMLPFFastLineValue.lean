import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineFactor

/-! # The VSM with a power filter on a dynamic line, part `FastLineValue`

Part `FastLineValue` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `sandwich_value` — Near `c e`, `c = −b₀/α`, the polynomial is `α s` up to `K₀ e²`.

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

/-- Near `c e`, `c = −b₀/α`, the polynomial is `α s` up to `K₀ e²`. -/
@[tmio T, powerlib_foundation] theorem sandwich_value {α b0 b1 b2 g0 g1 g2 g3 e s : ℝ}
    (hα : 0 < α) (he : 0 < e) (he1 : e ≤ 1) (hs : |s| ≤ e) :
    |(α * (-b0 / α * e + s) + e * (b0 + b1 * (-b0 / α * e + s) + b2 * (-b0 / α * e + s) ^ 2) +
        e ^ 2 * (g0 + g1 * (-b0 / α * e + s) + g2 * (-b0 / α * e + s) ^ 2 +
          g3 * (-b0 / α * e + s) ^ 3)) - α * s| ≤
      ((|b1| + |b2| * (|-b0 / α| + 1)) * (|-b0 / α| + 1) + (|g0| + |g1| * (|-b0 / α| + 1) +
        |g2| * (|-b0 / α| + 1) ^ 2 + |g3| * (|-b0 / α| + 1) ^ 3)) * e ^ 2 := by
  set c := -b0 / α with hc
  set T0 := |c| + 1 with hT0
  set t := c * e + s with ht
  have hαc : α * c = -b0 := by rw [hc]; field_simp
  have hid : α * t + e * (b0 + b1 * t + b2 * t ^ 2) +
      e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3) - α * s =
      e * (b1 * t + b2 * t ^ 2) + e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3) := by
    rw [ht]; linear_combination e * hαc
  rw [hid]
  have hT0p : 1 ≤ T0 := by rw [hT0]; linarith [abs_nonneg c]
  have htb : |t| ≤ T0 * e := by
    rw [ht]
    calc |c * e + s| ≤ |c * e| + |s| := abs_add_le _ _
      _ = |c| * e + |s| := by rw [abs_mul, abs_of_pos he]
      _ ≤ |c| * e + e := by linarith
      _ = T0 * e := by rw [hT0]; ring
  have htT : |t| ≤ T0 := htb.trans (by nlinarith)
  have hq1 : |b1 * t + b2 * t ^ 2| ≤ (|b1| + |b2| * T0) * T0 * e := by
    have k : |b2| * |t| * |t| ≤ |b2| * T0 * |t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT (abs_nonneg _)) (abs_nonneg _)
    have k2 : (|b1| + |b2| * T0) * |t| ≤ (|b1| + |b2| * T0) * (T0 * e) :=
      mul_le_mul_of_nonneg_left htb (by positivity)
    calc |b1 * t + b2 * t ^ 2| ≤ |b1 * t| + |b2 * t ^ 2| := abs_add_le _ _
      _ = |b1| * |t| + |b2| * |t| * |t| := by rw [abs_mul, abs_mul, abs_pow, sq]; ring
      _ ≤ (|b1| + |b2| * T0) * (T0 * e) := by nlinarith
      _ = (|b1| + |b2| * T0) * T0 * e := by ring
  have hq2 : |g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3| ≤
      |g0| + |g1| * T0 + |g2| * T0 ^ 2 + |g3| * T0 ^ 3 := by
    have a1 : |g1 * t| ≤ |g1| * T0 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left htT (abs_nonneg _)
    have a2 : |g2 * t ^ 2| ≤ |g2| * T0 ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) htT 2) (abs_nonneg _)
    have a3 : |g3 * t ^ 3| ≤ |g3| * T0 ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) htT 3) (abs_nonneg _)
    have b1' := abs_add_le (g0 + g1 * t + g2 * t ^ 2) (g3 * t ^ 3)
    have b2' := abs_add_le (g0 + g1 * t) (g2 * t ^ 2)
    have b3' := abs_add_le g0 (g1 * t)
    linarith
  have he2 : 0 < e ^ 2 := by positivity
  calc |e * (b1 * t + b2 * t ^ 2) + e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)|
      ≤ |e * (b1 * t + b2 * t ^ 2)| + |e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)| :=
        abs_add_le _ _
    _ = e * |b1 * t + b2 * t ^ 2| + e ^ 2 * |g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3| := by
        rw [abs_mul, abs_mul, abs_of_pos he, abs_of_pos he2]
    _ ≤ e * ((|b1| + |b2| * T0) * T0 * e) +
        e ^ 2 * (|g0| + |g1| * T0 + |g2| * T0 ^ 2 + |g3| * T0 ^ 3) := by
        gcongr
    _ = ((|b1| + |b2| * T0) * T0 + (|g0| + |g1| * T0 + |g2| * T0 ^ 2 + |g3| * T0 ^ 3)) *
        e ^ 2 := by ring

end FastLine

end VSM

end powerlib.GFM.Line
