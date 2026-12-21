import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineValue

/-! # The VSM with a power filter on a dynamic line, part `FastLineQuadratic`

Part `FastLineQuadratic` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `quadratic_sandwich` — A polynomial `α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)`
  with `α, b₂ > 0`, `g₃ ≥ 0` changes sign on `[−1, ∞)` within `C e²` of `c e`, `c = −b₀/α`: for one
  `C > 0` and every small `e > 0` it is positive for `t ≥ c e + C e²` and negative for
  `−1 ≤ t ≤ c e − C e²`.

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

/-- A polynomial `α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)` with `α, b₂ > 0`,
`g₃ ≥ 0` changes sign on `[−1, ∞)` within `C e²` of `c e`, `c = −b₀/α`: for one `C > 0` and every
small `e > 0` it is positive for `t ≥ c e + C e²` and negative for `−1 ≤ t ≤ c e − C e²`. -/
@[tmio T, powerlib_foundation] theorem quadratic_sandwich {α b0 b1 b2 g0 g1 g2 g3 : ℝ}
    (hα : 0 < α) (hb2 : 0 < b2) (hg3 : 0 ≤ g3) :
    ∃ C e0 : ℝ, 0 < C ∧ 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < e0 →
      (∀ t : ℝ, -b0 / α * e + C * e ^ 2 ≤ t → 0 < α * t + e * (b0 + b1 * t + b2 * t ^ 2) +
        e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) ∧
      (∀ t : ℝ, -1 ≤ t → t ≤ -b0 / α * e - C * e ^ 2 → α * t + e * (b0 + b1 * t + b2 * t ^ 2) +
        e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3) < 0) := by
  set c := -b0 / α with hc
  set K0 := (|b1| + |b2| * (|c| + 1)) * (|c| + 1) + (|g0| + |g1| * (|c| + 1) +
    |g2| * (|c| + 1) ^ 2 + |g3| * (|c| + 1) ^ 3) with hK0
  have hK0n : 0 ≤ K0 := by positivity
  set C := 2 * K0 / α + 1 with hCdef
  have hCpos : 0 < C := by positivity
  set B := |b1| + |g1| + 2 * b2 + 2 * |g2| + 1 with hB
  refine ⟨C, min 1 (min (α / (2 * B)) (min (b2 / (|g2| + 1)) (1 / (C + |c| + 1)))), hCpos,
    by positivity, fun e he he0 => ?_⟩
  have he1 : e < 1 := lt_of_lt_of_le he0 (min_le_left _ _)
  have heA : e < α / (2 * B) :=
    lt_of_lt_of_le he0 ((min_le_right _ _).trans (min_le_left _ _))
  have heB : e < b2 / (|g2| + 1) :=
    lt_of_lt_of_le he0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heC : e < 1 / (C + |c| + 1) :=
    lt_of_lt_of_le he0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBpos : 0 < B := by positivity
  have kA : e * (|b1| + |g1| + 2 * b2 + 2 * |g2|) ≤ α / 2 := by
    have h := (lt_div_iff₀ (by positivity)).mp heA
    have h2 : e * (|b1| + |g1| + 2 * b2 + 2 * |g2|) ≤ e * B :=
      mul_le_mul_of_nonneg_left (by rw [hB]; linarith) he.le
    linarith
  have kB : e * |g2| ≤ b2 := by
    have h := (lt_div_iff₀ (by positivity)).mp heB
    have h2 : e * |g2| ≤ e * (|g2| + 1) := mul_le_mul_of_nonneg_left (by linarith) he.le
    linarith
  have kC : e * (C + |c| + 1) ≤ 1 := by
    have h := (lt_div_iff₀ (by positivity)).mp heC
    linarith
  have hCe1 : C * e ≤ 1 := by
    have h2 : e * C ≤ e * (C + |c| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c]) he.le
    linarith
  have hCe : C * e ^ 2 ≤ e := by
    have h2 : C * e * e ≤ 1 * e := mul_le_mul_of_nonneg_right hCe1 he.le
    have : C * e ^ 2 = C * e * e := by ring
    linarith
  have hce : |c| * e + C * e ^ 2 ≤ 1 := by
    have h2 : C * e ^ 2 ≤ C * e := by
      have : e ^ 2 ≤ e := by nlinarith
      exact mul_le_mul_of_nonneg_left this hCpos.le
    have : e * (C + |c| + 1) = C * e + |c| * e + e := by ring
    linarith
  have hc1 : -(|c| * e) ≤ c * e := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le c) he.le
    linarith
  have hlow : -1 ≤ c * e - C * e ^ 2 := by linarith
  have hup : -1 ≤ c * e + C * e ^ 2 := by
    have : 0 ≤ C * e ^ 2 := by positivity
    linarith
  have hpos := sandwich_value (b0 := b0) (b1 := b1) (b2 := b2) (g0 := g0) (g1 := g1) (g2 := g2)
    (g3 := g3) hα he he1.le (s := C * e ^ 2) (by rw [abs_of_pos (by positivity)]; exact hCe)
  have hneg := sandwich_value (b0 := b0) (b1 := b1) (b2 := b2) (g0 := g0) (g1 := g1) (g2 := g2)
    (g3 := g3) hα he he1.le (s := -(C * e ^ 2))
    (by rw [abs_neg, abs_of_pos (by positivity)]; exact hCe)
  rw [← hc, ← hK0] at hpos hneg
  have hαC : α * (C * e ^ 2) = (2 * K0 + α) * e ^ 2 := by
    rw [hCdef]; field_simp
  have hKa : 0 < (K0 + α) * e ^ 2 := by positivity
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_⟩
  · have hinc := sandwich_increment α b0 b1 b2 g0 g1 g2 g3 e (c * e + C * e ^ 2) t
    have hf := sandwich_factor (g3 := g3) hb2 hg3 he.le he1.le kA kB hup (by linarith)
      (t := t)
    have hP0 := (abs_le.mp hpos).1
    have hbase : 0 < α * (c * e + C * e ^ 2) +
        e * (b0 + b1 * (c * e + C * e ^ 2) + b2 * (c * e + C * e ^ 2) ^ 2) +
        e ^ 2 * (g0 + g1 * (c * e + C * e ^ 2) + g2 * (c * e + C * e ^ 2) ^ 2 +
          g3 * (c * e + C * e ^ 2) ^ 3) := by
      linarith
    have hm := mul_nonneg (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ α + e * (b1 + b2 *
      (c * e + C * e ^ 2 + t)) + e ^ 2 * (g1 + g2 * (c * e + C * e ^ 2 + t) +
        g3 * ((c * e + C * e ^ 2) ^ 2 + (c * e + C * e ^ 2) * t + t ^ 2)) by linarith)
    have hdiff : 0 ≤
        (α * t + e * (b0 + b1 * t + b2 * t ^ 2) +
          e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) -
        (α * (c * e + C * e ^ 2) +
          e * (b0 + b1 * (c * e + C * e ^ 2) + b2 * (c * e + C * e ^ 2) ^ 2) +
          e ^ 2 * (g0 + g1 * (c * e + C * e ^ 2) + g2 * (c * e + C * e ^ 2) ^ 2 +
            g3 * (c * e + C * e ^ 2) ^ 3)) := by
      rw [hinc]
      exact hm
    exact lt_of_lt_of_le hbase (sub_nonneg.mp hdiff)
  · have hinc := sandwich_increment α b0 b1 b2 g0 g1 g2 g3 e t (c * e - C * e ^ 2)
    have hf := sandwich_factor (g3 := g3) hb2 hg3 he.le he1.le kA kB ht1 hlow
    have hP0 := (abs_le.mp hneg).2
    rw [show c * e + -(C * e ^ 2) = c * e - C * e ^ 2 by ring] at hP0
    have hbase : α * (c * e - C * e ^ 2) +
        e * (b0 + b1 * (c * e - C * e ^ 2) + b2 * (c * e - C * e ^ 2) ^ 2) +
        e ^ 2 * (g0 + g1 * (c * e - C * e ^ 2) + g2 * (c * e - C * e ^ 2) ^ 2 +
          g3 * (c * e - C * e ^ 2) ^ 3) < 0 := by
      have hαC' : α * -(C * e ^ 2) = -((2 * K0 + α) * e ^ 2) := by linarith
      linarith
    have hm := mul_nonneg (sub_nonneg.mpr ht2) (show (0 : ℝ) ≤ α + e * (b1 + b2 *
      (t + (c * e - C * e ^ 2))) + e ^ 2 * (g1 + g2 * (t + (c * e - C * e ^ 2)) +
        g3 * (t ^ 2 + t * (c * e - C * e ^ 2) + (c * e - C * e ^ 2) ^ 2)) by linarith)
    have hdiff : 0 ≤
        (α * (c * e - C * e ^ 2) +
          e * (b0 + b1 * (c * e - C * e ^ 2) + b2 * (c * e - C * e ^ 2) ^ 2) +
          e ^ 2 * (g0 + g1 * (c * e - C * e ^ 2) + g2 * (c * e - C * e ^ 2) ^ 2 +
            g3 * (c * e - C * e ^ 2) ^ 3)) -
        (α * t + e * (b0 + b1 * t + b2 * t ^ 2) +
          e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) := by
      rw [hinc]
      exact hm
    exact lt_of_le_of_lt (sub_nonneg.mp hdiff) hbase

end FastLine

end VSM

end powerlib.GFM.Line
