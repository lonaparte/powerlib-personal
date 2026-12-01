import theorem.GridTiedConverter.GFM.Line.VSMLPFFilter

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

/-! ## The four-state boundary as the line becomes fast

The four-state VSM on the line (`Line.VSM.family`, `theorem/GridTiedConverter/GFM/Line/VSM.lean`)
on lines of time scale `ε = 1/ω₀` with fixed `R` and reactance `X` (`L = ε X`,
`VSM.Model.atScale`): the exact Routh boundary in the damping is `D_line (1 + O(ε²))`, while the
quasi-static (swing) reduction is stable for every positive damping. -/

namespace VSM
open Filter Topology Asymptotics

namespace FastLine

/-- The increment identity of
`P(t) = α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)`. -/
@[tmio T, powerlib_foundation] theorem sandwich_increment
    (α b0 b1 b2 g0 g1 g2 g3 e s t : ℝ) :
    (α * t + e * (b0 + b1 * t + b2 * t ^ 2) + e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) -
        (α * s + e * (b0 + b1 * s + b2 * s ^ 2) + e ^ 2 * (g0 + g1 * s + g2 * s ^ 2 + g3 * s ^ 3)) =
      (t - s) * (α + e * (b1 + b2 * (s + t)) + e ^ 2 * (g1 + g2 * (s + t) +
        g3 * (s ^ 2 + s * t + t ^ 2))) := by
  ring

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
    have hm := mul_nonneg (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ α + e * (b1 + b2 *
      (c * e + C * e ^ 2 + t)) + e ^ 2 * (g1 + g2 * (c * e + C * e ^ 2 + t) +
        g3 * ((c * e + C * e ^ 2) ^ 2 + (c * e + C * e ^ 2) * t + t ^ 2)) by linarith)
    linarith
  · have hinc := sandwich_increment α b0 b1 b2 g0 g1 g2 g3 e t (c * e - C * e ^ 2)
    have hf := sandwich_factor (g3 := g3) hb2 hg3 he.le he1.le kA kB ht1 hlow
    have hP0 := (abs_le.mp hneg).2
    rw [show c * e + -(C * e ^ 2) = c * e - C * e ^ 2 by ring] at hP0
    have hm := mul_nonneg (sub_nonneg.mpr ht2) (show (0 : ℝ) ≤ α + e * (b1 + b2 *
      (t + (c * e - C * e ^ 2))) + e ^ 2 * (g1 + g2 * (t + (c * e - C * e ^ 2)) +
        g3 * (t ^ 2 + t * (c * e - C * e ^ 2) + (c * e - C * e ^ 2) ^ 2)) by linarith)
    have hαC' : α * -(C * e ^ 2) = -((2 * K0 + α) * e ^ 2) := by linarith
    linarith

end FastLine

end VSM

end powerlib.GFM.Line
