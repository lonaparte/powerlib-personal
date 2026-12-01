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

/-- The increment identity of
`P(t) = α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)`. -/
@[tmio T, powerlib_foundation] private theorem sandwich_increment
    (α b0 b1 b2 g0 g1 g2 g3 e s t : ℝ) :
    (α * t + e * (b0 + b1 * t + b2 * t ^ 2) + e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) -
        (α * s + e * (b0 + b1 * s + b2 * s ^ 2) + e ^ 2 * (g0 + g1 * s + g2 * s ^ 2 + g3 * s ^ 3)) =
      (t - s) * (α + e * (b1 + b2 * (s + t)) + e ^ 2 * (g1 + g2 * (s + t) +
        g3 * (s ^ 2 + s * t + t ^ 2))) := by
  ring

/-- The increment factor is at least `α/2` on `[−1, ∞)` for small `e`. -/
@[tmio T, powerlib_foundation] private theorem sandwich_factor {α b1 b2 g1 g2 g3 e s t : ℝ}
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
@[tmio T, powerlib_foundation] private theorem sandwich_value {α b0 b1 b2 g0 g1 g2 g3 e s : ℝ}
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
@[tmio T, powerlib_foundation] private theorem quadratic_sandwich {α b0 b1 b2 g0 g1 g2 g3 : ℝ}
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

/-- The model `m` with damping `D` on a line of time scale `ε = 1/ω₀`: nominal frequency `1/ε`
and inductance `ε X`, `X = ω₀ L` the reactance of `m` (so the reactance, the quasi-static power
curve and `K`, `Q`, `κ` stay those of `m`; `σ = (R/X)/ε`, `ρ = (1 + (R/X)²)/ε²`). -/
def Model.atScale (m : Model) (ε D : ℝ) : Model :=
  ⟨⟨⟨m.g.E, m.g.V, m.g.R, ε * m.g.X, 1 / ε⟩, m.g.M, D, m.g.Pref⟩, m.δ⟩

/-- The line damping at scale `ε`, `D_line = 2 E² R X L/|Z|⁴` with `L = ε X`
(`VSM.Model.atScale_Dline`). -/
def Model.DlineAt (m : Model) (ε : ℝ) : ℝ :=
  ε * (2 * m.g.E ^ 2 * m.g.R * m.g.X ^ 2 / m.g.absSq ^ 2)

section
variable (m : Model) {ε : ℝ} (D : ℝ)

@[tmio M, powerlib_domain] private theorem atScale_X (hε : ε ≠ 0) :
    (m.atScale ε D).g.X = m.g.X := by
  simp only [Model.atScale, Network.X]
  field_simp

@[tmio M, powerlib_domain] private theorem atScale_absSq (hε : ε ≠ 0) :
    (m.atScale ε D).g.absSq = m.g.absSq := by
  rw [Network.absSq, atScale_X m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_σ :
    (m.atScale ε D).g.σ = m.g.R / m.g.X / ε := by
  simp only [Network.σ, Model.atScale]; ring

@[tmio M, powerlib_domain] private theorem atScale_ρ (hε : ε ≠ 0) (hX : m.g.X ≠ 0) :
    (m.atScale ε D).g.ρ = (1 + (m.g.R / m.g.X) ^ 2) / ε ^ 2 := by
  rw [Network.ρ, atScale_σ m D, atScale_X m D hε]
  simp only [Model.atScale]
  field_simp
  ring

@[tmio M, powerlib_domain] private theorem atScale_κ (hε : ε ≠ 0) :
    (m.atScale ε D).g.κ = m.g.κ := by
  rw [Network.κ, atScale_X m D hε, atScale_absSq m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_A (hε : ε ≠ 0) :
    (m.atScale ε D).g.A = m.g.A := by
  rw [Network.A, atScale_absSq m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_α (hε : ε ≠ 0) :
    (m.atScale ε D).g.α = m.g.α := by
  rw [Network.α, atScale_X m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_c0 (hε : ε ≠ 0) :
    (m.atScale ε D).g.c0 = m.g.c0 := by
  rw [Network.c0, atScale_absSq m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_K (hε : ε ≠ 0) :
    (m.atScale ε D).K = m.K := by
  rw [Model.K, Model.K, Network.syncCoeff, Network.syncCoeff, atScale_A m D hε,
    atScale_α m D hε]; rfl

@[tmio M, powerlib_domain] private theorem atScale_Q (hε : ε ≠ 0) (hZ : 0 < m.g.absSq) :
    (m.atScale ε D).Q = m.Q := by
  have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε]
  rw [Model.Q, Model.Q, Network.qssReactive_eq_polar _ hZ', Network.qssReactive_eq_polar _ hZ,
    atScale_κ m D hε, atScale_A m D hε, atScale_α m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_qssPower (hε : ε ≠ 0) (hZ : 0 < m.g.absSq) :
    (m.atScale ε D).g.qssPower (m.atScale ε D).δ = m.g.qssPower m.δ := by
  have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε]
  rw [Network.qssPower_eq_polar _ hZ', Network.qssPower_eq_polar _ hZ, atScale_c0 m D hε,
    atScale_A m D hε, atScale_α m D hε]; rfl

/-- The line damping of the scaled model is `D_line(ε) = ε · 2 E² R X²/|Z|⁴`. -/
@[tmio M, powerlib_domain] theorem Model.atScale_Dline (hε : ε ≠ 0) :
    (m.atScale ε D).g.Dline = m.DlineAt ε := by
  rw [Network.Dline, atScale_X m D hε, atScale_absSq m D hε, Model.DlineAt]
  simp only [Model.atScale]
  ring

end

/-- The third Hurwitz determinant of the four-state quartic on a line of time scale `ε`
(`σ = r/ε`, `ρ = (1 + r²)/ε²`, `Q = κ − K`) at the damping `D = ε D̂ (1 + t)`,
`D̂ = 2 r κ/(1 + r²)`, as a polynomial in `t` and `ε²`. -/
@[tmio T, powerlib_foundation] private theorem hurwitzDet_scaled_eq {M K κ r ε t : ℝ} (hM : M ≠ 0)
    (hε : ε ≠ 0) :
    (2 * (r / ε) + ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) / M) *
        ((1 + r ^ 2) / ε ^ 2 + (2 * (r / ε) * (ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t)) -
          (κ - K)) / M) *
        ((ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
          2 * (r / ε) * (κ - K)) / M) -
      (((ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
          2 * (r / ε) * (κ - K)) / M) ^ 2 +
        (2 * (r / ε) + ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) / M) ^ 2 *
          ((1 + r ^ 2) / ε ^ 2 * K / M)) =
      4 * κ * r ^ 2 / ((1 + r ^ 2) ^ 2 * M ^ 3 * ε ^ 4) *
        (M ^ 2 * (1 + r ^ 2) ^ 3 * t +
          ε ^ 2 * (2 * K * M * (1 + r ^ 2) * (r ^ 2 - 1) +
            2 * M * (1 + r ^ 2) * (K * (r ^ 2 - 1) + 2 * κ * r ^ 2) * t +
            4 * M * κ * r ^ 2 * (1 + r ^ 2) * t ^ 2) +
          ε ^ 4 * (K * (K * (1 + r ^ 2) + 2 * κ * (r ^ 2 - 1)) +
            (K ^ 2 * (1 + r ^ 2) + 6 * K * κ * r ^ 2 - 2 * K * κ + 3 * κ ^ 2 * r ^ 2 - κ ^ 2) * t +
            κ * (4 * K * r ^ 2 + 7 * κ * r ^ 2 - κ) * t ^ 2 + 4 * κ ^ 2 * r ^ 2 * t ^ 3)) := by
  have hN : (1 + r ^ 2) ≠ 0 := by positivity
  field_simp
  ring


/-- The second-order coefficient of the critical damping on fast lines,
`c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.isBigO_Dcrit_sub`). -/
def Model.DcritCoeff (m : Model) : ℝ :=
  2 * (m.K / m.g.M) * (1 - (m.g.R / m.g.X) ^ 2) / (1 + (m.g.R / m.g.X) ^ 2) ^ 2

/-- The shift `c ε² + C ε⁴` keeps `κ t + K` and `1 + t` positive on small scales. -/
@[tmio T, powerlib_foundation] private theorem small_shift {c κ K ε C t : ℝ} (hκ : 0 < κ)
    (hK : 0 < K) (hε : 0 < ε) (hε1 : ε < 1) (hεK : ε * ((|c| + 1) * (κ + K)) < K) (hC : 0 ≤ C)
    (ht : c * ε ^ 2 + C * ε ^ 4 ≤ t) : 0 < κ * t + K ∧ 0 < 1 + t := by
  have he2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
  obtain ⟨y, hydef⟩ : ∃ y, y = |c| * ε ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hyε : y ≤ |c| * ε := by rw [hydef]; exact mul_le_mul_of_nonneg_left he2 (abs_nonneg c)
  have hy : y * (κ + K) < K := by
    have h1 : y * (κ + K) ≤ |c| * ε * (κ + K) :=
      mul_le_mul_of_nonneg_right hyε (by positivity)
    have h2 : |c| * ε * (κ + K) ≤ ε * ((|c| + 1) * (κ + K)) := by
      have e : |c| * ε * (κ + K) = ε * (|c| * (κ + K)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hε.le
    linarith
  have htc : -y ≤ t := by
    have h1 : -|c| * ε ^ 2 ≤ c * ε ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg ε)
    have h2 : 0 ≤ C * ε ^ 4 := by positivity
    rw [hydef]
    linarith
  have hKy : 0 ≤ K * y := mul_nonneg hK.le hy0
  have hκy : 0 ≤ κ * y := mul_nonneg hκ.le hy0
  have hexp : y * (κ + K) = κ * y + K * y := by ring
  constructor
  · have h1 : κ * -y ≤ κ * t := mul_le_mul_of_nonneg_left htc hκ.le
    linarith
  · have hy1 : y < 1 := by
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_left h hK.le
      linarith
    linarith

/-- **Routh boundary at `D_line(1 + c₂ ε² + O(ε⁴))`, static form.** For `E ≠ 0`, `R, X, M > 0`
and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every line of time scale `ε ∈ (0, ε₀)` a
positive damping `D ≥ D_line(ε)(1 + c₂ ε² + C ε⁴)` meets the quartic Routh conditions and a
positive damping `D ≤ D_line(ε)(1 + c₂ ε² − C ε⁴)` strictly violates them,
`c₂ = Model.DcritCoeff = 2 (K/M)(1 − r²)/(1 + r²)²`. The determinant at
`D = D_line(ε)(1 + t)` is `ε⁻⁴` times a polynomial `α t + ε² (b₀ + …) + ε⁴ (…)`, `α > 0`,
`c₂ = −b₀/α`. -/
@[tmio M, powerlib_domain] theorem Model.exists_routh_sandwich_two (m : Model) (hE : m.g.E ≠ 0)
    (hR : 0 < m.g.R) (hX : 0 < m.g.X) (hM : 0 < m.g.M) (hK : 0 < m.K) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ D : ℝ, 0 < D →
      (m.DlineAt ε * (1 + m.DcritCoeff * ε ^ 2 + C * ε ^ 4) ≤ D → (m.atScale ε D).Routh) ∧
      (D ≤ m.DlineAt ε * (1 + m.DcritCoeff * ε ^ 2 - C * ε ^ 4) →
        (m.atScale ε D).RouthViolation) := by
  have hZ : 0 < m.g.absSq := by unfold Network.absSq; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = m.g.R / m.g.X := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = m.g.κ := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = m.K := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = m.g.M := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos hR hX
  have hκ : 0 < κ := by
    rw [hκdef, Network.κ]; have := pow_pos (abs_pos.mpr hE) 2; rw [sq_abs] at this; positivity
  rw [← hKdef] at hK
  rw [← hMdef] at hM
  have hQ : m.Q = κ - K := by
    have := m.g.syncCoeff_add_qssReactive hZ m.δ
    rw [hκdef, hKdef, Model.Q, Model.K]; linarith
  obtain ⟨C, e0, hC, he0, H⟩ := quadratic_sandwich (α := M ^ 2 * (1 + r ^ 2) ^ 3)
    (b0 := 2 * K * M * (1 + r ^ 2) * (r ^ 2 - 1))
    (b1 := 2 * M * (1 + r ^ 2) * (K * (r ^ 2 - 1) + 2 * κ * r ^ 2))
    (b2 := 4 * M * κ * r ^ 2 * (1 + r ^ 2)) (g0 := K * (K * (1 + r ^ 2) + 2 * κ * (r ^ 2 - 1)))
    (g1 := K ^ 2 * (1 + r ^ 2) + 6 * K * κ * r ^ 2 - 2 * K * κ + 3 * κ ^ 2 * r ^ 2 - κ ^ 2)
    (g2 := κ * (4 * K * r ^ 2 + 7 * κ * r ^ 2 - κ)) (g3 := 4 * κ ^ 2 * r ^ 2)
    (by positivity) (by positivity) (by positivity)
  set c := m.DcritCoeff with hcdef
  have hc2 : -(2 * K * M * (1 + r ^ 2) * (r ^ 2 - 1)) / (M ^ 2 * (1 + r ^ 2) ^ 3) = c := by
    rw [hcdef, Model.DcritCoeff, ← hr, ← hKdef, ← hMdef]
    field_simp
    ring
  rw [hc2] at H
  refine ⟨C, hC, min 1 (min e0 (K / ((|c| + 1) * (κ + K)))), by positivity,
    fun ε hε hεε0 D hD => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε0 (min_le_left _ _)
  have hεe : ε < e0 := lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_left _ _))
  have hεK : ε < K / ((|c| + 1) * (κ + K)) :=
    lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_right _ _))
  have he2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
  obtain ⟨Hup, Hdn⟩ := H (ε ^ 2) (by positivity) (lt_of_le_of_lt he2 hεe)
  have h4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
  rw [h4] at Hup Hdn
  have hdl0 : 0 < ε * (2 * r * κ / (1 + r ^ 2)) := by positivity
  have hDl : m.DlineAt ε = ε * (2 * r * κ / (1 + r ^ 2)) := by
    rw [Model.DlineAt, hr, hκdef, Network.κ]
    unfold Network.absSq at hZ ⊢
    field_simp
    ring
  obtain ⟨t, ht⟩ : ∃ t, t = D / (ε * (2 * r * κ / (1 + r ^ 2))) - 1 := ⟨_, rfl⟩
  have hDt : D = ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) := by
    rw [ht]; field_simp; ring
  have hε' := hε.ne'
  have hQ' : (m.atScale ε D).Q = κ - K := by rw [atScale_Q m D hε' hZ, hQ]
  have hσ : (m.atScale ε D).g.σ = r / ε := by rw [atScale_σ, hr]
  have hρ : (m.atScale ε D).g.ρ = (1 + r ^ 2) / ε ^ 2 := by rw [atScale_ρ m D hε' hX.ne', hr]
  have e3 : (m.atScale ε D).g.coeff3 =
      2 * (r / ε) + ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) / M := by
    rw [coeff3, hσ, hMdef, ← hDt]; rfl
  have e2 : (m.atScale ε D).g.coeff2 (m.atScale ε D).Q =
      (1 + r ^ 2) / ε ^ 2 + (2 * (r / ε) * (ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t)) -
        (κ - K)) / M := by
    rw [coeff2, hσ, hρ, hQ', hMdef, ← hDt]; rfl
  have e1 : (m.atScale ε D).g.coeff1 (m.atScale ε D).Q =
      (ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
        2 * (r / ε) * (κ - K)) / M := by
    rw [coeff1, hσ, hρ, hQ', hMdef, ← hDt]; rfl
  have e0 : (m.atScale ε D).g.coeff0 (m.atScale ε D).Q = (1 + r ^ 2) / ε ^ 2 * K / M := by
    have hL : (m.atScale ε D).g.L ≠ 0 := mul_ne_zero hε' hX.ne'
    have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε']
    rw [Model.coeff0_eq _ hL hZ', hρ, atScale_K m D hε', ← hKdef, hMdef]; rfl
  have hid := hurwitzDet_scaled_eq (M := M) (K := K) (κ := κ) (r := r) (t := t) hM.ne' hε'
  have hF : 0 < 4 * κ * r ^ 2 / ((1 + r ^ 2) ^ 2 * M ^ 3 * ε ^ 4) := by positivity
  constructor
  · intro hup
    have htC : c * ε ^ 2 + C * ε ^ 4 ≤ t := by
      rw [hDl] at hup
      rw [ht, le_sub_iff_add_le, le_div_iff₀ hdl0]; linarith
    have hP := Hup t htC
    obtain ⟨hKt, ht1⟩ := small_shift hκ hK hε hε1 ((lt_div_iff₀ (by positivity)).mp hεK)
      hC.le htC
    unfold Model.Routh
    rw [e3, e2, e1, e0]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · apply div_pos _ hM
      have : ε * (2 * r * κ / (1 + r ^ 2)) * (1 + t) * ((1 + r ^ 2) / ε ^ 2) -
          2 * (r / ε) * (κ - K) = 2 * r / ε * (κ * t + K) := by
        field_simp; ring
      rw [this]; positivity
    · linarith [mul_pos hF hP, hid]
  · intro hdn
    have htC : t ≤ c * ε ^ 2 - C * ε ^ 4 := by
      rw [hDl] at hdn
      rw [ht, sub_le_iff_le_add, div_le_iff₀ hdl0]; linarith
    have ht1 : -1 ≤ t := by
      have : 0 < D / (ε * (2 * r * κ / (1 + r ^ 2))) := div_pos hD hdl0
      rw [ht]; linarith
    have hP := Hdn t ht1 htC
    unfold Model.RouthViolation
    rw [e3, e2, e1, e0]
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    linarith [mul_neg_of_pos_of_neg hF hP, hid]

end VSM

end powerlib.GFM.Line
