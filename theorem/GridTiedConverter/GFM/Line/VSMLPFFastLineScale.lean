import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineAlgebra

/-! # The VSM with a power filter on a dynamic line, part `FastLineScale`

Part `FastLineScale` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `Model.atScale` — The model `m` with damping `D` on a line of time scale `ε = 1/ω₀`: nominal
  frequency `1/ε` and inductance `ε X`, `X = ω₀ L` the reactance of `m` (so the reactance, the
  quasi-static power curve and `K`, `Q`, `κ` stay those of `m`; `σ = (R/X)/ε`,
  `ρ = (1 + (R/X)²)/ε²`).
* `Model.DlineAt` — The line damping at scale `ε`, `D_line = 2 E² R X L/|Z|⁴` with `L = ε X`
  (`VSM.Model.atScale_Dline`).
* `atScale_X` — The reactance of the scaled model is that of `m`: `X = ω₀ L` with `ω₀ = 1/ε`,
  `L = ε X`.
* `atScale_absSq` — The squared line impedance `|Z|² = R² + X²` of the scaled model is that of `m`.
* `atScale_σ` — `(m.atScale ε D).g.σ = m.g.R / m.g.X / ε`
* `atScale_ρ` — `(m.atScale ε D).g.ρ = (1 + (m.g.R / m.g.X) ^ 2) / ε ^ 2`
* `atScale_κ` — `(m.atScale ε D).g.κ = m.g.κ`
* `atScale_A` — `(m.atScale ε D).g.A = m.g.A`
* `atScale_α` — `(m.atScale ε D).g.α = m.g.α`
* `atScale_c0` — `(m.atScale ε D).g.c0 = m.g.c0`
* `atScale_K` — The synchronizing coefficient `K` of the scaled model is that of `m`.
* `atScale_Q` — `(m.atScale ε D).Q = m.Q`
* `atScale_qssPower` — `(m.atScale ε D).g.qssPower (m.atScale ε D).δ = m.g.qssPower m.δ`
* `Model.atScale_Dline` — The line damping of the scaled model is `D_line(ε) = ε · 2 E² R X²/|Z|⁴`.
* `hurwitzDet_scaled_eq` — The third Hurwitz determinant of the four-state quartic on a line of time
  scale `ε` (`σ = r/ε`, `ρ = (1 + r²)/ε²`, `Q = κ − K`) at the damping `D = ε D̂ (1 + t)`,
  `D̂ = 2 r κ/(1 + r²)`, as a polynomial in `t` and `ε²`.
* `Model.DcritCoeff` — The second-order coefficient of the critical damping on fast lines,
  `c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.isBigO_Dcrit_sub`).
* `small_shift` — The shift `c ε² + C ε⁴` keeps `κ t + K` and `1 + t` positive on small scales.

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

/-- The model `m` with damping `D` on a line of time scale `ε = 1/ω₀`: nominal frequency `1/ε`
and inductance `ε X`, `X = ω₀ L` the reactance of `m` (so the reactance, the quasi-static power
curve and `K`, `Q`, `κ` stay those of `m`; `σ = (R/X)/ε`, `ρ = (1 + (R/X)²)/ε²`). -/
def Model.atScale (m : Model) (ε D : ℝ) : Model :=
  ⟨⟨⟨m.g.E, m.g.V, m.g.R, ε * m.g.X, 1 / ε⟩, m.g.M, D, m.g.Pref⟩, m.δ⟩

/-- The line damping at scale `ε`, `D_line = 2 E² R X L/|Z|⁴` with `L = ε X`
(`VSM.Model.atScale_Dline`). -/
def Model.DlineAt (m : Model) (ε : ℝ) : ℝ :=
  ε * (2 * m.g.E ^ 2 * m.g.R * m.g.X ^ 2 / m.g.absSq ^ 2)

namespace FastLine

section
variable (m : Model) {ε : ℝ} (D : ℝ)

/-- The reactance of the scaled model is that of `m`: `X = ω₀ L` with `ω₀ = 1/ε`, `L = ε X`.
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem atScale_X (hε : ε ≠ 0) :
    (m.atScale ε D).g.X = m.g.X := by
  simp only [Model.atScale, Network.X]
  field_simp

/-- The squared line impedance `|Z|² = R² + X²` of the scaled model is that of `m`. Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem atScale_absSq (hε : ε ≠ 0) :
    (m.atScale ε D).g.absSq = m.g.absSq := by
  rw [Network.absSq, atScale_X m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_σ :
    (m.atScale ε D).g.σ = m.g.R / m.g.X / ε := by
  simp only [Network.σ, Model.atScale]; ring

@[tmio M, powerlib_domain] theorem atScale_ρ (hε : ε ≠ 0) (hX : m.g.X ≠ 0) :
    (m.atScale ε D).g.ρ = (1 + (m.g.R / m.g.X) ^ 2) / ε ^ 2 := by
  rw [Network.ρ, atScale_σ m D, atScale_X m D hε]
  simp only [Model.atScale]
  field_simp
  ring

@[tmio M, powerlib_domain] theorem atScale_κ (hε : ε ≠ 0) :
    (m.atScale ε D).g.κ = m.g.κ := by
  rw [Network.κ, atScale_X m D hε, atScale_absSq m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_A (hε : ε ≠ 0) :
    (m.atScale ε D).g.A = m.g.A := by
  rw [Network.A, atScale_absSq m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_α (hε : ε ≠ 0) :
    (m.atScale ε D).g.α = m.g.α := by
  rw [Network.α, atScale_X m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_c0 (hε : ε ≠ 0) :
    (m.atScale ε D).g.c0 = m.g.c0 := by
  rw [Network.c0, atScale_absSq m D hε]; rfl

/-- The synchronizing coefficient `K` of the scaled model is that of `m`. Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem atScale_K (hε : ε ≠ 0) :
    (m.atScale ε D).K = m.K := by
  rw [Model.K, Model.K, Network.syncCoeff, Network.syncCoeff, atScale_A m D hε,
    atScale_α m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_Q (hε : ε ≠ 0) (hZ : 0 < m.g.absSq) :
    (m.atScale ε D).Q = m.Q := by
  have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε]
  rw [Model.Q, Model.Q, Network.qssReactive_eq_polar _ hZ', Network.qssReactive_eq_polar _ hZ,
    atScale_κ m D hε, atScale_A m D hε, atScale_α m D hε]; rfl

@[tmio M, powerlib_domain] theorem atScale_qssPower (hε : ε ≠ 0) (hZ : 0 < m.g.absSq) :
    (m.atScale ε D).g.qssPower (m.atScale ε D).δ = m.g.qssPower m.δ := by
  have hZ' : 0 < (m.atScale ε D).g.absSq := by rwa [atScale_absSq m D hε]
  rw [Network.qssPower_eq_polar _ hZ', Network.qssPower_eq_polar _ hZ, atScale_c0 m D hε,
    atScale_A m D hε, atScale_α m D hε]; rfl

end

end FastLine

section
variable (m : Model) {ε : ℝ} (D : ℝ)

/-- The line damping of the scaled model is `D_line(ε) = ε · 2 E² R X²/|Z|⁴`. -/
@[tmio M, powerlib_domain] theorem Model.atScale_Dline (hε : ε ≠ 0) :
    (m.atScale ε D).g.Dline = m.DlineAt ε := by
  rw [Network.Dline, FastLine.atScale_X m D hε, FastLine.atScale_absSq m D hε, Model.DlineAt]
  simp only [Model.atScale]
  ring

end

namespace FastLine

/-- The third Hurwitz determinant of the four-state quartic on a line of time scale `ε`
(`σ = r/ε`, `ρ = (1 + r²)/ε²`, `Q = κ − K`) at the damping `D = ε D̂ (1 + t)`,
`D̂ = 2 r κ/(1 + r²)`, as a polynomial in `t` and `ε²`. -/
@[tmio T, powerlib_foundation] theorem hurwitzDet_scaled_eq {M K κ r ε t : ℝ} (hM : M ≠ 0)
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

end FastLine

/-- The second-order coefficient of the critical damping on fast lines,
`c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.isBigO_Dcrit_sub`). -/
def Model.DcritCoeff (m : Model) : ℝ :=
  2 * (m.K / m.g.M) * (1 - (m.g.R / m.g.X) ^ 2) / (1 + (m.g.R / m.g.X) ^ 2) ^ 2

namespace FastLine

/-- The shift `c ε² + C ε⁴` keeps `κ t + K` and `1 + t` positive on small scales. -/
@[tmio T, powerlib_foundation] theorem small_shift {c κ K ε C t : ℝ} (hκ : 0 < κ)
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

end FastLine

end VSM

end powerlib.GFM.Line
