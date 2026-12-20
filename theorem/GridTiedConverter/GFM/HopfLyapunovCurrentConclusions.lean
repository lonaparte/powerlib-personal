import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentRotated

/-! # Sub- and supercritical Hopf points of the VSM on a line, part `Conclusions`

Part `Conclusions` of the proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`.
Sections: connection conclusions at every operating angle; the slice `δ* = 0` as an instance.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.

Results
* `mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos` — **Supercritical points at every
  operating angle**: every balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and
  `𝔅_δ(D/M, R/L, ω₀, Q/M, t) > 0` is locally asymptotically stable
  (`mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`).
* `mem_den_unstable_of_bautinFormAngle_neg` — **Subcritical points at every operating angle**: every
  balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and `𝔅_δ(D/M, R/L, ω₀, Q/M, t) < 0`
  is unstable (`mem_den_unstable_of_firstLyapunov_pos`).
* `angleZero_isCriticalPair` — **The critical pair of a boundary point of the slice**: at a
  frequency `ω > 0` with `ω² = a₁/a₃`, the pair (`angleZeroQ`, `angleZeroP`) is a critical pair of a
  physical boundary model of the slice (the instance `δ* = 0` of
  `Line.VSM.Model.isCriticalPair_crit`).
* `angleZero_firstLyapunov` — **The first Lyapunov coefficient of the slice in closed form**: for
  every physical boundary model with `a₀ > 0` and its frequency `ω` (`ω² = a₁/a₃`),
  `ℓ₁ = −4 a² d σ ω 𝔅_Q(d, σ, ω₀, κ) / ((2σ + d)⁴ |r(iω)|² |r(2iω)|²)` at the critical pair
  (`angleZeroQ`, `angleZeroP`) (the instance `δ* = 0`, `t = 0` of
  `Line.VSM.Model.firstLyapunov_crit`).
* `angleZero_sign_firstLyapunov` — **The symbolic boundary between sub- and supercritical Hopf
  points of the slice**: for every critical pair of a physical boundary model with `a₁, a₀ > 0`,
  `sign ℓ₁ = −sign 𝔅_Q(D/M, R/L, ω₀, Q/M)` (the instance `δ* = 0` of
  `Line.VSM.Model.sign_firstLyapunov_crit`: `t = 0`, `𝔅_δ = 4a₁²(a₃a₂ − a₁)𝔅_Q`).
* `angleZero_mem_den_locallyAsymptoticallyStable` — **Supercritical points of the slice**: every
  physical boundary model of the slice with `a₁, a₀ > 0` and `𝔅_Q(D/M, R/L, ω₀, Q/M) > 0` is locally
  asymptotically stable (the instance `δ* = 0` of
  `mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`).
* `angleZero_mem_den_unstable` — **Subcritical points of the slice**: every physical boundary model
  of the slice with `a₁, a₀ > 0` and `𝔅_Q(D/M, R/L, ω₀, Q/M) < 0` is unstable (the instance `δ* = 0`
  of `mem_den_unstable_of_bautinFormAngle_neg`).
* `angleWitness` — **A boundary point at a non-zero angle**: `E = 1`, `V = 25/7`,
  `R = L = ω₀ = M = 1`, `D = 1/4`, `P_ref = P(δ*) = 6/7`, `δ* = arctan(4/3)` (`cos δ* = 3/5`,
  `sin δ* = 4/5`); `Q = −2`, `t = 20/7`.
* `angleWitness_meets` — The witness is physical and balanced, with `Q = −2` and the angle term
  `t = 20/7`.
* `angleWitness_coeffs` — **The two models have the same monic quartic**: `a₃ = 9/4`,
  `a₂ = a₁ = 9/2`, `a₀ = 5` for the witness and for the slice point `angleZero 1 5 1 1 1 1 (1/4)`,
  both on the Hopf boundary (`(9/4)(9/2)(9/2) = (9/2)² + (9/4)² 5`).
* `angleWitness_mem_den_locallyAsymptoticallyStable` — **The non-zero angle stabilises**: the
  witness at `δ* = arctan(4/3)` is locally asymptotically stable (`𝔅_δ(1/4, 1, 1, −2, 20/7) > 0`,
  `mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`), whereas the slice point with the
  same quartic is unstable (`angleWitnessTwin_mem_den_unstable`).
* `angleWitnessTwin_mem_den_unstable` — **The slice point with the same quartic is unstable**
  (`𝔅_Q(1/4, 1, 1, −2) < 0`, `angleZero_mem_den_unstable`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSM
open Complex Matrix
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## Connection conclusions at every operating angle -/

/-- **Supercritical points at every operating angle**: every balanced physical model on the Hopf
boundary with `a₁, a₀ > 0` and `𝔅_δ(D/M, R/L, ω₀, Q/M, t) > 0` is locally asymptotically stable
(`mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos
    (m : Model) (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hB : 0 < bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)
      m.angleShift) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  obtain ⟨q, p, hcp⟩ := m.exists_isCriticalPair_of_boundary hp hb h1 h0 hH
  have hs := Model.sign_firstLyapunov_crit hp hb hH h1 h0 hcp
  rw [sign_pos hB] at hs
  exact mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg _ (model_coeff3_pos hp) h1 h0 hH
    hcp (sign_eq_neg_one_iff.mp hs)

/-- **Subcritical points at every operating angle**: every balanced physical model on the Hopf
boundary with `a₁, a₀ > 0` and `𝔅_δ(D/M, R/L, ω₀, Q/M, t) < 0` is unstable
(`mem_den_unstable_of_firstLyapunov_pos`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_bautinFormAngle_neg (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hB : bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)
      m.angleShift < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  obtain ⟨q, p, hcp⟩ := m.exists_isCriticalPair_of_boundary hp hb h1 h0 hH
  have hs := Model.sign_firstLyapunov_crit hp hb hH h1 h0 hcp
  rw [sign_neg hB, neg_neg] at hs
  exact mem_den_unstable_of_firstLyapunov_pos _ (model_coeff3_pos hp) h1 h0 hH hcp
    (sign_eq_one_iff.mp hs)

/-! ## The slice `δ* = 0` as an instance -/

@[tmio M, powerlib_domain] private theorem angleZero_absSq {E V R L w M D : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical) : R ^ 2 + (w * L) ^ 2 ≠ 0 := by
  have := hp.1.L
  have := hp.1.ω0
  positivity

@[tmio M, powerlib_domain] private theorem angleZero_angleShift {E V R L w M D : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical) :
    (angleZero E V R L w M D).angleShift = 0 := by
  rw [Model.angleShift_eq hp (angleZero_balanced (angleZero_absSq hp))]
  simp [angleZero]

/-- **The critical pair of a boundary point of the slice**: at a frequency `ω > 0` with
`ω² = a₁/a₃`, the pair (`angleZeroQ`, `angleZeroP`) is a critical pair of a physical boundary
model of the slice (the instance `δ* = 0` of `Line.VSM.Model.isCriticalPair_crit`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem angleZero_isCriticalPair {E V R L w M D ω : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical)
    (hH : (angleZero E V R L w M D).g.coeff3 * (angleZero E V R L w M D).g.coeff2
          (angleZero E V R L w M D).Q * (angleZero E V R L w M D).g.coeff1
          (angleZero E V R L w M D).Q =
        (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q ^ 2 +
          (angleZero E V R L w M D).g.coeff3 ^ 2 * (angleZero E V R L w M D).g.coeff0
            (angleZero E V R L w M D).Q) (hω : 0 < ω)
    (hω2 : ω ^ 2 = (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q /
      (angleZero E V R L w M D).g.coeff3) :
    IsCriticalPair (angleZero E V R L w M D).field 0 ω
      (angleZeroQ (E / M) (D / M) ((angleZero E V R L w M D).Q / M) (R / L) w ω)
      (angleZeroP (E / M) (D / M) ((angleZero E V R L w M D).Q / M) (R / L) w ω) := by
  have h := Model.isCriticalPair_crit hp (angleZero_balanced (angleZero_absSq hp)) hH hω hω2
  rwa [Model.critQ, Model.critP, show (angleZero E V R L w M D).δ = 0 from rfl, rotC_zero,
    rotC_zero] at h

/-- **The first Lyapunov coefficient of the slice in closed form**: for every physical boundary
model with `a₀ > 0` and its frequency `ω` (`ω² = a₁/a₃`),
`ℓ₁ = −4 a² d σ ω 𝔅_Q(d, σ, ω₀, κ) / ((2σ + d)⁴ |r(iω)|² |r(2iω)|²)` at the critical pair
(`angleZeroQ`, `angleZeroP`) (the instance `δ* = 0`, `t = 0` of
`Line.VSM.Model.firstLyapunov_crit`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem angleZero_firstLyapunov {E V R L w M D ω : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical)
    (hH : (angleZero E V R L w M D).g.coeff3 * (angleZero E V R L w M D).g.coeff2
          (angleZero E V R L w M D).Q * (angleZero E V R L w M D).g.coeff1
          (angleZero E V R L w M D).Q =
        (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q ^ 2 +
          (angleZero E V R L w M D).g.coeff3 ^ 2 * (angleZero E V R L w M D).g.coeff0
            (angleZero E V R L w M D).Q)
    (h0 : 0 < (angleZero E V R L w M D).g.coeff0 (angleZero E V R L w M D).Q) (hω : 0 < ω)
    (hω2 : ω ^ 2 = (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q /
      (angleZero E V R L w M D).g.coeff3) :
    firstLyapunov (angleZero E V R L w M D).field 0 ω
        (angleZeroQ (E / M) (D / M) ((angleZero E V R L w M D).Q / M) (R / L) w ω)
        (angleZeroP (E / M) (D / M) ((angleZero E V R L w M D).Q / M) (R / L) w ω) =
      -(4 * (E / M) ^ 2 * (D / M) * (R / L) * ω /
          ((2 * (R / L) + D / M) ^ 4 *
            angleZeroR1 (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) ω *
            angleZeroR2 (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) ω)) *
        bautinFormQ (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) := by
  have h := Model.firstLyapunov_crit hp (angleZero_balanced (angleZero_absSq hp)) hH h0 hω hω2
  rw [Model.critQ, Model.critP, show (angleZero E V R L w M D).δ = 0 from rfl, rotC_zero,
    rotC_zero, angleZero_angleShift hp, show (angleZero E V R L w M D).g.E = E from rfl,
    show (angleZero E V R L w M D).g.M = M from rfl,
    show (angleZero E V R L w M D).g.D = D from rfl,
    show (angleZero E V R L w M D).g.R = R from rfl,
    show (angleZero E V R L w M D).g.L = L from rfl,
    show (angleZero E V R L w M D).g.ω0 = w from rfl] at h
  rw [h]
  have hR1 : 0 < angleZeroR1 (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) ω := by
    unfold angleZeroR1
    have := hp.2.1
    have := hp.2.2
    have := hp.1.L
    have := Model.R_pos_of_boundary hp hH
    positivity
  have hR2 : 0 < angleZeroR2 (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) ω := by
    unfold angleZeroR2
    have := hp.2.1
    have := hp.2.2
    have := hp.1.L
    have := Model.R_pos_of_boundary hp hH
    positivity
  have hα : 0 < 2 * (R / L) + D / M := by
    have := hp.2.1
    have := hp.2.2
    have := hp.1.L
    have := Model.R_pos_of_boundary hp hH
    positivity
  have ha0 := h0.ne'
  have hω' := hω.ne'
  have := hp.2.1
  have := hp.1.L
  field_simp
  ring

@[tmio M, powerlib_domain] private theorem sign_bautinFormAngle_zero {m : Model}
    (hp : Meets m .physical)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q) :
    SignType.sign (bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) 0) =
      SignType.sign (bautinFormQ (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)) := by
  obtain ⟨c3, c2, c1, -⟩ := m.coeff_atoms hp.1.L.ne'
  have h3 := model_coeff3_pos hp
  have hβ : 0 < m.g.coeff3 * m.g.coeff2 m.Q - m.g.coeff1 m.Q := by
    refine pos_of_mul_pos_right ?_ h1.le
    rw [show m.g.coeff1 m.Q * (m.g.coeff3 * m.g.coeff2 m.Q - m.g.coeff1 m.Q) =
      m.g.coeff3 ^ 2 * m.g.coeff0 m.Q by linear_combination hH]
    positivity
  have e : bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) 0 =
      (4 * m.g.coeff1 m.Q ^ 2 * (m.g.coeff3 * m.g.coeff2 m.Q - m.g.coeff1 m.Q)) *
        bautinFormQ (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) := by
    rw [c3, c2, c1]
    unfold bautinFormAngle
    ring
  rw [e, sign_mul, sign_pos (by positivity), one_mul]

/-- **The symbolic boundary between sub- and supercritical Hopf points of the slice**: for every
critical pair of a physical boundary model with `a₁, a₀ > 0`,
`sign ℓ₁ = −sign 𝔅_Q(D/M, R/L, ω₀, Q/M)` (the instance `δ* = 0` of
`Line.VSM.Model.sign_firstLyapunov_crit`: `t = 0`, `𝔅_δ = 4a₁²(a₃a₂ − a₁)𝔅_Q`). Static evidence
on the model. -/
@[tmio M, powerlib_domain] theorem angleZero_sign_firstLyapunov {E V R L w M D ω : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical)
    (hH : (angleZero E V R L w M D).g.coeff3 * (angleZero E V R L w M D).g.coeff2
          (angleZero E V R L w M D).Q * (angleZero E V R L w M D).g.coeff1
          (angleZero E V R L w M D).Q =
        (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q ^ 2 +
          (angleZero E V R L w M D).g.coeff3 ^ 2 * (angleZero E V R L w M D).g.coeff0
            (angleZero E V R L w M D).Q)
    (h1 : 0 < (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q)
    (h0 : 0 < (angleZero E V R L w M D).g.coeff0 (angleZero E V R L w M D).Q)
    {q p : Fin 4 → ℂ} (hcp : IsCriticalPair (angleZero E V R L w M D).field 0 ω q p) :
    SignType.sign (firstLyapunov (angleZero E V R L w M D).field 0 ω q p) =
      -SignType.sign (bautinFormQ (D / M) (R / L) w ((angleZero E V R L w M D).Q / M)) := by
  have h := Model.sign_firstLyapunov_crit hp (angleZero_balanced (angleZero_absSq hp)) hH h1 h0
    hcp
  rw [angleZero_angleShift hp, sign_bautinFormAngle_zero hp hH h1 h0] at h
  exact h

/-- **Supercritical points of the slice**: every physical boundary model of the slice with
`a₁, a₀ > 0` and `𝔅_Q(D/M, R/L, ω₀, Q/M) > 0` is locally asymptotically stable (the instance
`δ* = 0` of `mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`). -/
@[tmio TM, powerlib_domain] theorem angleZero_mem_den_locallyAsymptoticallyStable
    {E V R L w M D : ℝ} (hp : Meets (angleZero E V R L w M D) .physical)
    (hH : (angleZero E V R L w M D).g.coeff3 * (angleZero E V R L w M D).g.coeff2
          (angleZero E V R L w M D).Q * (angleZero E V R L w M D).g.coeff1
          (angleZero E V R L w M D).Q =
        (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q ^ 2 +
          (angleZero E V R L w M D).g.coeff3 ^ 2 * (angleZero E V R L w M D).g.coeff0
            (angleZero E V R L w M D).Q)
    (h1 : 0 < (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q)
    (h0 : 0 < (angleZero E V R L w M D).g.coeff0 (angleZero E V R L w M D).Q)
    (hB : 0 < bautinFormQ (D / M) (R / L) w ((angleZero E V R L w M D).Q / M)) :
    connection% (angleZero E V R L w M D ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  refine mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos _ hp
    (angleZero_balanced (angleZero_absSq hp)) hH h1 h0 ?_
  rw [angleZero_angleShift hp, ← sign_eq_one_iff, sign_bautinFormAngle_zero hp hH h1 h0]
  exact sign_pos hB

/-- **Subcritical points of the slice**: every physical boundary model of the slice with
`a₁, a₀ > 0` and `𝔅_Q(D/M, R/L, ω₀, Q/M) < 0` is unstable (the instance `δ* = 0` of
`mem_den_unstable_of_bautinFormAngle_neg`). -/
@[tmio TM, powerlib_domain] theorem angleZero_mem_den_unstable {E V R L w M D : ℝ}
    (hp : Meets (angleZero E V R L w M D) .physical)
    (hH : (angleZero E V R L w M D).g.coeff3 * (angleZero E V R L w M D).g.coeff2
          (angleZero E V R L w M D).Q * (angleZero E V R L w M D).g.coeff1
          (angleZero E V R L w M D).Q =
        (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q ^ 2 +
          (angleZero E V R L w M D).g.coeff3 ^ 2 * (angleZero E V R L w M D).g.coeff0
            (angleZero E V R L w M D).Q)
    (h1 : 0 < (angleZero E V R L w M D).g.coeff1 (angleZero E V R L w M D).Q)
    (h0 : 0 < (angleZero E V R L w M D).g.coeff0 (angleZero E V R L w M D).Q)
    (hB : bautinFormQ (D / M) (R / L) w ((angleZero E V R L w M D).Q / M) < 0) :
    connection% (angleZero E V R L w M D ∈ family.den (.flow .unstable)) := by
  refine mem_den_unstable_of_bautinFormAngle_neg _ hp (angleZero_balanced (angleZero_absSq hp))
    hH h1 h0 ?_
  rw [angleZero_angleShift hp, ← sign_eq_neg_one_iff, sign_bautinFormAngle_zero hp hH h1 h0]
  exact sign_neg hB

/-! ## The angle term decides the criticality

Two physical balanced models on the Hopf boundary with the same monic quartic
`s⁴ + (9/4)s³ + (9/2)s² + (9/2)s + 5 = (s² + 2)(s² + (9/4)s + 5/2)` (the same atoms
`a = b = 1`, `d = 1/4`, `σ = ω₀ = 1`, `κ = −2`, and the same `K = P'(δ*) = 5/2`): the slice point
`angleZero 1 5 1 1 1 1 (1/4)` (`t = 0`, `𝔅_Q < 0`) is unstable, the point `angleWitness` at
`δ* = arctan(4/3)` (`t = 20/7`, `𝔅_δ > 0`) is locally asymptotically stable. -/

/-- **A boundary point at a non-zero angle**: `E = 1`, `V = 25/7`, `R = L = ω₀ = M = 1`,
`D = 1/4`, `P_ref = P(δ*) = 6/7`, `δ* = arctan(4/3)` (`cos δ* = 3/5`, `sin δ* = 4/5`); `Q = −2`,
`t = 20/7`. -/
def angleWitness : Model := ⟨⟨⟨1, 25 / 7, 1, 1, 1⟩, 1, 1 / 4, 6 / 7⟩, Real.arctan (4 / 3)⟩

@[tmio M, powerlib_domain] private theorem angleWitness_trig :
    Real.cos angleWitness.δ = 3 / 5 ∧ Real.sin angleWitness.δ = 4 / 5 := by
  have h : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [show (1 + (4 / 3 : ℝ) ^ 2) = (5 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [show angleWitness.δ = Real.arctan (4 / 3) from rfl, Real.cos_arctan, h]
    norm_num
  · rw [show angleWitness.δ = Real.arctan (4 / 3) from rfl, Real.sin_arctan, h]
    norm_num

/-- The witness is physical and balanced, with `Q = −2` and the angle term `t = 20/7`. Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem angleWitness_meets :
    Meets angleWitness .physical ∧ Meets angleWitness .balanced ∧ angleWitness.Q = -2 ∧
      angleWitness.angleShift = 20 / 7 := by
  obtain ⟨hc, hs⟩ := angleWitness_trig
  have hZ : angleWitness.g.absSq ≠ 0 := by norm_num [angleWitness, Network.absSq, Network.X]
  have hp : Meets angleWitness .physical :=
    ⟨⟨by norm_num [angleWitness], by norm_num [angleWitness], by norm_num [angleWitness],
      by norm_num [angleWitness], by norm_num [angleWitness]⟩,
      by norm_num [angleWitness], by norm_num [angleWitness]⟩
  have hb : Meets angleWitness .balanced := by
    show angleWitness.g.qssPower angleWitness.δ = angleWitness.g.Pref
    rw [Network.qssPower_eq _ hZ, hc, hs]
    norm_num [angleWitness, Network.absSq, Network.X]
  have hQ : angleWitness.Q = -2 := by
    rw [Model.Q, Network.qssReactive_eq _ hZ, hc, hs]
    norm_num [angleWitness, Network.absSq, Network.X]
  refine ⟨hp, hb, hQ, ?_⟩
  rw [Model.angleShift_eq hp hb, hs]
  norm_num [angleWitness]

/-- **The two models have the same monic quartic**: `a₃ = 9/4`, `a₂ = a₁ = 9/2`, `a₀ = 5` for the
witness and for the slice point `angleZero 1 5 1 1 1 1 (1/4)`, both on the Hopf boundary
(`(9/4)(9/2)(9/2) = (9/2)² + (9/4)² 5`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem angleWitness_coeffs :
    (angleWitness.g.coeff3 = 9 / 4 ∧ angleWitness.g.coeff2 angleWitness.Q = 9 / 2 ∧
      angleWitness.g.coeff1 angleWitness.Q = 9 / 2 ∧ angleWitness.g.coeff0 angleWitness.Q = 5) ∧
    ((angleZero 1 5 1 1 1 1 (1 / 4)).g.coeff3 = 9 / 4 ∧
      (angleZero 1 5 1 1 1 1 (1 / 4)).g.coeff2 (angleZero 1 5 1 1 1 1 (1 / 4)).Q = 9 / 2 ∧
      (angleZero 1 5 1 1 1 1 (1 / 4)).g.coeff1 (angleZero 1 5 1 1 1 1 (1 / 4)).Q = 9 / 2 ∧
      (angleZero 1 5 1 1 1 1 (1 / 4)).g.coeff0 (angleZero 1 5 1 1 1 1 (1 / 4)).Q = 5) := by
  obtain ⟨-, -, hQ, -⟩ := angleWitness_meets
  have hQ0 : (angleZero 1 5 1 1 1 1 (1 / 4)).Q = -2 := by
    rw [angleZero_Q (by norm_num)]
    norm_num
  obtain ⟨a3, a2, a1, a0⟩ := angleWitness.coeff_atoms (by norm_num [angleWitness])
  obtain ⟨b3, b2, b1, b0⟩ := (angleZero 1 5 1 1 1 1 (1 / 4)).coeff_atoms (by norm_num [angleZero])
  rw [a3, a2, a1, a0, b3, b2, b1, b0, hQ, hQ0]
  norm_num [angleWitness, angleZero]

/-- **The non-zero angle stabilises**: the witness at `δ* = arctan(4/3)` is locally
asymptotically stable (`𝔅_δ(1/4, 1, 1, −2, 20/7) > 0`,
`mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos`), whereas the slice point with the
same quartic is unstable (`angleWitnessTwin_mem_den_unstable`). -/
@[tmio TM, powerlib_domain] theorem angleWitness_mem_den_locallyAsymptoticallyStable :
    connection% (angleWitness ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  obtain ⟨hp, hb, hQ, ht⟩ := angleWitness_meets
  obtain ⟨⟨c3, c2, c1, c0⟩, -⟩ := angleWitness_coeffs
  refine mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos _ hp hb
    (by rw [c3, c2, c1, c0]; norm_num) (by rw [c1]; norm_num) (by rw [c0]; norm_num) ?_
  rw [hQ, ht]
  norm_num [angleWitness, bautinFormAngle, bautinFormQ, bautinCorr]

/-- **The slice point with the same quartic is unstable** (`𝔅_Q(1/4, 1, 1, −2) < 0`,
`angleZero_mem_den_unstable`). -/
@[tmio TM, powerlib_domain] theorem angleWitnessTwin_mem_den_unstable :
    connection% (angleZero 1 5 1 1 1 1 (1 / 4) ∈ family.den (.flow .unstable)) := by
  obtain ⟨-, ⟨c3, c2, c1, c0⟩⟩ := angleWitness_coeffs
  have hQ0 : (angleZero 1 5 1 1 1 1 (1 / 4)).Q = -2 := by
    rw [angleZero_Q (by norm_num)]
    norm_num
  refine angleZero_mem_den_unstable
    ⟨⟨by norm_num [angleZero], by norm_num [angleZero], by norm_num [angleZero],
      by norm_num [angleZero], by norm_num [angleZero]⟩, by norm_num [angleZero],
      by norm_num [angleZero]⟩
    (by rw [c3, c2, c1, c0]; norm_num) (by rw [c1]; norm_num) (by rw [c0]; norm_num) ?_
  rw [hQ0]
  norm_num [bautinFormQ]

end VSM
end powerlib.GFM.Line
