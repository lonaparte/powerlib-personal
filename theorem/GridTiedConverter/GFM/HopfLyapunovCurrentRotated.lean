import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentAlgebraCoefficient

/-! # Sub- and supercritical Hopf points of the VSM on a line: the rotated frame

Part `Rotated` of the proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`. Sections:
the rotated frame; the critical pair and the first Lyapunov coefficient at every angle.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.

Results
* `rotC` — **The current components rotated by `θ`**:
  `(v₀, v₁, cos θ v₂ − sin θ v₃, sin θ v₂ + cos θ v₃)`, the grid-frame reading of a vector of the
  frame rotated by `θ`.
* `rotC_zero` — `rotC 0 v = v`
* `angleZeroQ` — **The critical right eigenvector** at the frequency `ω` (`a = E/M`, `d = D/M`,
  `κ = Q/M`, `σ = R/L`, `w = ω₀`): `q = (aw, iωaw, w(κ + ω² − iωd), (σ + iω)(κ + ω² − iωd))`, on the
  slice `δ* = 0` and, at every angle, in the frame rotated with `δ*` (`Line.VSM.Model.critQ`).
* `angleZeroLeft` — The unnormalised left eigenvector `p̃ = ((d − iω)P, P, a(σ − iω), aw)`,
  `P = −((σ − iω)² + w²)`.
* `angleZeroPairing` — The pairing `⟨p̃, q⟩ = 2aωw(ω(2σ + d) − i(σ² + w² − 2ω² + 2σd − κ))`.
* `angleZeroP` — **The critical left eigenvector**, `p = p̃ / conj⟨p̃, q⟩`, so that `⟨p, q⟩ = 1`.
* `Model.critQ` — **The critical right eigenvector at every operating angle**: the vector
  `angleZeroQ` of the frame rotated with the angle `δ*`, read in the grid frame (`rotC`); `κ = Q/M`.
* `Model.critP` — **The critical left eigenvector at every operating angle** (`⟨p, q⟩ = 1`).
* `Model.angleShift` — **The angle term** `t = (ω₀ P_ref − σ Q)/M` (`σ = R/L`;
  `t = E V sin δ*/(L M)` at a balanced point, `Line.VSM.Model.angleShift_eq`).
* `Model.angleShift_eq` — **The angle term is `E V sin δ*/(L M)`** at a balanced physical model.
* `model_coeff3_pos` — A physical model has a positive cubic coefficient `a₃ > 0`.
* `Model.isCriticalPair_crit` — **The critical pair at every operating angle**: at a frequency
  `ω > 0` with `ω² = a₁/a₃`, (`Model.critQ`, `Model.critP`) is a critical pair of every balanced
  physical model on the Hopf boundary (the rotated frame,
  `NormalForm.LyapunovCoefficient.isCriticalPair_conj`).
* `Model.firstLyapunov_crit` — **The first Lyapunov coefficient at every operating angle in closed
  form**: for every balanced physical model on the Hopf boundary with `a₀ > 0` and its frequency `ω`
  (`ω² = a₁/a₃`), `ℓ₁ = −a² d σ (4ω²a₀𝔅_Q + t(2(d + σ)ω² − t)𝔊)/((2σ + d)⁴ ω a₀ |r(iω)|² |r(2iω)|²)`
  at (`Model.critQ`, `Model.critP`), `𝔅_Q = bautinFormQ`, `𝔊 = bautinCorr` at
  `(d, σ, ω₀, κ) = (D/M, R/L, ω₀, Q/M)`, `t = Model.angleShift`.
* `Model.sign_firstLyapunov_crit` — **The symbolic boundary between sub- and supercritical Hopf
  points at every operating angle**: for every critical pair of a balanced physical model on the
  Hopf boundary with `a₁, a₀ > 0`, `sign ℓ₁ = −sign 𝔅_δ(D/M, R/L, ω₀, Q/M, t)` (`bautinFormAngle`,
  `t = Model.angleShift = E V sin δ*/(L M)`).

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

/-! ## The rotated frame -/

/-- The rotation of the current components by `θ`. -/
private def rotMat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ]

@[tmio M, powerlib_domain] private theorem rotMat_inv (θ : ℝ) (x : State 4) :
    Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat θ)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat (-θ)) x) = x := by
  ext i
  fin_cases i <;> simp [Dynamics.toEuclideanCLM_apply, Fin.sum_univ_four, rotMat, Real.cos_neg,
    Real.sin_neg]
  · linear_combination (x 2) * Real.cos_sq_add_sin_sq θ
  · linear_combination (x 3) * Real.cos_sq_add_sin_sq θ

/-- The rotation as a linear isomorphism (grid frame to the frame rotated by `θ`). -/
private def rotE (θ : ℝ) : State 4 ≃L[ℝ] State 4 :=
  ContinuousLinearEquiv.equivOfInverse (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat (-θ)))
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat θ)) (rotMat_inv θ)
    (fun x => by simpa using rotMat_inv (-θ) x)

/-- **The current components rotated by `θ`**: `(v₀, v₁, cos θ v₂ − sin θ v₃,
sin θ v₂ + cos θ v₃)`, the grid-frame reading of a vector of the frame rotated by `θ`. -/
def rotC (θ : ℝ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![v 0, v 1, (Real.cos θ : ℂ) * v 2 - (Real.sin θ : ℂ) * v 3,
    (Real.sin θ : ℂ) * v 2 + (Real.cos θ : ℂ) * v 3]

@[tmio M, powerlib_domain] theorem rotC_zero (v : Fin 4 → ℂ) : rotC 0 v = v := by
  ext i
  fin_cases i <;> simp [rotC]

@[tmio M, powerlib_domain] private theorem rotE_symm_mulVec (θ : ℝ) (v : Fin 4 → ℂ) :
    cmat ((rotE θ).symm : State 4 →L[ℝ] State 4) *ᵥ v = rotC θ v := by
  rw [show ((rotE θ).symm : State 4 →L[ℝ] State 4) =
    Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat θ) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

@[tmio M, powerlib_domain] private theorem rotE_transpose_mulVec (θ : ℝ) (v : Fin 4 → ℂ) :
    (cmat (rotE θ : State 4 →L[ℝ] State 4))ᵀ *ᵥ v = rotC θ v := by
  rw [show (rotE θ : State 4 →L[ℝ] State 4) =
    Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (rotMat (-θ)) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cos_neg,
    Real.sin_neg]
  ring

@[tmio M, powerlib_domain] private theorem rotE_mul_symm (θ : ℝ) :
    cmat (rotE θ : State 4 →L[ℝ] State 4) * cmat ((rotE θ).symm : State 4 →L[ℝ] State 4) = 1 := by
  rw [← cmat_comp, (rotE θ).coe_comp_coe_symm, cmat_id]

/-- **The derivatives in the rotated frame**: in the frame rotated with the operating angle
(`rotE`), the Jacobian, the second and the third derivative of a physical balanced model are the
patterns of the angle `0` with `κ = Q/M` and `ν = P_ref/M`. -/
@[tmio M, powerlib_domain] private theorem rot_data {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) :
    jacobianC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 =
        zkJ ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.D / m.g.M : ℝ) : ℂ)
          ((m.Q / m.g.M : ℝ) : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) ∧
      (∀ u v, bilinC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 u v =
        zkBil ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.Pref / m.g.M : ℝ) : ℂ)
          u v) ∧
      (∀ u v z, trilinC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 u v z =
        zkTri ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ) ((m.Q / m.g.M : ℝ) : ℂ)
          u v z) := by
  have hL : m.g.L ≠ 0 := hp.1.L.ne'
  have hcsC := Complex.cos_sq_add_sin_sq (m.δ : ℂ)
  have hT : cmat (rotE m.δ : State 4 →L[ℝ] State 4) =
      (rotMat (-m.δ)).map (fun x => (x : ℂ)) := cmat_toEuclideanCLM _
  have hS : cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) =
      (rotMat m.δ).map (fun x => (x : ℂ)) := cmat_toEuclideanCLM _
  have hinv : ∀ u : Fin 4 → ℂ, cmat (rotE m.δ : State 4 →L[ℝ] State 4) *ᵥ
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, rotE_mul_symm, Matrix.one_mulVec]
  obtain ⟨p0, p2, p3⟩ := model_point m
  have hP : m.g.E * (Real.cos m.δ * (m.g.is m.δ).re + Real.sin m.δ * (m.g.is m.δ).im) =
      m.g.Pref := by
    rw [← hb]; simp only [Network.qssPower, Network.power_eq]
  have hQ : m.g.E * (Real.sin m.δ * (m.g.is m.δ).re - Real.cos m.δ * (m.g.is m.δ).im) = m.Q := by
    simp only [Model.Q, Network.qssReactive, Network.reactive_eq]
  refine ⟨?_, fun u v => ?_, fun u v z => ?_⟩
  · have h := jacobianC_conj (rotE m.δ) m.field 0
    rw [map_zero] at h
    rw [h, Model.jacobianC_field, hT, hS, m.jac_eq hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zkJ, rotMat, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 | linear_combination (-((m.g.E : ℂ) / m.g.M)) * hcsC |
      linear_combination (-((m.g.R : ℂ) / m.g.L)) * hcsC | linear_combination (m.g.ω0 : ℂ) * hcsC |
      linear_combination ((m.g.E : ℂ) / m.g.L) * hcsC | linear_combination (-(m.g.ω0 : ℂ)) * hcsC
  · have h := bilinC_conj (rotE m.δ) m.field 0
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ u)
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ v)
    rw [hinv, hinv, map_zero] at h
    rw [h, rotE_symm_mulVec, rotE_symm_mulVec, model_bilinC, bilinC_field_eq, hT, p0, p2, p3,
      Network.power_eq, hP]
    ext k
    fin_cases k <;> simp [zkBil, rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 |
      linear_combination (-((m.g.E : ℂ) / m.g.M) * (u 0 * v 3 + u 3 * v 0)) * hcsC |
      linear_combination (-((m.g.E : ℂ) / m.g.L) * (u 0 * v 0)) * hcsC
  · have h := trilinC_conj (rotE m.δ) m.field 0
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ u)
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ v)
      (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4) *ᵥ z)
    rw [hinv, hinv, hinv, map_zero] at h
    rw [h, rotE_symm_mulVec, rotE_symm_mulVec, rotE_symm_mulVec, model_trilinC, trilinC_field_eq,
      hT, p0, p2, p3, Network.reactive_eq, hQ]
    ext k
    fin_cases k <;> simp [zkTri, rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 |
      linear_combination ((m.g.E : ℂ) / m.g.M * (u 0 * v 0 * z 2 + u 0 * v 2 * z 0 +
        u 2 * v 0 * z 0)) * hcsC |
      linear_combination (-((m.g.E : ℂ) / m.g.L) * (u 0 * v 0 * z 0)) * hcsC

/-! ## The critical pair and the first Lyapunov coefficient at every angle -/

/-- **The critical right eigenvector** at the frequency `ω` (`a = E/M`, `d = D/M`, `κ = Q/M`,
`σ = R/L`, `w = ω₀`): `q = (aw, iωaw, w(κ + ω² − iωd), (σ + iω)(κ + ω² − iωd))`, on the slice
`δ* = 0` and, at every angle, in the frame rotated with `δ*` (`Line.VSM.Model.critQ`). -/
def angleZeroQ (a d κ σ w ω : ℝ) : Fin 4 → ℂ :=
  ![a * w, I * ω * a * w, w * (κ + ω ^ 2 - I * ω * d), (σ + I * ω) * (κ + ω ^ 2 - I * ω * d)]

/-- The unnormalised left eigenvector `p̃ = ((d − iω)P, P, a(σ − iω), aw)`,
`P = −((σ − iω)² + w²)`. -/
def angleZeroLeft (a d σ w ω : ℝ) : Fin 4 → ℂ :=
  ![(d - I * ω) * -((σ - I * ω) ^ 2 + w ^ 2), -((σ - I * ω) ^ 2 + w ^ 2), a * (σ - I * ω), a * w]

/-- The pairing `⟨p̃, q⟩ = 2aωw(ω(2σ + d) − i(σ² + w² − 2ω² + 2σd − κ))`. -/
def angleZeroPairing (a d κ σ w ω : ℝ) : ℂ :=
  2 * a * ω * w * (ω * (2 * σ + d) - I * (σ ^ 2 + w ^ 2 - 2 * ω ^ 2 + 2 * σ * d - κ))

/-- **The critical left eigenvector**, `p = p̃ / conj⟨p̃, q⟩`, so that `⟨p, q⟩ = 1`. -/
def angleZeroP (a d κ σ w ω : ℝ) : Fin 4 → ℂ :=
  (starRingEnd ℂ (angleZeroPairing a d κ σ w ω))⁻¹ • angleZeroLeft a d σ w ω

/-- **The critical right eigenvector at every operating angle**: the vector `angleZeroQ` of the
frame rotated with the angle `δ*`, read in the grid frame (`rotC`); `κ = Q/M`. -/
def Model.critQ (m : Model) (ω : ℝ) : Fin 4 → ℂ :=
  rotC m.δ (angleZeroQ (m.g.E / m.g.M) (m.g.D / m.g.M) (m.Q / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω)

/-- **The critical left eigenvector at every operating angle** (`⟨p, q⟩ = 1`). -/
def Model.critP (m : Model) (ω : ℝ) : Fin 4 → ℂ :=
  rotC m.δ (angleZeroP (m.g.E / m.g.M) (m.g.D / m.g.M) (m.Q / m.g.M) (m.g.R / m.g.L) m.g.ω0 ω)

/-- **The angle term** `t = (ω₀ P_ref − σ Q)/M` (`σ = R/L`; `t = E V sin δ*/(L M)` at a balanced
point, `Line.VSM.Model.angleShift_eq`). -/
def Model.angleShift (m : Model) : ℝ := (m.g.Pref * m.g.ω0 - m.Q * (m.g.R / m.g.L)) / m.g.M

/-- **The angle term is `E V sin δ*/(L M)`** at a balanced physical model. Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem Model.angleShift_eq {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) :
    m.angleShift = m.g.E * m.g.V * Real.sin m.δ / (m.g.L * m.g.M) := by
  have hZ := hp.1.absSq_pos.ne'
  have hL := hp.1.L.ne'
  have hM := hp.2.1.ne'
  have hZ' : m.g.ω0 ^ 2 * m.g.L ^ 2 + m.g.R ^ 2 ≠ 0 := by
    have h : m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 ≠ 0 := hZ
    rwa [show m.g.ω0 ^ 2 * m.g.L ^ 2 + m.g.R ^ 2 = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 by ring]
  rw [Model.angleShift, ← hb, Model.Q, Network.qssPower_eq _ hZ, Network.qssReactive_eq _ hZ]
  simp only [Network.absSq, Network.X]
  field_simp
  linear_combination (m.g.E * m.g.V * Real.sin m.δ) * mul_inv_cancel₀ hZ'

@[tmio M, powerlib_domain] private theorem model_equilibrium {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) : m.field 0 = 0 := by
  have h := (m.field_point_eq_zero_iff hp.2.1.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mpr hb
  simpa [Model.field] using h

/-- A physical model has a positive cubic coefficient `a₃ > 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem model_coeff3_pos {m : Model} (hp : Meets m .physical) :
    0 < m.g.coeff3 := by
  have hR : 0 ≤ m.g.R := hp.1.R
  have hL : 0 < m.g.L := hp.1.L
  have hM : 0 < m.g.M := hp.2.1
  have hD : 0 < m.g.D := hp.2.2
  rw [(m.coeff_atoms hL.ne').1]
  positivity

/-- **The critical pair at every operating angle**: at a frequency `ω > 0` with `ω² = a₁/a₃`,
(`Model.critQ`, `Model.critP`) is a critical pair of every balanced physical model on the Hopf
boundary (the rotated frame, `NormalForm.LyapunovCoefficient.isCriticalPair_conj`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.isCriticalPair_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q) (hω : 0 < ω)
    (hω2 : ω ^ 2 = m.g.coeff1 m.Q / m.g.coeff3) :
    IsCriticalPair m.field 0 ω (m.critQ ω) (m.critP ω) := by
  have hR := Model.R_pos_of_boundary hp hH
  obtain ⟨h1, h2⟩ := Model.freq_relations_of_boundary hp hH hω2
  obtain ⟨hJ, -, -⟩ := rot_data hp hb
  have hE := hp.1.E
  have hL := hp.1.L
  have hM := hp.2.1
  have hD := hp.2.2
  have hf : (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 = 0 := by
    simp [model_equilibrium hp hb]
  have hc := zk_isCriticalPair (by positivity) hp.1.ω0 hω (by positivity) (by positivity) h1 h2 hf
    hJ
  have h := isCriticalPair_conj (rotE m.δ).symm hc
  have e : (fun z => (rotE m.δ).symm ((fun z => rotE m.δ (m.field ((rotE m.δ).symm z)))
      ((rotE m.δ).symm.symm z))) = m.field := by
    funext z
    simp
  rw [e, map_zero, rotE_symm_mulVec, ContinuousLinearEquiv.symm_symm, rotE_transpose_mulVec] at h
  exact h

/-- **The first Lyapunov coefficient at every operating angle in closed form**: for every balanced
physical model on the Hopf boundary with `a₀ > 0` and its frequency `ω` (`ω² = a₁/a₃`),
`ℓ₁ = −a² d σ (4ω²a₀𝔅_Q + t(2(d + σ)ω² − t)𝔊)/((2σ + d)⁴ ω a₀ |r(iω)|² |r(2iω)|²)` at
(`Model.critQ`, `Model.critP`), `𝔅_Q = bautinFormQ`, `𝔊 = bautinCorr` at
`(d, σ, ω₀, κ) = (D/M, R/L, ω₀, Q/M)`, `t = Model.angleShift`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.firstLyapunov_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (h0 : 0 < m.g.coeff0 m.Q) (hω : 0 < ω) (hω2 : ω ^ 2 = m.g.coeff1 m.Q / m.g.coeff3) :
    firstLyapunov m.field 0 ω (m.critQ ω) (m.critP ω) =
      -((m.g.E / m.g.M) ^ 2 * (m.g.D / m.g.M) * (m.g.R / m.g.L) /
          ((2 * (m.g.R / m.g.L) + m.g.D / m.g.M) ^ 4 * ω * m.g.coeff0 m.Q *
            angleZeroR1 (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) ω *
            angleZeroR2 (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) ω)) *
        (4 * ω ^ 2 * m.g.coeff0 m.Q *
            bautinFormQ (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) +
          m.angleShift * (2 * (m.g.D / m.g.M + m.g.R / m.g.L) * ω ^ 2 - m.angleShift) *
            bautinCorr (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)) := by
  have hR := Model.R_pos_of_boundary hp hH
  obtain ⟨h1, h2⟩ := Model.freq_relations_of_boundary hp hH hω2
  obtain ⟨hJ, hB, hC⟩ := rot_data hp hb
  have hE := hp.1.E
  have hL := hp.1.L
  have hM := hp.2.1
  have hD := hp.2.2
  have ha0 := (m.coeff_atoms hL.ne').2.2.2
  have ht : m.angleShift = m.g.Pref / m.g.M * m.g.ω0 - m.Q / m.g.M * (m.g.R / m.g.L) := by
    unfold Model.angleShift; ring
  rw [← firstLyapunov_conj (rotE m.δ) m.field 0 ω (m.critQ ω) (m.critP ω), map_zero]
  have hq : cmat (rotE m.δ : State 4 →L[ℝ] State 4) *ᵥ m.critQ ω =
      zkQC ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.D / m.g.M : ℝ) : ℂ) ((m.Q / m.g.M : ℝ) : ℂ)
        ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I := by
    rw [Model.critQ, ← rotE_symm_mulVec, Matrix.mulVec_mulVec, rotE_mul_symm, Matrix.one_mulVec]
    rfl
  have hp' : (cmat ((rotE m.δ).symm : State 4 →L[ℝ] State 4))ᵀ *ᵥ m.critP ω =
      (starRingEnd ℂ (zkCC ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.D / m.g.M : ℝ) : ℂ)
        ((m.Q / m.g.M : ℝ) : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I))⁻¹ •
        zkLC ((m.g.E / m.g.M : ℝ) : ℂ) ((m.g.D / m.g.M : ℝ) : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ)
          (m.g.ω0 : ℂ) (ω : ℂ) I := by
    rw [Model.critP, ← rotE_transpose_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      rotE_mul_symm, Matrix.transpose_one, Matrix.one_mulVec]
    rfl
  rw [hq, hp', zk_firstLyapunov (by positivity) (by positivity) (by positivity) hp.1.ω0 hω
    (by rwa [ha0] at h0) h1 h2 hJ hB hC, ha0, ht]

/-- **The symbolic boundary between sub- and supercritical Hopf points at every operating
angle**: for every critical pair of a balanced physical model on the Hopf boundary with
`a₁, a₀ > 0`, `sign ℓ₁ = −sign 𝔅_δ(D/M, R/L, ω₀, Q/M, t)` (`bautinFormAngle`,
`t = Model.angleShift = E V sin δ*/(L M)`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sign_firstLyapunov_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    {q p : Fin 4 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p) :
    SignType.sign (firstLyapunov m.field 0 ω q p) =
      -SignType.sign (bautinFormAngle (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M)
        m.angleShift) := by
  have h3 := model_coeff3_pos hp
  have hω := hcp.freq_pos
  have hω2 := m.sq_freq_of_isCriticalPair h3.ne' hcp
  have hR := Model.R_pos_of_boundary hp hH
  obtain ⟨e1, e2⟩ := Model.freq_relations_of_boundary hp hH hω2
  have hE := hp.1.E
  have hL := hp.1.L
  have hM := hp.2.1
  have hD := hp.2.2
  have ha0 := (m.coeff_atoms hL.ne').2.2.2
  rw [m.sign_firstLyapunov_eq_of_boundary h3 h1 h0 hH (Model.isCriticalPair_crit hp hb hH hω hω2)
    hcp, Model.firstLyapunov_crit hp hb hH h0 hω hω2,
    bautinFormAngle_eq e1 (show m.g.coeff0 m.Q = _ by rw [ha0]; linear_combination e2)]
  have hpos : 0 < (m.g.E / m.g.M) ^ 2 * (m.g.D / m.g.M) * (m.g.R / m.g.L) /
      ((2 * (m.g.R / m.g.L) + m.g.D / m.g.M) ^ 4 * ω * m.g.coeff0 m.Q *
        angleZeroR1 (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) ω *
        angleZeroR2 (m.g.D / m.g.M) (m.g.R / m.g.L) m.g.ω0 (m.Q / m.g.M) ω) := by
    unfold angleZeroR1 angleZeroR2
    positivity
  have h3' : 0 < (2 * (m.g.R / m.g.L) + m.g.D / m.g.M) ^ 3 := by positivity
  rw [sign_mul, sign_neg (neg_lt_zero.mpr hpos), neg_one_mul, sign_mul, sign_pos h3', one_mul]

end VSM
end powerlib.GFM.Line
