import theorem.GridTiedConverter.GFM.HopfLinePSCBautinFirstLyapunov

/-! # Hopf and fold points of power synchronization on a dynamic line: the rotated frame

Part `BautinRotation` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`. Sections:
the rotated frame; the critical pair and the first Lyapunov coefficient at every angle; connection
conclusions at every operating angle.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `rotC` — **The current components rotated by `θ`**:
  `(v₀, cos θ v₁ − sin θ v₂, sin θ v₁ + cos θ v₂)`, the grid-frame reading of a vector of the frame
  rotated by `θ`.
* `critVecQ` — **The critical right eigenvector of the rotated frame** at the frequency `ω`
  (`b = E/L`, `σ = R/L`, `w = ω₀`): `q = ((σ + iω)² + w², bw, b(σ + iω))`.
* `critVecL` — The unnormalised left eigenvector `p̃ = (bw, (σ − iω)(−iω − κ), w(−iω − κ))`.
* `critPairing` — The pairing `⟨p̃, q⟩ = 2bwω(i(2σ − κ) − ω)`.
* `Model.critQ` — **The critical right eigenvector at every operating angle**: `critVecQ` of the
  frame rotated with the angle `δ*`, read in the grid frame (`rotC`).
* `Model.critP` — **The critical left eigenvector at every operating angle** (`⟨p, q⟩ = 1`;
  `κ = K_p Q`).
* `Model.angleShift` — **The angle term** `t = K_p (ω₀ P_ref − σ Q)` (`σ = R/L`;
  `t = K_p E V sin δ*/L` at a balanced point, `Line.PSC.Model.angleShift_eq`).
* `Model.angleShift_eq` — **The angle term is `K_p E V sin δ*/L`** at a balanced physical model.
* `Model.isCriticalPair_crit` — **The critical pair at every operating angle**: at a frequency
  `ω > 0` with `ω² = a₁`, (`Model.critQ`, `Model.critP`) is a critical pair of every balanced
  physical model on the Hopf boundary (the rotated frame,
  `NormalForm.LyapunovCoefficient.isCriticalPair_conj`).
* `Model.firstLyapunov_crit` — **The first Lyapunov coefficient at every operating angle in closed
  form**: for every balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and its frequency
  `ω` (`ω² = a₁`), at (`Model.critQ`, `Model.critP`),
  `ℓ₁ = −4σ³(κ² + ω²) 𝔅_P(κ, σ, ω₀, t)/(ω³ ω₀² a₂ (a₂² + ω²)(a₂² + 4ω²))`, `σ = R/L`, `κ = K_p Q`,
  `a₂ = 2σ − κ`, `t = Model.angleShift`.
* `Model.sign_firstLyapunov_crit` — **The symbolic boundary between sub- and supercritical Hopf
  points at every operating angle**: for every critical pair of a balanced physical model on the
  Hopf boundary with `a₁, a₀ > 0`, `sign ℓ₁ = −sign 𝔅_P(K_p Q, R/L, ω₀, t)` (`bautinForm`,
  `t = Model.angleShift = K_p E V sin δ*/L`).
* `mem_den_locallyAsymptoticallyStable_of_bautinForm_pos` — **Supercritical points at every
  operating angle**: every balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and
  `𝔅_P(K_p Q, R/L, ω₀, t) > 0` is locally asymptotically stable
  (`mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`).
* `mem_den_unstable_of_bautinForm_neg` — **Subcritical points at every operating angle**: every
  balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and `𝔅_P(K_p Q, R/L, ω₀, t) < 0` is
  unstable (`mem_den_unstable_of_firstLyapunov_pos`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
open Internal

/-! ## The rotated frame -/

/-- **The rotation of the current components by `θ`**, `[[1, 0, 0], [0, cos θ, −sin θ],
[0, sin θ, cos θ]]`. -/
def rotMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- The rotation by `−θ` is inverted by the rotation by `θ`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem rotMat_inv (θ : ℝ) (x : State 3) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat θ)
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat (-θ)) x) = x := by
  ext i
  fin_cases i <;> simp [Dynamics.toEuclideanCLM_apply, Fin.sum_univ_three, rotMat, Real.cos_neg,
    Real.sin_neg]
  · linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
  · linear_combination (x 2) * Real.cos_sq_add_sin_sq θ

/-- The rotation as a linear isomorphism (grid frame to the frame rotated by `θ`). -/
private def rotE (θ : ℝ) : State 3 ≃L[ℝ] State 3 :=
  ContinuousLinearEquiv.equivOfInverse (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat (-θ)))
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat θ)) (rotMat_inv θ)
    (fun x => by simpa using rotMat_inv (-θ) x)

/-- **The current components rotated by `θ`**: `(v₀, cos θ v₁ − sin θ v₂, sin θ v₁ + cos θ v₂)`,
the grid-frame reading of a vector of the frame rotated by `θ`. -/
def rotC (θ : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 0, (Real.cos θ : ℂ) * v 1 - (Real.sin θ : ℂ) * v 2,
    (Real.sin θ : ℂ) * v 1 + (Real.cos θ : ℂ) * v 2]

@[tmio M, powerlib_domain] private theorem rotE_symm_mulVec (θ : ℝ) (v : Fin 3 → ℂ) :
    cmat ((rotE θ).symm : State 3 →L[ℝ] State 3) *ᵥ v = rotC θ v := by
  rw [show ((rotE θ).symm : State 3 →L[ℝ] State 3) =
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat θ) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

@[tmio M, powerlib_domain] private theorem rotE_transpose_mulVec (θ : ℝ) (v : Fin 3 → ℂ) :
    (cmat (rotE θ : State 3 →L[ℝ] State 3))ᵀ *ᵥ v = rotC θ v := by
  rw [show (rotE θ : State 3 →L[ℝ] State 3) =
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotMat (-θ)) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Real.cos_neg, Real.sin_neg]
  ring

@[tmio M, powerlib_domain] private theorem rotE_mul_symm (θ : ℝ) :
    cmat (rotE θ : State 3 →L[ℝ] State 3) * cmat ((rotE θ).symm : State 3 →L[ℝ] State 3) = 1 := by
  rw [← cmat_comp, (rotE θ).coe_comp_coe_symm, cmat_id]

/-- **The derivatives in the rotated frame**: in the frame rotated with the operating angle
(`rotE`), the Jacobian, the second and the third derivative of a physical balanced model are the
patterns of the angle `0` with `G = K_p E`, `B = E/L`, `K = K_p Q`, `N = K_p P_ref`. -/
@[tmio M, powerlib_domain] private theorem rot_data {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) :
    jacobianC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 =
        pcJ ((m.g.Kp * m.g.E : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.Kp * m.Q : ℝ) : ℂ)
          ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) ∧
      (∀ u v, bilinC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 u v =
        pcBil ((m.g.Kp * m.g.E : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ)
          ((m.g.Kp * m.g.Pref : ℝ) : ℂ) u v) ∧
      (∀ u v z, trilinC (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 u v z =
        pcTri ((m.g.Kp * m.g.E : ℝ) : ℂ) ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.Kp * m.Q : ℝ) : ℂ)
          u v z) := by
  have hL : m.g.L ≠ 0 := hp.1.L.ne'
  have hcsC := Complex.cos_sq_add_sin_sq (m.δ : ℂ)
  have hT : cmat (rotE m.δ : State 3 →L[ℝ] State 3) =
      (rotMat (-m.δ)).map (fun x => (x : ℂ)) := cmat_toEuclideanCLM _
  have hS : cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) =
      (rotMat m.δ).map (fun x => (x : ℂ)) := cmat_toEuclideanCLM _
  have hinv : ∀ u : Fin 3 → ℂ, cmat (rotE m.δ : State 3 →L[ℝ] State 3) *ᵥ
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, rotE_mul_symm, Matrix.one_mulVec]
  have hP : m.g.qssPower m.δ = m.g.Pref := hb
  refine ⟨?_, fun u v => ?_, fun u v z => ?_⟩
  · have h := jacobianC_conj (rotE m.δ) m.field 0
    rw [map_zero] at h
    rw [h, Model.jacobianC_field, hT, hS, m.jac_eq hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pcJ, rotMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 |
      linear_combination (-((m.g.Kp : ℂ) * m.g.E)) * hcsC |
      linear_combination (-((m.g.R : ℂ) / m.g.L)) * hcsC | linear_combination (m.g.ω0 : ℂ) * hcsC |
      linear_combination ((m.g.E : ℂ) / m.g.L) * hcsC | linear_combination (-(m.g.ω0 : ℂ)) * hcsC
  · have h := bilinC_conj (rotE m.δ) m.field 0
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ u)
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ v)
    rw [hinv, hinv, map_zero] at h
    rw [h, rotE_symm_mulVec, rotE_symm_mulVec, Model.bilinC_field, hT, hP]
    ext k
    fin_cases k <;> simp [pcBil, rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 |
      linear_combination (-((m.g.Kp : ℂ) * m.g.E) * (u 0 * v 2 + u 2 * v 0)) * hcsC |
      linear_combination (-((m.g.E : ℂ) / m.g.L) * (u 0 * v 0)) * hcsC
  · have h := trilinC_conj (rotE m.δ) m.field 0
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ u)
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ v)
      (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3) *ᵥ z)
    rw [hinv, hinv, hinv, map_zero] at h
    rw [h, rotE_symm_mulVec, rotE_symm_mulVec, rotE_symm_mulVec, Model.trilinC_field, hT]
    ext k
    fin_cases k <;> simp [pcTri, rotC, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.cos_neg, Real.sin_neg]
    all_goals first | ring1 |
      linear_combination ((m.g.Kp : ℂ) * m.g.E * (u 0 * v 0 * z 1 + u 0 * v 1 * z 0 +
        u 1 * v 0 * z 0)) * hcsC |
      linear_combination (-((m.g.E : ℂ) / m.g.L) * (u 0 * v 0 * z 0)) * hcsC

/-! ## The critical pair and the first Lyapunov coefficient at every angle -/

/-- **The critical right eigenvector of the rotated frame** at the frequency `ω` (`b = E/L`,
`σ = R/L`, `w = ω₀`): `q = ((σ + iω)² + w², bw, b(σ + iω))`. -/
def critVecQ (b σ w ω : ℝ) : Fin 3 → ℂ :=
  ![(σ + I * ω) ^ 2 + w ^ 2, b * w, b * (σ + I * ω)]

/-- The unnormalised left eigenvector `p̃ = (bw, (σ − iω)(−iω − κ), w(−iω − κ))`. -/
def critVecL (b κ σ w ω : ℝ) : Fin 3 → ℂ :=
  ![b * w, (σ - I * ω) * (-(I * ω) - κ), w * (-(I * ω) - κ)]

/-- The pairing `⟨p̃, q⟩ = 2bwω(i(2σ − κ) − ω)`. -/
def critPairing (b κ σ w ω : ℝ) : ℂ := 2 * b * w * ω * (I * (2 * σ - κ) - ω)

/-- **The critical right eigenvector at every operating angle**: `critVecQ` of the frame rotated
with the angle `δ*`, read in the grid frame (`rotC`). -/
def Model.critQ (m : Model) (ω : ℝ) : Fin 3 → ℂ :=
  rotC m.δ (critVecQ (m.g.E / m.g.L) (m.g.R / m.g.L) m.g.ω0 ω)

/-- **The critical left eigenvector at every operating angle** (`⟨p, q⟩ = 1`; `κ = K_p Q`). -/
def Model.critP (m : Model) (ω : ℝ) : Fin 3 → ℂ :=
  rotC m.δ ((starRingEnd ℂ (critPairing (m.g.E / m.g.L) (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0
    ω))⁻¹ • critVecL (m.g.E / m.g.L) (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 ω)

/-- **The angle term** `t = K_p (ω₀ P_ref − σ Q)` (`σ = R/L`; `t = K_p E V sin δ*/L` at a balanced
point, `Line.PSC.Model.angleShift_eq`). -/
def Model.angleShift (m : Model) : ℝ :=
  m.g.ω0 * (m.g.Kp * m.g.Pref) - m.g.R / m.g.L * (m.g.Kp * m.Q)

/-- **The angle term is `K_p E V sin δ*/L`** at a balanced physical model. Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem Model.angleShift_eq {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) :
    m.angleShift = m.g.Kp * m.g.E * m.g.V * Real.sin m.δ / m.g.L := by
  have hZ := hp.1.absSq_pos.ne'
  have hL := hp.1.L.ne'
  have hZ' : m.g.ω0 ^ 2 * m.g.L ^ 2 + m.g.R ^ 2 ≠ 0 := by
    have h : m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 ≠ 0 := hZ
    rwa [show m.g.ω0 ^ 2 * m.g.L ^ 2 + m.g.R ^ 2 = m.g.R ^ 2 + (m.g.ω0 * m.g.L) ^ 2 by ring]
  rw [Model.angleShift, ← hb, Model.Q, Network.qssPower_eq _ hZ, Network.qssReactive_eq _ hZ]
  simp only [Network.absSq, Network.X]
  field_simp
  linear_combination (m.g.Kp * m.g.E * m.g.V * Real.sin m.δ) * mul_inv_cancel₀ hZ'

@[tmio M, powerlib_domain] private theorem model_equilibrium {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) : m.field 0 = 0 := by
  have h := (m.field_point_eq_zero_iff hp.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mpr hb
  simpa [Model.field] using h

/-- **The critical pair at every operating angle**: at a frequency `ω > 0` with `ω² = a₁`,
(`Model.critQ`, `Model.critP`) is a critical pair of every balanced physical model on the Hopf
boundary (the rotated frame, `NormalForm.LyapunovCoefficient.isCriticalPair_conj`). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.isCriticalPair_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q) (hω : 0 < ω)
    (hω2 : ω ^ 2 = m.g.coeff1 m.Q) :
    IsCriticalPair m.field 0 ω (m.critQ ω) (m.critP ω) := by
  obtain ⟨h1, h2⟩ := Model.freq_relations_of_boundary hp hH hω2
  obtain ⟨hJ, -, -⟩ := rot_data hp hb
  have hE := hp.1.E
  have hL := hp.1.L
  have hf : (fun z => rotE m.δ (m.field ((rotE m.δ).symm z))) 0 = 0 := by
    simp [model_equilibrium hp hb]
  have hc := pc_isCriticalPair (by positivity) hp.1.ω0 hω h1 h2 hf hJ
  have h := isCriticalPair_conj (rotE m.δ).symm hc
  have e : (fun z => (rotE m.δ).symm ((fun z => rotE m.δ (m.field ((rotE m.δ).symm z)))
      ((rotE m.δ).symm.symm z))) = m.field := by
    funext z
    simp
  rw [e, map_zero, rotE_symm_mulVec, ContinuousLinearEquiv.symm_symm, rotE_transpose_mulVec] at h
  exact h

/-- **The first Lyapunov coefficient at every operating angle in closed form**: for every
balanced physical model on the Hopf boundary with `a₁, a₀ > 0` and its frequency `ω`
(`ω² = a₁`), at (`Model.critQ`, `Model.critP`),
`ℓ₁ = −4σ³(κ² + ω²) 𝔅_P(κ, σ, ω₀, t)/(ω³ ω₀² a₂ (a₂² + ω²)(a₂² + 4ω²))`, `σ = R/L`,
`κ = K_p Q`, `a₂ = 2σ − κ`, `t = Model.angleShift`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.firstLyapunov_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q) (hω : 0 < ω)
    (hω2 : ω ^ 2 = m.g.coeff1 m.Q) :
    firstLyapunov m.field 0 ω (m.critQ ω) (m.critP ω) =
      -(4 * (m.g.R / m.g.L) ^ 3 * ((m.g.Kp * m.Q) ^ 2 + ω ^ 2) /
          (ω ^ 3 * m.g.ω0 ^ 2 * m.g.coeff2 m.Q * (m.g.coeff2 m.Q ^ 2 + ω ^ 2) *
            (m.g.coeff2 m.Q ^ 2 + 4 * ω ^ 2))) *
        bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift := by
  have hR := Model.R_pos_of_boundary hp hH
  obtain ⟨e1, e2⟩ := Model.freq_relations_of_boundary hp hH hω2
  obtain ⟨hJ, hB, hC⟩ := rot_data hp hb
  have hE := hp.1.E
  have hL := hp.1.L
  have ha2 := coeff2_pos_of_boundary h1 h0 hH
  have hc2 := (m.coeff_atoms hL.ne').1
  rw [hc2] at ha2 ⊢
  rw [← firstLyapunov_conj (rotE m.δ) m.field 0 ω (m.critQ ω) (m.critP ω), map_zero]
  have hq : cmat (rotE m.δ : State 3 →L[ℝ] State 3) *ᵥ m.critQ ω =
      pcQC ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I := by
    rw [Model.critQ, ← rotE_symm_mulVec, Matrix.mulVec_mulVec, rotE_mul_symm, Matrix.one_mulVec]
    rfl
  have hp' : (cmat ((rotE m.δ).symm : State 3 →L[ℝ] State 3))ᵀ *ᵥ m.critP ω =
      (starRingEnd ℂ (pcCC ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.Kp * m.Q : ℝ) : ℂ)
        ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I))⁻¹ •
        pcLC ((m.g.E / m.g.L : ℝ) : ℂ) ((m.g.Kp * m.Q : ℝ) : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ)
          (m.g.ω0 : ℂ) (ω : ℂ) I := by
    rw [Model.critP, ← rotE_transpose_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      rotE_mul_symm, Matrix.transpose_one, Matrix.one_mulVec]
    rfl
  rw [hq, hp']
  unfold Model.angleShift
  exact pc_firstLyapunov (by positivity) hp.1.ω0 hω ha2 e1 e2 hJ hB hC

/-- **The symbolic boundary between sub- and supercritical Hopf points at every operating
angle**: for every critical pair of a balanced physical model on the Hopf boundary with
`a₁, a₀ > 0`, `sign ℓ₁ = −sign 𝔅_P(K_p Q, R/L, ω₀, t)` (`bautinForm`,
`t = Model.angleShift = K_p E V sin δ*/L`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sign_firstLyapunov_crit {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    {q p : Fin 3 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p) :
    SignType.sign (firstLyapunov m.field 0 ω q p) =
      -SignType.sign (bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift) := by
  have hω := hcp.freq_pos
  have hω2 := m.sq_freq_of_isCriticalPair hcp
  have hR := Model.R_pos_of_boundary hp hH
  have hL := hp.1.L
  have ha2 := coeff2_pos_of_boundary h1 h0 hH
  rw [m.sign_firstLyapunov_eq_of_boundary h1 h0 hH (Model.isCriticalPair_crit hp hb hH hω hω2)
    hcp, Model.firstLyapunov_crit hp hb hH h1 h0 hω hω2]
  have hpos : 0 < 4 * (m.g.R / m.g.L) ^ 3 * ((m.g.Kp * m.Q) ^ 2 + ω ^ 2) /
      (ω ^ 3 * m.g.ω0 ^ 2 * m.g.coeff2 m.Q * (m.g.coeff2 m.Q ^ 2 + ω ^ 2) *
        (m.g.coeff2 m.Q ^ 2 + 4 * ω ^ 2)) := by
    have := hp.1.ω0
    positivity
  rw [sign_mul, sign_neg (neg_lt_zero.mpr hpos), neg_one_mul]

/-! ## Connection conclusions at every operating angle -/

/-- **Supercritical points at every operating angle**: every balanced physical model on the Hopf
boundary with `a₁, a₀ > 0` and `𝔅_P(K_p Q, R/L, ω₀, t) > 0` is locally asymptotically stable
(`mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_of_bautinForm_pos
    (m : Model) (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hB : 0 < bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  obtain ⟨q, p, hcp⟩ := m.exists_isCriticalPair_of_boundary hp hb h1 h0 hH
  have hs := Model.sign_firstLyapunov_crit hp hb hH h1 h0 hcp
  rw [sign_pos hB] at hs
  exact mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg _ h1 h0 hH hcp
    (sign_eq_neg_one_iff.mp hs)

/-- **Subcritical points at every operating angle**: every balanced physical model on the Hopf
boundary with `a₁, a₀ > 0` and `𝔅_P(K_p Q, R/L, ω₀, t) < 0` is unstable
(`mem_den_unstable_of_firstLyapunov_pos`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_bautinForm_neg (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hB : bautinForm (m.g.Kp * m.Q) (m.g.R / m.g.L) m.g.ω0 m.angleShift < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  obtain ⟨q, p, hcp⟩ := m.exists_isCriticalPair_of_boundary hp hb h1 h0 hH
  have hs := Model.sign_firstLyapunov_crit hp hb hH h1 h0 hcp
  rw [sign_neg hB, neg_neg] at hs
  exact mem_den_unstable_of_firstLyapunov_pos _ h1 h0 hH hcp (sign_eq_one_iff.mp hs)


end PSC
end powerlib.GFM.Line
