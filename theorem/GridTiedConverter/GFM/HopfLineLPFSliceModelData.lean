import theorem.GridTiedConverter.GFM.HopfLineLPFSliceAlgebra
import theorem.GridTiedConverter.GFM.HopfLineLPFModelDerivatives

/-! # The VSM with a power filter on the zero-current slice: the zero-current slice of the model

Part `ModelData` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`. Sections:
the zero-current slice of the model.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Model.OnSlice` — **The zero-current slice**: operating angle `δ* = 0` and grid voltage `V = E`,
  so that the operating current `i_s(0) = (E − V)/(R + jX)` vanishes (and balance forces
  `P_ref = 0`).
* `Internal.agMat` — The rotation of the current by `θ` with the scalings `a` (filtered power)
  and `b` (current).
* `Internal.agMat_inv` — `agMat a⁻¹ b⁻¹ (−θ)` inverts `agMat a b θ`.
* `Internal.agT` — The rotation-and-scaling as a linear isomorphism (grid frame to the rotated
  scaled frame).
* `angleRead` — **The rotated scaled reading of a vector**:
  `(v₀, v₁, a v₂, b (cos θ v₃ − sin θ v₄), b (sin θ v₃ + cos θ v₄))`.
* `Internal.agT_cmat`, `Internal.agT_symm_cmat`, `Internal.agT_transpose`,
  `Internal.agT_mul_symm`, `Internal.agT_symm_transpose` — the frame, its inverse and their
  transposes read a vector as `angleRead`; the frame times its inverse is the identity.
* `sliceScale` — **The slice scaling of a vector**: `(v₀, v₁, a v₂, b v₃, b v₄)`.
* `angleRead_zero` — **The slice reading is the rotated reading at the angle `0`**:
  `angleRead a b 0 = sliceScale a b`.
* `Internal.sl_is_zero` — `m.g.is m.δ = 0`
* `Internal.sl_data` — **The slice in the scaled coordinates**: for a physical model on the slice,
  in the coordinates `(δ, ω, P_f/M, (L/E) i_d, (L/E) i_q)` the Jacobian, the second and the third
  derivative at the operating point are the slice patterns with `d = D/M`, `c = ω_c`,
  `g = E²/(M L)`, `σ = R/L`, `w = ω₀`.
* `Internal.sliceScale_sliceScale` —
  `sliceScale a b (sliceScale a' b' v) = sliceScale (a * a') (b * b') v`
* `Internal.sliceScale_one` — `sliceScale 1 1 v = v`
* `Internal.sl_coeffs` — The quintic coefficients on the slice, in the slice atoms `d = D/M`,
  `c = ω_c`, `g = E²/(M L)`, `σ = R/L`, `w = ω₀` (`Q = 0`).
* `Internal.sl_hopf` — The Hopf relations of a slice model in the slice atoms.
* `Internal.sl_equilibrium` — At a balanced physical model the operating point is an equilibrium:
  the translated field vanishes at `0`.
* `Internal.sl_isUnit` — The determinants of the Jacobian and of `2iω − J` are units in the scaled
  coordinates.
* `Model.sliceQ` — **The critical right eigenvector of a slice model** at the frequency `ω`: the
  slice vector `Line.VSMLPF.sliceVecQ` (`d = D/M`, `σ = R/L`, `w = ω₀`) read in the model
  coordinates (`P_f = M y₂`, `i = (E/L) y`).
* `Model.sliceP` — **The critical left eigenvector of a slice model** at the frequency `ω`
  (`⟨p, q⟩ = 1`; `c = ω_c`).
* `Internal.sl_pos` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
namespace Internal
end Internal
open Internal

/-! ## The zero-current slice of the model -/

/-- **The zero-current slice**: operating angle `δ* = 0` and grid voltage `V = E`, so that the
operating current `i_s(0) = (E − V)/(R + jX)` vanishes (and balance forces `P_ref = 0`). -/
def Model.OnSlice (m : Model) : Prop := m.δ = 0 ∧ m.g.V = m.g.E

/-- The rotation of the current by `θ` with the scalings `a` (filtered power) and `b` (current). -/
def Internal.agMat (a b θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, a, 0, 0; 0, 0, 0, b * Real.cos θ, -(b * Real.sin θ);
    0, 0, 0, b * Real.sin θ, b * Real.cos θ]

/-- `agMat a⁻¹ b⁻¹ (−θ)` inverts `agMat a b θ`. -/
@[tmio M, powerlib_domain] theorem Internal.agMat_inv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (θ : ℝ) (x : State 5) :
    Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a b θ)
      (Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a⁻¹ b⁻¹ (-θ)) x) = x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i <;> simp [Dynamics.toEuclideanCLM_apply, Fin.sum_univ_five, agMat, Real.cos_neg,
    Real.sin_neg, ha]
  · field_simp
    linear_combination (x 3) * hcs
  · field_simp
    linear_combination (x 4) * hcs

/-- The rotation-and-scaling as a linear isomorphism (grid frame to the rotated scaled frame). -/
def Internal.agT (a b θ : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : State 5 ≃L[ℝ] State 5 :=
  ContinuousLinearEquiv.equivOfInverse (Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a b θ))
    (Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a⁻¹ b⁻¹ (-θ)))
    (fun x => by simpa using agMat_inv (inv_ne_zero ha) (inv_ne_zero hb) (-θ) x)
    (agMat_inv ha hb θ)

/-- **The rotated scaled reading of a vector**:
`(v₀, v₁, a v₂, b (cos θ v₃ − sin θ v₄), b (sin θ v₃ + cos θ v₄))`. -/
def angleRead (a b θ : ℝ) (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![v 0, v 1, a * v 2, b * ((Real.cos θ : ℂ) * v 3 - (Real.sin θ : ℂ) * v 4),
    b * ((Real.sin θ : ℂ) * v 3 + (Real.cos θ : ℂ) * v 4)]

/-- The frame `agT a b θ` reads a vector as `angleRead a b θ`. -/
@[tmio M, powerlib_domain] theorem Internal.agT_cmat {a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Fin 5 → ℂ) : cmat (agT a b θ ha hb : State 5 →L[ℝ] State 5) *ᵥ v = angleRead a b θ v := by
  rw [show (agT a b θ ha hb : State 5 →L[ℝ] State 5) =
    Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a b θ) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [angleRead, agMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- Its inverse reads a vector as `angleRead a⁻¹ b⁻¹ (−θ)`. -/
@[tmio M, powerlib_domain] theorem Internal.agT_symm_cmat {a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Fin 5 → ℂ) :
    cmat ((agT a b θ ha hb).symm : State 5 →L[ℝ] State 5) *ᵥ v = angleRead a⁻¹ b⁻¹ (-θ) v := by
  rw [show ((agT a b θ ha hb).symm : State 5 →L[ℝ] State 5) =
    Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a⁻¹ b⁻¹ (-θ)) from rfl,
    cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [angleRead, agMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- The transpose of the frame reads a vector as `angleRead a b (−θ)`. -/
@[tmio M, powerlib_domain] theorem Internal.agT_transpose {a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Fin 5 → ℂ) :
    (cmat (agT a b θ ha hb : State 5 →L[ℝ] State 5))ᵀ *ᵥ v = angleRead a b (-θ) v := by
  rw [show (agT a b θ ha hb : State 5 →L[ℝ] State 5) =
    Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a b θ) from rfl, cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [angleRead, agMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Real.cos_neg, Real.sin_neg] <;> ring

/-- The frame times its inverse is the identity. -/
@[tmio M, powerlib_domain] theorem Internal.agT_mul_symm {a b θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cmat (agT a b θ ha hb : State 5 →L[ℝ] State 5) *
      cmat ((agT a b θ ha hb).symm : State 5 →L[ℝ] State 5) = 1 := by
  rw [← cmat_comp, (agT a b θ ha hb).coe_comp_coe_symm, cmat_id]

/-- The transpose of the inverse frame reads a vector as `angleRead a⁻¹ b⁻¹ θ`. -/
@[tmio M, powerlib_domain] theorem Internal.agT_symm_transpose {a b θ : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (v : Fin 5 → ℂ) :
    (cmat ((agT a b θ ha hb).symm : State 5 →L[ℝ] State 5))ᵀ *ᵥ v = angleRead a⁻¹ b⁻¹ θ v := by
  rw [show ((agT a b θ ha hb).symm : State 5 →L[ℝ] State 5) =
    Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ) (agMat a⁻¹ b⁻¹ (-θ)) from rfl,
    cmat_toEuclideanCLM]
  ext i
  fin_cases i <;> simp [angleRead, agMat, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
    Real.cos_neg, Real.sin_neg] <;> ring

/-- **The slice scaling of a vector**: `(v₀, v₁, a v₂, b v₃, b v₄)`. -/
def sliceScale (a b : ℝ) (v : Fin 5 → ℂ) : Fin 5 → ℂ := ![v 0, v 1, a * v 2, b * v 3, b * v 4]

/-- **The slice reading is the rotated reading at the angle `0`**:
`angleRead a b 0 = sliceScale a b`. -/
@[tmio M, powerlib_domain] theorem angleRead_zero (a b : ℝ) : angleRead a b 0 = sliceScale a b := by
  funext v
  ext i
  fin_cases i <;> simp [angleRead, sliceScale]

@[tmio M, powerlib_domain] theorem Internal.sl_is_zero {m : Model} (hs : m.OnSlice) :
    m.g.is m.δ = 0 := by
  rw [hs.1, Network.is, hs.2]
  simp

/-- **The slice in the scaled coordinates**: for a physical model on the slice, in the coordinates
`(δ, ω, P_f/M, (L/E) i_d, (L/E) i_q)` the Jacobian, the second and the third derivative at the
operating point are the slice patterns with `d = D/M`, `c = ω_c`, `g = E²/(M L)`, `σ = R/L`,
`w = ω₀`. -/
@[tmio M, powerlib_domain] theorem Internal.sl_data {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice) :
    jacobianC (fun z => agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
        (div_ne_zero hp.1.L.ne' hp.1.E.ne') (m.field ((agT m.g.M⁻¹ (m.g.L / m.g.E) 0
          (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')).symm z))) 0 =
        slJ ((m.g.D / m.g.M : ℝ) : ℂ) (m.g.ωc : ℂ) ((m.g.E ^ 2 / (m.g.M * m.g.L) : ℝ) : ℂ)
          ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) ∧
      (∀ u v, bilinC (fun z => agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
        (div_ne_zero hp.1.L.ne' hp.1.E.ne') (m.field ((agT m.g.M⁻¹ (m.g.L / m.g.E) 0
          (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')).symm z))) 0 u v =
        slBil (m.g.ωc : ℂ) ((m.g.E ^ 2 / (m.g.M * m.g.L) : ℝ) : ℂ) u v) ∧
      (∀ u v z, trilinC (fun z => agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
        (div_ne_zero hp.1.L.ne' hp.1.E.ne') (m.field ((agT m.g.M⁻¹ (m.g.L / m.g.E) 0
          (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')).symm z))) 0 u v z =
        slTri (m.g.ωc : ℂ) ((m.g.E ^ 2 / (m.g.M * m.g.L) : ℝ) : ℂ) u v z) := by
  have hM := hp.2.1.ne'
  have hL := hp.1.L.ne'
  have hE := hp.1.E.ne'
  set T := agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hM) (div_ne_zero hL hE) with hTdef
  have hinv : ∀ u : Fin 5 → ℂ, cmat (T : State 5 →L[ℝ] State 5) *ᵥ
      (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, agT_mul_symm, Matrix.one_mulVec]
  have hi := sl_is_zero hs
  have hi0 : m.g.is 0 = 0 := by rw [← hs.1]; exact hi
  have hMc : (m.g.M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hLc : (m.g.L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hEc : (m.g.E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hX : (m.g.X : ℂ) = m.g.ω0 * m.g.L := by simp [Network.X]
  have p0 : m.point 0 = 0 := by simp [Model.point, qss, hs.1]
  have p3 : m.point 3 = 0 := by simp [Model.point, qss, hi]
  have p4 : m.point 4 = 0 := by simp [Model.point, qss, hi]
  have hB0 : ∀ u v, bilinC m.field 0 u v = ![0, 0, (m.g.ωc : ℂ) * m.g.E * (u 0 * v 4 + u 4 * v 0),
      -((m.g.E / m.g.L : ℝ) : ℂ) * (u 0 * v 0), 0] := fun u v => by
    rw [show bilinC m.field 0 = bilinC m.g.field m.point by unfold bilinC; rw [sl_model_hess],
      bilinC_field_eq, p0, p3, p4]
    ext k
    fin_cases k <;> simp [Network.power_eq]
  have hC0 : ∀ u v z, trilinC m.field 0 u v z = ![0, 0,
      -((m.g.ωc : ℂ) * m.g.E * (u 0 * v 0 * z 3 + u 0 * v 3 * z 0 + u 3 * v 0 * z 0)), 0,
      -((m.g.E / m.g.L : ℝ) : ℂ) * (u 0 * v 0 * z 0)] := fun u v z => by
    rw [show trilinC m.field 0 = trilinC m.g.field m.point by unfold trilinC; rw [sl_model_third],
      trilinC_field_eq, p0, p3, p4]
    ext k
    fin_cases k <;> simp [Network.reactive_eq]
  refine ⟨?_, fun u v => ?_, fun u v z => ?_⟩
  · have h := jacobianC_conj T m.field 0
    rw [map_zero] at h
    rw [h, Model.jacobianC_field, show (T : State 5 →L[ℝ] State 5) = Matrix.toEuclideanCLM
      (n := Fin 5) (𝕜 := ℝ) (agMat m.g.M⁻¹ (m.g.L / m.g.E) 0) from rfl,
      show (T.symm : State 5 →L[ℝ] State 5) = Matrix.toEuclideanCLM (n := Fin 5) (𝕜 := ℝ)
        (agMat m.g.M⁻¹⁻¹ (m.g.L / m.g.E)⁻¹ (-0)) from rfl, cmat_toEuclideanCLM,
        cmat_toEuclideanCLM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slJ, agMat, Matrix.mul_apply, Fin.sum_univ_five,
      Model.jac, jacobian, hi0, hs.1, Network.reactive_eq, hX]
    all_goals field_simp
  · have h := bilinC_conj T m.field 0 (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ u)
      (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ v)
    rw [hinv, hinv, map_zero] at h
    rw [h, agT_symm_cmat, agT_symm_cmat, hB0, agT_cmat, neg_zero, angleRead_zero,
      angleRead_zero]
    ext k
    fin_cases k <;> simp [slBil, sliceScale]
    all_goals field_simp
  · have h := trilinC_conj T m.field 0 (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ u)
      (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ v) (cmat (T.symm : State 5 →L[ℝ] State 5) *ᵥ z)
    rw [hinv, hinv, hinv, map_zero] at h
    rw [h, agT_symm_cmat, agT_symm_cmat, agT_symm_cmat, hC0, agT_cmat, neg_zero,
      angleRead_zero, angleRead_zero]
    ext k
    fin_cases k <;> simp [slTri, sliceScale]
    all_goals field_simp

@[tmio M, powerlib_domain] theorem Internal.sliceScale_sliceScale (a b a' b' : ℝ)
    (v : Fin 5 → ℂ) : sliceScale a b (sliceScale a' b' v) = sliceScale (a * a') (b * b') v := by
  ext i
  fin_cases i <;> simp [sliceScale] <;> ring

@[tmio M, powerlib_domain] theorem Internal.sliceScale_one (v : Fin 5 → ℂ) :
    sliceScale 1 1 v = v := by
  ext i
  fin_cases i <;> simp [sliceScale]

/-- The quintic coefficients on the slice, in the slice atoms `d = D/M`, `c = ω_c`,
`g = E²/(M L)`, `σ = R/L`, `w = ω₀` (`Q = 0`). -/
@[tmio M, powerlib_domain] theorem Internal.sl_coeffs {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice) :
    m.Q = 0 ∧
    m.g.coeff4 = m.g.ωc + m.g.D / m.g.M + 2 * (m.g.R / m.g.L) ∧
    m.g.coeff3 = (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 + 2 * (m.g.R / m.g.L) *
      (m.g.ωc + m.g.D / m.g.M) + m.g.ωc * (m.g.D / m.g.M) ∧
    m.g.coeff2 m.Q = 2 * m.g.ωc * (m.g.D / m.g.M) * (m.g.R / m.g.L) +
      (m.g.ωc + m.g.D / m.g.M) * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) ∧
    m.g.coeff1 m.Q = m.g.ωc * (m.g.D / m.g.M) * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) ∧
    m.g.coeff0 m.Q = m.g.ωc * (m.g.E ^ 2 / (m.g.M * m.g.L)) * m.g.ω0 := by
  have hM := hp.2.1.ne'
  have hL := hp.1.L.ne'
  have hQ : m.Q = 0 := by
    rw [Model.Q, Network.qssReactive, sl_is_zero hs, hs.1]
    simp [Network.reactive_eq]
  have hXL : m.g.X / m.g.L = m.g.ω0 := by simp only [Network.X]; field_simp
  have hρ : m.g.ρ = (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 := by
    rw [Network.ρ, hXL, Network.σ]
  refine ⟨hQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff4, Network.σ]; ring
  · rw [coeff3, hρ, Network.σ]; ring
  · rw [coeff2, hρ, Network.σ, hQ]; ring
  · rw [coeff1, VSM.coeff1, hQ, show m.g.toVSM.ρ = m.g.ρ from rfl, hρ,
      show m.g.toVSM.D = m.g.D from rfl, show m.g.toVSM.M = m.g.M from rfl]
    field_simp
    ring
  · rw [coeff0, VSM.coeff0, hQ, show m.g.toVSM.E = m.g.E from rfl,
      show m.g.toVSM.X = m.g.X from rfl, show m.g.toVSM.L = m.g.L from rfl,
      show m.g.toVSM.M = m.g.M from rfl, Network.X]
    field_simp
    ring

/-- The Hopf relations of a slice model in the slice atoms. -/
@[tmio M, powerlib_domain] theorem Internal.sl_hopf {m : Model} (hp : Meets m .physical)
    (hs : m.OnSlice) {ω : ℝ} (hH : m.HopfAt ω) :
    m.g.ωc * (m.g.D / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2) -
        2 * (m.g.R / m.g.L) * ω ^ 2) =
      ω ^ 2 * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2 + 2 * (m.g.R / m.g.L) * (m.g.D / m.g.M)) ∧
    m.g.ωc * (m.g.E ^ 2 / (m.g.M * m.g.L)) * m.g.ω0 = ω ^ 2 * ((m.g.D / m.g.M + m.g.ωc) *
      ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2) + 2 * (m.g.R / m.g.L) *
        (m.g.D / m.g.M * m.g.ωc - ω ^ 2)) ∧
    0 < m.g.ωc + m.g.D / m.g.M + 2 * (m.g.R / m.g.L) ∧
    0 < 2 * m.g.ωc * (m.g.D / m.g.M) * (m.g.R / m.g.L) + (m.g.ωc + m.g.D / m.g.M) *
      ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) - (m.g.ωc + m.g.D / m.g.M + 2 * (m.g.R / m.g.L)) * ω ^ 2 ∧
    2 * m.g.ωc * (m.g.D / m.g.M) * (m.g.R / m.g.L) + (m.g.ωc + m.g.D / m.g.M) *
      ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) - (m.g.ωc + m.g.D / m.g.M + 2 * (m.g.R / m.g.L)) * ω ^ 2 <
      (m.g.ωc + m.g.D / m.g.M + 2 * (m.g.R / m.g.L)) * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 +
        2 * (m.g.R / m.g.L) * (m.g.ωc + m.g.D / m.g.M) + m.g.ωc * (m.g.D / m.g.M) - ω ^ 2) := by
  obtain ⟨-, c4, c3, c2, c1, c0⟩ := sl_coeffs hp hs
  obtain ⟨-, e1, e2, e4, e0, eg⟩ := hH
  rw [c3, c1] at e1
  rw [c4, c2, c0] at e2
  rw [c4] at e4
  rw [c2, c4] at e0
  rw [c2, c4, c3] at eg
  refine ⟨by linear_combination e1, by linear_combination e2, e4, e0, eg⟩

/-- At a balanced physical model the operating point is an equilibrium: the translated field
vanishes at `0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Internal.sl_equilibrium {m : Model} (hp : Meets m .physical)
    (hb : Meets m .balanced) : m.field 0 = 0 := by
  have h' := (m.field_point_eq_zero_iff hp.2.1.ne' hp.2.2.2.ne' hp.1.L.ne'
    hp.1.absSq_pos.ne').mpr hb
  simpa [Model.field] using h'

/-- The determinants of the Jacobian and of `2iω − J` are units in the scaled coordinates. -/
@[tmio M, powerlib_domain] theorem Internal.sl_isUnit {m : Model} (hp : Meets m .physical)
    {ω : ℝ} (hH : m.HopfAt ω) :
    IsUnit (jacobianC (fun z => agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
        (div_ne_zero hp.1.L.ne' hp.1.E.ne') (m.field ((agT m.g.M⁻¹ (m.g.L / m.g.E) 0
          (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')).symm z))) 0).det ∧
      IsUnit (shift2 (jacobianC (fun z => agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
        (div_ne_zero hp.1.L.ne' hp.1.E.ne') (m.field ((agT m.g.M⁻¹ (m.g.L / m.g.E) 0
          (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')).symm z))) 0) ω).det := by
  obtain ⟨r, hchar, hr⟩ := m.exists_charpoly_factor_of_hopfAt hH
  obtain ⟨hA, h2⟩ := Dynamics.CenterManifold.isUnit_det_of_charpoly hH.1.ne' hchar hr
  set T := agT m.g.M⁻¹ (m.g.L / m.g.E) 0 (inv_ne_zero hp.2.1.ne')
    (div_ne_zero hp.1.L.ne' hp.1.E.ne')
  have hTS := agT_mul_symm (θ := 0) (inv_ne_zero hp.2.1.ne') (div_ne_zero hp.1.L.ne' hp.1.E.ne')
  have hdet : ∀ X : Matrix (Fin 5) (Fin 5) ℂ, (cmat (T : State 5 →L[ℝ] State 5) * X *
      cmat (T.symm : State 5 →L[ℝ] State 5)).det = X.det := fun X => by
    have h := congrArg Matrix.det hTS
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination X.det * h
  have h0 := jacobianC_conj T m.field 0
  rw [map_zero] at h0
  rw [h0]
  refine ⟨by rw [hdet]; exact hA, ?_⟩
  have hs : shift2 (cmat (T : State 5 →L[ℝ] State 5) * jacobianC m.field 0 *
      cmat (T.symm : State 5 →L[ℝ] State 5)) ω = cmat (T : State 5 →L[ℝ] State 5) *
        shift2 (jacobianC m.field 0) ω * cmat (T.symm : State 5 →L[ℝ] State 5) := by
    rw [shift2, shift2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hTS]
  rw [hs, hdet]
  exact h2

/-- **The critical right eigenvector of a slice model** at the frequency `ω`: the slice vector
`Line.VSMLPF.sliceVecQ` (`d = D/M`, `σ = R/L`, `w = ω₀`) read in the model coordinates
(`P_f = M y₂`, `i = (E/L) y`). -/
def Model.sliceQ (m : Model) (ω : ℝ) : Fin 5 → ℂ :=
  sliceScale m.g.M (m.g.E / m.g.L) (sliceVecQ ((m.g.D / m.g.M : ℝ) : ℂ)
    ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I)

/-- **The critical left eigenvector of a slice model** at the frequency `ω` (`⟨p, q⟩ = 1`;
`c = ω_c`). -/
def Model.sliceP (m : Model) (ω : ℝ) : Fin 5 → ℂ :=
  sliceScale m.g.M⁻¹ (m.g.L / m.g.E)
    ((starRingEnd ℂ (slicePairing ((m.g.D / m.g.M : ℝ) : ℂ) (m.g.ωc : ℂ)
      ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ) (ω : ℂ) I))⁻¹ •
      sliceVecP ((m.g.D / m.g.M : ℝ) : ℂ) (m.g.ωc : ℂ) ((m.g.R / m.g.L : ℝ) : ℂ) (m.g.ω0 : ℂ)
        (ω : ℂ) I)

@[tmio M, powerlib_domain] theorem Internal.sl_pos {m : Model} (hp : Meets m .physical) :
    0 < m.g.D / m.g.M ∧ 0 ≤ m.g.R / m.g.L ∧ 0 < m.g.ωc * (m.g.E ^ 2 / (m.g.M * m.g.L)) * m.g.ω0 :=
        by
  obtain ⟨hN, hM, hD, hc⟩ := hp
  have := hN.E
  have := hN.L
  have := hN.ω0
  refine ⟨div_pos hD hM, div_nonneg hN.R hN.L.le, by positivity⟩

end VSMLPF
end powerlib.GFM.Line
