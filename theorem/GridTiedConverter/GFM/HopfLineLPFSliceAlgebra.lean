import theorem.GridTiedConverter.GFM.HopfLineLPFSliceKey

/-! # The VSM with a power filter on the zero-current slice, part `Algebra`

Part `Algebra` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Internal.slY1r_cast` … `Internal.slY3r_cast` (3 theorems; e.g. `Internal.slY1r_cast`:
  `slY1r (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY1r d σ w ω : ℝ) : ℂ)`)
* `Internal.slY1i_cast` … `Internal.slY3i_cast` (3 theorems; e.g. `Internal.slY1i_cast`:
  `slY1i (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY1i d σ w ω : ℝ) : ℂ)`)
* `Internal.slicePairRe_cast` — identity `slicePairRe … = …`
* `Internal.slicePairIm_cast` — identity `slicePairIm … = …`
* `Internal.sliceShiftRe_cast` — identity `sliceShiftRe … = …`
* `Internal.sliceShiftIm_cast` — identity `sliceShiftIm … = …`
* `Internal.sl_star_Q` — identity `star … = …`
* `Internal.sl_star_Pt` — identity `star … = …`
* `Internal.sl_alg` — The projection-formula combination in the reduced quantities.
* `Internal.sl_re` — The real part of the reduced quotient.
* `Internal.sl_chi_ne` — The cubic cofactor does not vanish at `2iω`: `χ ≠ 0`.
* `Internal.sl_Qc_pos` — `Q_c > 0` at a slice Hopf point: `(ω² + c²) Q_c = c g w`.
* `Internal.sl_pairRe_pos` — `Re Ĉ > 0` at a slice Hopf point.
* `Internal.sl_isCriticalPair` — **The critical pair of the slice pattern**.
* `Internal.sl_firstLyapunov` — **The first Lyapunov coefficient of the slice pattern in closed
  form**.
* `Internal.sl_pairing_ne` — The pairing `⟨p̃, q⟩` of the slice does not vanish at a slice Hopf
  point.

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

@[tmio M, powerlib_domain] theorem Internal.slY1r_cast (d σ w ω : ℝ) :
    slY1r (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY1r d σ w ω : ℝ) : ℂ) := by
  simp only [slY1r]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slY1i_cast (d σ w ω : ℝ) :
    slY1i (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY1i d σ w ω : ℝ) : ℂ) := by
  simp only [slY1i]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slY2r_cast (d σ w ω : ℝ) :
    slY2r (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY2r d σ w ω : ℝ) : ℂ) := by
  simp only [slY2r]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slY2i_cast (d σ w ω : ℝ) :
    slY2i (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY2i d σ w ω : ℝ) : ℂ) := by
  simp only [slY2i]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slY3r_cast (d σ w ω : ℝ) :
    slY3r (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY3r d σ w ω : ℝ) : ℂ) := by
  simp only [slY3r]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slY3i_cast (d σ w ω : ℝ) :
    slY3i (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slY3i d σ w ω : ℝ) : ℂ) := by
  simp only [slY3i]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slicePairRe_cast (d σ w ω : ℝ) :
    slicePairRe (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slicePairRe d σ w ω : ℝ) : ℂ) := by
  simp only [slicePairRe]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.slicePairIm_cast (d σ w ω : ℝ) :
    slicePairIm (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((slicePairIm d σ w ω : ℝ) : ℂ) := by
  simp only [slicePairIm]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.sliceShiftRe_cast (d σ w ω : ℝ) :
    sliceShiftRe (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((sliceShiftRe d σ w ω : ℝ) : ℂ) := by
  simp only [sliceShiftRe]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.sliceShiftIm_cast (d σ w ω : ℝ) :
    sliceShiftIm (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) = ((sliceShiftIm d σ w ω : ℝ) : ℂ) := by
  simp only [sliceShiftIm]
  push_cast
  ring

@[tmio M, powerlib_domain] theorem Internal.sl_star_Q (d σ w ω : ℝ) :
    star (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
        sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (-(ω : ℂ)) I := by
  ext k
  fin_cases k <;> simp only [Pi.star_apply, RCLike.star_def, sliceVecQ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, map_mul, map_add, map_sub, map_neg,
    map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

@[tmio M, powerlib_domain] theorem Internal.sl_star_Pt (d c σ w ω : ℝ) :
    star (sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
      sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (-(ω : ℂ)) I := by
  ext k
  fin_cases k <;> simp only [Pi.star_apply, RCLike.star_def, sliceVecP, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, map_mul, map_add, map_sub, map_neg,
      map_pow, Complex.conj_ofReal, Complex.conj_I, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;> ring

/-- The projection-formula combination in the reduced quantities. -/
@[tmio M, powerlib_domain] theorem Internal.sl_alg {Y1 Y2 Y3 Cp X Qc w A1 A2 A3 Ch Xh : ℂ}
    (hQ : Qc ≠ 0) (hw : w ≠ 0) (hC : Ch ≠ 0) (hX : Xh ≠ 0)
    (e1 : w * Qc * Y1 = A1) (e2 : w * Qc * Y2 = A2) (e3 : w * Qc ^ 2 * Y3 = A3)
    (eC : Qc * Cp = Ch) (eX : Qc * X = Xh) :
    Cp⁻¹ * Y1 - 2 * (w⁻¹ * (Cp⁻¹ * Y2)) + (w * X)⁻¹ * (Cp⁻¹ * Y3) =
      (w * Xh * A1 - 2 * Xh * A2 + A3) / (w ^ 2 * (Ch * Xh)) := by
  have hCp : Cp ≠ 0 := by
    rintro rfl
    exact hC (by rw [← eC, mul_zero])
  have hX0 : X ≠ 0 := by
    rintro rfl
    exact hX (by rw [← eX, mul_zero])
  subst e1 e2 e3 eC eX
  field_simp

/-- The real part of the reduced quotient. -/
@[tmio M, powerlib_domain] theorem Internal.sl_re (a b e f w : ℝ) (hw : w ≠ 0)
    (hef : e ^ 2 + f ^ 2 ≠ 0) :
    (((a : ℂ) + (b : ℂ) * I) / ((w : ℂ) ^ 2 * ((e : ℂ) + (f : ℂ) * I))).re =
      (a * e + b * f) / (w ^ 2 * (e ^ 2 + f ^ 2)) := by
  have hz : (w : ℂ) ^ 2 * ((e : ℂ) + (f : ℂ) * I) =
      ((w ^ 2 * e : ℝ) : ℂ) + ((w ^ 2 * f : ℝ) : ℂ) * I := by push_cast; ring
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hd : w ^ 2 * e * (w ^ 2 * e) + w ^ 2 * f * (w ^ 2 * f) ≠ 0 := by
    rw [show w ^ 2 * e * (w ^ 2 * e) + w ^ 2 * f * (w ^ 2 * f) = (w ^ 2) ^ 2 * (e ^ 2 + f ^ 2) by
      ring]
    exact mul_ne_zero (pow_ne_zero 2 hw2) hef
  rw [hz, Complex.div_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.normSq_apply, mul_zero, sub_zero,
    zero_add, add_zero, mul_one]
  field_simp

/-- The cubic cofactor does not vanish at `2iω`: `χ ≠ 0`. -/
@[tmio M, powerlib_domain] theorem Internal.sl_chi_ne {d c g σ w ω : ℝ} (hω : 0 < ω)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) =
      ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d))
    (h2 : c * g * w = ω ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - ω ^ 2) + 2 * σ * (d * c - ω ^ 2)))
    (k4 : 0 < c + d + 2 * σ)
    (k0 : 0 < 2 * c * d * σ + (c + d) * (σ ^ 2 + w ^ 2) - (c + d + 2 * σ) * ω ^ 2)
    (kg : 2 * c * d * σ + (c + d) * (σ ^ 2 + w ^ 2) - (c + d + 2 * σ) * ω ^ 2 <
      (c + d + 2 * σ) * (σ ^ 2 + w ^ 2 + 2 * σ * (c + d) + c * d - ω ^ 2)) :
    slChi (d : ℂ) (c : ℂ) (g : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I ≠ 0 := by
  have h1c : (c : ℂ) * ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) =
      (ω : ℂ) ^ 2 * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d) := by exact_mod_cast h1
  have h2c : (c : ℂ) * g * w = (ω : ℂ) ^ 2 * (((d : ℂ) + c) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 -
      (ω : ℂ) ^ 2) + 2 * σ * (d * c - (ω : ℂ) ^ 2)) := by exact_mod_cast h2
  rw [sl_chi_cubic I_sq h1c h2c]
  have hω2 : (ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hω 2).ne'
  refine mul_ne_zero (mul_ne_zero (by norm_num) hω2) fun h => ?_
  have hre := Criteria.cubic_roots_re_neg_of k4 k0 kg (2 * ω *
      I) (by push_cast; linear_combination h)
  simp at hre

/-- `Q_c > 0` at a slice Hopf point: `(ω² + c²) Q_c = c g w`. -/
@[tmio M, powerlib_domain] theorem Internal.sl_Qc_pos {d c g σ w ω : ℝ} (hG : 0 < c * g * w)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) =
      ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d))
    (h2 : c * g * w = ω ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - ω ^ 2) + 2 * σ * (d * c - ω ^ 2))) :
    0 < d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2 := by
  have hQ : (ω ^ 2 + c ^ 2) * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) = c * g * w := by
    linear_combination c * h1 - h2
  by_contra hn
  push Not at hn
  have : 0 ≤ ω ^ 2 + c ^ 2 := by positivity
  nlinarith

/-- `Re Ĉ > 0` at a slice Hopf point. -/
@[tmio M, powerlib_domain] theorem Internal.sl_pairRe_pos {d σ w ω : ℝ} (hω : 0 < ω) (hw : 0 < w)
    (hd : 0 < d) (hσ : 0 ≤ σ) (hQ : 0 < d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) :
    0 < slicePairRe d σ w ω := by
  have e : slicePairRe d σ w ω = 2 * ω ^ 2 * w * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) ^ 2 +
      2 * σ * ω ^ 4 + 2 * d ^ 2 * σ * (σ ^ 2 + w ^ 2)) := by
    simp only [slicePairRe]
    ring
  have hτ : 0 < σ ^ 2 + w ^ 2 - ω ^ 2 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hσ (sq_nonneg ω)]
  rw [e]
  positivity

/-- **The critical pair of the slice pattern**. -/
@[tmio M, powerlib_domain] theorem Internal.sl_isCriticalPair {f : State 5 → State 5}
    {d c g σ w ω : ℝ} (hω : 0 < ω)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) =
      ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d))
    (h2 : c * g * w = ω ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - ω ^ 2) + 2 * σ * (d * c - ω ^ 2)))
    (hc0 : slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I ≠ 0) (hf : f 0 = 0)
    (hJ : jacobianC f 0 = slJ (d : ℂ) (c : ℂ) (g : ℂ) (σ : ℂ) (w : ℂ)) :
    IsCriticalPair f 0 ω (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)
      ((starRingEnd ℂ (slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I))⁻¹ •
        sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) := by
  have h1c : (c : ℂ) * ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) =
      (ω : ℂ) ^ 2 * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d) := by exact_mod_cast h1
  have h2c : (c : ℂ) * g * w = (ω : ℂ) ^ 2 * (((d : ℂ) + c) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 -
      (ω : ℂ) ^ 2) + 2 * σ * (d * c - (ω : ℂ) ^ 2)) := by exact_mod_cast h2
  refine ⟨⟨hω, ?_, ?_, ?_⟩, hf⟩
  · rw [hJ]
    exact sl_right I_sq h1c h2c
  · rw [hJ, Matrix.mulVec_smul, sl_left I_sq h1c h2c, smul_comm]
  · have hstar : star ((starRingEnd ℂ (slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I))⁻¹ •
        sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
        (slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)⁻¹ •
          star (sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) := by
      ext k
      simp [Pi.star_apply]
    rw [hstar, smul_dotProduct, sl_star_Pt, sl_norm I_sq, smul_eq_mul, inv_mul_cancel₀ hc0]

/-- **The first Lyapunov coefficient of the slice pattern in closed form**. -/
@[tmio M, powerlib_domain] theorem Internal.sl_firstLyapunov {f : State 5 → State 5}
    {d c g σ w ω : ℝ} (hω : 0 < ω) (hw : 0 < w) (hd : 0 < d) (hσ : 0 ≤ σ) (hG : 0 < c * g * w)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) =
      ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d))
    (h2 : c * g * w = ω ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - ω ^ 2) + 2 * σ * (d * c - ω ^ 2)))
    (k4 : 0 < c + d + 2 * σ)
    (k0 : 0 < 2 * c * d * σ + (c + d) * (σ ^ 2 + w ^ 2) - (c + d + 2 * σ) * ω ^ 2)
    (kg : 2 * c * d * σ + (c + d) * (σ ^ 2 + w ^ 2) - (c + d + 2 * σ) * ω ^ 2 <
      (c + d + 2 * σ) * (σ ^ 2 + w ^ 2 + 2 * σ * (c + d) + c * d - ω ^ 2))
    (hJ : jacobianC f 0 = slJ (d : ℂ) (c : ℂ) (g : ℂ) (σ : ℂ) (w : ℂ))
    (hB : ∀ u v, bilinC f 0 u v = slBil (c : ℂ) (g : ℂ) u v)
    (hC : ∀ u v z, trilinC f 0 u v z = slTri (c : ℂ) (g : ℂ) u v z)
    (hA : IsUnit (jacobianC f 0).det) (h2' : IsUnit (shift2 (jacobianC f 0) ω).det) :
    firstLyapunov f 0 ω (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)
        ((starRingEnd ℂ (slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I))⁻¹ •
          sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
      -(9 * ω ^ 7 * (ω ^ 2 + d ^ 2) * ((σ ^ 2 + w ^ 2 - ω ^ 2) ^ 2 + 4 * σ ^ 2 * ω ^ 2) /
        ((slicePairRe d σ w ω ^ 2 + slicePairIm d σ w ω ^ 2) *
          (sliceShiftRe d σ w ω ^ 2 + sliceShiftIm d σ w ω ^ 2))) * sliceBautin d σ w ω := by
  have h1c : (c : ℂ) * ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) =
      (ω : ℂ) ^ 2 * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d) := by exact_mod_cast h1
  have h2c : (c : ℂ) * g * w = (ω : ℂ) ^ 2 * (((d : ℂ) + c) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 -
      (ω : ℂ) ^ 2) + 2 * σ * (d * c - (ω : ℂ) ^ 2)) := by exact_mod_cast h2
  have hQ := sl_Qc_pos hG h1 h2
  have hQc : ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) ≠ 0 := by
    have e : ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) =
        ((d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast hQ.ne'
  have hCr := sl_pairRe_pos hω hw hd hσ hQ
  have eC := sl_C (j := I) h1c
  have eX := sl_X (j := I) h1c h2c
  have e1 := sl_Y1 I_sq h1c h2c
  have e2 := sl_Y2 I_sq h1c h2c
  have e3 := sl_Y3 I_sq h1c h2c
  rw [slicePairRe_cast, slicePairIm_cast] at eC
  rw [sliceShiftRe_cast, sliceShiftIm_cast] at eX
  rw [slY1r_cast, slY1i_cast] at e1
  rw [slY2r_cast, slY2i_cast] at e2
  rw [slY3r_cast, slY3i_cast] at e3
  have hCh : ((slicePairRe d σ w ω : ℝ) : ℂ) + ((slicePairIm d σ w ω : ℝ) : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hχ := sl_chi_ne hω h1 h2 k4 k0 kg
  have hXh : ((sliceShiftRe d σ w ω : ℝ) : ℂ) + ((sliceShiftIm d σ w ω : ℝ) : ℂ) * I ≠ 0 := by
    rw [← eX]
    exact mul_ne_zero hQc hχ
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hc0 : slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I ≠ 0 := by
    intro h
    rw [h, mul_zero] at eC
    exact hCh eC.symm
  have hq : star (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
      sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (-(ω : ℂ)) I := sl_star_Q d σ w ω
  have hr : jacobianC f 0 *ᵥ ((w : ℂ)⁻¹ • slR (σ : ℂ) (w : ℂ) (ω : ℂ)) =
      bilinC f 0 (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)
        (star (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)) := by
    rw [Matrix.mulVec_smul, hJ, sl_r I_sq, hB, hq, smul_smul, inv_mul_cancel₀ hw', one_smul]
  have hs : shift2 (jacobianC f 0) ω *ᵥ (((w : ℂ) * slChi (d : ℂ) (c : ℂ) (g : ℂ) (σ : ℂ) (w : ℂ)
      (ω : ℂ) I)⁻¹ • slS (d : ℂ) (c : ℂ) (g : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) =
      bilinC f 0 (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I)
        (sliceVecQ (d : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) := by
    rw [Matrix.mulVec_smul, hJ, shift2, sl_S I_sq, hB, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hw' hχ), one_smul]
  have hpair : ∀ (z : ℂ) (v : Fin 5 → ℂ),
      pairing ((starRingEnd ℂ z)⁻¹ • sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I) v =
        z⁻¹ * (sliceVecP (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (-(ω : ℂ)) I ⬝ᵥ v) := by
    intro z v
    rw [← sl_star_Pt, ← pairing_eq_dotProduct]
    simp [pairing_apply, Finset.mul_sum, mul_assoc]
  rw [firstLyapunov_eq_of_solve hA h2' hr hs, (bilinC f 0 _).map_smul, (bilinC f 0 _).map_smul,
    hC, hB, hB, hq, (pairing _).map_smul, (pairing _).map_smul, hpair, hpair, hpair, smul_eq_mul,
    smul_eq_mul, sl_alg hQc hw' hCh hXh e1 e2 e3 eC eX]
  have hN : (w : ℂ) * (((sliceShiftRe d σ w ω : ℝ) : ℂ) + ((sliceShiftIm d σ w ω : ℝ) : ℂ) * I) *
        (((slY1r d σ w ω : ℝ) : ℂ) + ((slY1i d σ w ω : ℝ) : ℂ) * I) -
      2 * (((sliceShiftRe d σ w ω : ℝ) : ℂ) + ((sliceShiftIm d σ w ω : ℝ) : ℂ) * I) *
        (((slY2r d σ w ω : ℝ) : ℂ) + ((slY2i d σ w ω : ℝ) : ℂ) * I) +
      (((slY3r d σ w ω : ℝ) : ℂ) + ((slY3i d σ w ω : ℝ) : ℂ) * I) =
      ((slNr d σ w ω : ℝ) : ℂ) + ((slNi d σ w ω : ℝ) : ℂ) * I := by
    simp only [slNr, slNi]
    push_cast
    linear_combination ((w : ℂ) * ((sliceShiftIm d σ w ω : ℝ) : ℂ) * ((slY1i d σ w ω : ℝ) : ℂ) -
      2 * ((sliceShiftIm d σ w ω : ℝ) : ℂ) * ((slY2i d σ w ω : ℝ) : ℂ)) * I_sq
  have hD : (((slicePairRe d σ w ω : ℝ) : ℂ) + ((slicePairIm d σ w ω : ℝ) : ℂ) * I) *
      (((sliceShiftRe d σ w ω : ℝ) : ℂ) + ((sliceShiftIm d σ w ω : ℝ) : ℂ) * I) =
      ((slDr d σ w ω : ℝ) : ℂ) + ((slDi d σ w ω : ℝ) : ℂ) * I := by
    simp only [slDr, slDi]
    push_cast
    linear_combination (((slicePairIm d σ w ω : ℝ) : ℂ) * ((sliceShiftIm d σ w ω : ℝ) : ℂ)) * I_sq
  have hDD : slDr d σ w ω ^ 2 + slDi d σ w ω ^ 2 =
      (slicePairRe d σ w ω ^ 2 + slicePairIm d σ w ω ^ 2) *
        (sliceShiftRe d σ w ω ^ 2 + sliceShiftIm d σ w ω ^ 2) := by
    simp only [slDr, slDi]
    ring
  have hC2 : slicePairRe d σ w ω ^ 2 + slicePairIm d σ w ω ^ 2 ≠ 0 := by positivity
  have hX2 : sliceShiftRe d σ w ω ^ 2 + sliceShiftIm d σ w ω ^ 2 ≠ 0 := by
    intro h
    apply hXh
    have hr : sliceShiftRe d σ w ω = 0 := by nlinarith [sq_nonneg (sliceShiftIm d σ w ω)]
    have hi : sliceShiftIm d σ w ω = 0 := by nlinarith [sq_nonneg (sliceShiftRe d σ w ω)]
    rw [hr, hi]
    simp
  rw [hN, hD, sl_re _ _ _ _ _ hw.ne' (by rw [hDD]; exact mul_ne_zero hC2 hX2), sl_key, hDD]
  field_simp
  ring

/-- The pairing `⟨p̃, q⟩` of the slice does not vanish at a slice Hopf point. -/
@[tmio M, powerlib_domain] theorem Internal.sl_pairing_ne {d c g σ w ω : ℝ} (hω : 0 < ω)
    (hw : 0 < w) (hd : 0 < d) (hσ : 0 ≤ σ) (hG : 0 < c * g * w)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - ω ^ 2) - 2 * σ * ω ^ 2) =
      ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d))
    (h2 : c * g * w = ω ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - ω ^ 2) + 2 * σ * (d * c - ω ^ 2))) :
    slicePairing (d : ℂ) (c : ℂ) (σ : ℂ) (w : ℂ) (ω : ℂ) I ≠ 0 := by
  have h1c : (c : ℂ) * ((d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) - 2 * σ * ω ^ 2) =
      (ω : ℂ) ^ 2 * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d) := by exact_mod_cast h1
  have h2c : (c : ℂ) * g * w = (ω : ℂ) ^ 2 * (((d : ℂ) + c) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 -
      (ω : ℂ) ^ 2) + 2 * σ * (d * c - (ω : ℂ) ^ 2)) := by exact_mod_cast h2
  have hCr := sl_pairRe_pos hω hw hd hσ (sl_Qc_pos hG h1 h2)
  have eC := sl_C (j := I) h1c
  rw [slicePairRe_cast, slicePairIm_cast] at eC
  intro h
  rw [h, mul_zero] at eC
  have := congrArg Complex.re eC
  simp at this
  linarith


end VSMLPF
end powerlib.GFM.Line
