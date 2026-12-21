import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentAlgebraHigher

/-! # Sub- and supercritical Hopf points of the VSM on a line, part `AlgebraCoefficient`

Part `AlgebraCoefficient` of the proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.

Results
* `zk_isCriticalPair` — theorem
* `zk_firstLyapunov` — identity `firstLyapunov … = …`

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

/-! The final coefficient identity. -/

@[tmio M, powerlib_domain] private theorem zk_final {Z a d σ ω w K1 K2 bb B : ℝ} (ha : a ≠ 0)
    (hb : bb ≠ 0) (hα : 2 * σ + d ≠ 0) (hω : ω ≠ 0) (hw : w ≠ 0) (hK1 : K1 ≠ 0) (hK2 : K2 ≠ 0)
    (key : Z * (2 * σ + d) ^ 4 = -(72 * a ^ 4 * d * σ * w ^ 2 * ω ^ 6) * B) :
    1 / (2 * ω) * (Z / (bb * ((4 * a ^ 2 * ω ^ 2 * w ^ 2 * K1) * (9 * ω ^ 4 * K2)))) =
      -(a ^ 2 * d * σ / ((2 * σ + d) ^ 4 * ω * bb * K1 * K2)) * B := by
  have hZ : Z = -(72 * a ^ 4 * d * σ * w ^ 2 * ω ^ 6) * B / (2 * σ + d) ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hα)]
    exact key
  rw [hZ]
  field_simp
  ring

@[tmio M, powerlib_domain] theorem zk_isCriticalPair {f : State 4 → State 4}
    {a b d κ σ w ω : ℝ} (ha : 0 < a) (hw : 0 < w) (hω : 0 < ω) (hσ : 0 < σ) (hd : 0 < d)
    (h1 : d * (σ ^ 2 + w ^ 2 - ω ^ 2) = 2 * σ * (κ + ω ^ 2))
    (h2 : a * b * w = κ * (σ ^ 2 + w ^ 2) + ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d - κ))
    (hf : f 0 = 0) (hJ : jacobianC f 0 = zkJ a b d κ σ w) :
    IsCriticalPair f 0 ω (zkQC a d κ σ w ω I)
      ((starRingEnd ℂ (zkCC a d κ σ w ω I))⁻¹ • zkLC a d σ w ω I) := by
  have hj : (I : ℂ) ^ 2 = -1 := I_sq
  have hjc : starRingEnd ℂ I = -I := conj_I
  have h1c : (d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) = 2 * σ * (κ + ω ^ 2) := by
    exact_mod_cast h1
  have h2c : (a : ℂ) * b * w = κ * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2) + (ω : ℂ) ^ 2 *
      ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d - κ) := by
    exact_mod_cast h2
  have hR := conj_ofReal
  have hc : zkCC a d κ σ w ω I = ((2 * a * d * w * ω ^ (2:ℕ) + 4 * a * σ * w * ω ^ (2:ℕ) : ℝ) : ℂ)
      + ((-4 * a * d * σ * w * ω - 2 * a * σ ^ (2:ℕ) * w * ω - 2 * a * w ^ (3:ℕ) * ω + 4 * a * w *
      ω ^ (3:ℕ) + 2 * a * w * ω * κ : ℝ) : ℂ) * I := by
    simp only [zkCC]
    push_cast
    ring
  have hc0 : zkCC a d κ σ w ω I ≠ 0 := by
    rw [hc]
    intro h
    have h' := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
        zero_re] at h'
    nlinarith [mul_pos (mul_pos (mul_pos ha hw) (pow_pos hω 2)) (by positivity : 0 < 2 * σ + d)]
  refine ⟨⟨hω, ?_, ?_, ?_⟩, hf⟩
  · rw [hJ]
    exact zk_right hj h1c h2c
  · rw [hJ, Matrix.mulVec_smul, zk_left hj h1c h2c, smul_comm]
  · have hstar : star ((starRingEnd ℂ (zkCC a d κ σ w ω I))⁻¹ • zkLC a d σ w ω I) =
        (zkCC a d κ σ w ω I)⁻¹ • star (zkLC a d σ w ω I) := by
      ext k
      simp [Pi.star_apply]
    rw [hstar, smul_dotProduct, zk_norm (hR a) (hR d) (hR σ) (hR w) (hR ω) hjc hj h1c, smul_eq_mul,
        inv_mul_cancel₀ hc0]

@[tmio M, powerlib_domain] theorem zk_firstLyapunov {f : State 4 → State 4}
    {a b d κ ν σ w ω : ℝ} (ha : 0 < a) (hd : 0 < d) (hσ : 0 < σ) (hw : 0 < w) (hω : 0 < ω)
    (hdet : 0 < a * b * w - κ * (σ ^ 2 + w ^ 2))
    (h1 : d * (σ ^ 2 + w ^ 2 - ω ^ 2) = 2 * σ * (κ + ω ^ 2))
    (h2 : a * b * w = κ * (σ ^ 2 + w ^ 2) + ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d - κ))
    (hJ : jacobianC f 0 = zkJ a b d κ σ w) (hB : ∀ u v, bilinC f 0 u v = zkBil a b ν u v)
    (hC : ∀ u v z, trilinC f 0 u v z = zkTri a b κ u v z) :
    firstLyapunov f 0 ω (zkQC a d κ σ w ω I)
        ((starRingEnd ℂ (zkCC a d κ σ w ω I))⁻¹ • zkLC a d σ w ω I) =
      -(a ^ 2 * d * σ / ((2 * σ + d) ^ 4 * ω * (a * b * w - κ * (σ ^ 2 + w ^ 2)) *
          angleZeroR1 d σ w κ ω * angleZeroR2 d σ w κ ω)) *
        (4 * ω ^ 2 * (a * b * w - κ * (σ ^ 2 + w ^ 2)) * bautinFormQ d σ w κ +
          (ν * w - κ * σ) * (2 * (d + σ) * ω ^ 2 - (ν * w - κ * σ)) * bautinCorr d σ w κ) := by
  have hj : (I : ℂ) ^ 2 = -1 := I_sq
  have hjc : starRingEnd ℂ I = -I := conj_I
  have h1c : (d : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2) = 2 * σ * (κ + ω ^ 2) := by
    exact_mod_cast h1
  have h2c : (a : ℂ) * b * w = κ * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2) + (ω : ℂ) ^ 2 *
      ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - (ω : ℂ) ^ 2 + 2 * σ * d - κ) := by
    exact_mod_cast h2
  have hR := conj_ofReal
  have hq : star (zkQC a d κ σ w ω I) = zkQC a d κ σ w (-ω) I :=
    zk_star (hR a) (hR d) (hR κ) (hR σ) (hR w) (hR ω) hjc
  have hdet' : ((a * b * w - κ * (σ ^ 2 + w ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hdet.ne'
  have hdetC : (a : ℂ) * b * w - κ * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2) =
      ((a * b * w - κ * (σ ^ 2 + w ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hc : zkCC a d κ σ w ω I = ((2 * a * d * w * ω ^ (2:ℕ) + 4 * a * σ * w * ω ^ (2:ℕ) : ℝ) : ℂ) +
        ((-4 * a * d * σ * w * ω - 2 * a * σ ^ (2:ℕ) * w * ω - 2 * a * w ^ (3:ℕ) * ω + 4 * a * w *
        ω ^ (3:ℕ) + 2 * a * w * ω * κ : ℝ) : ℂ) * I := by
    simp only [zkCC]
    push_cast
    ring
  have hΔ : zkDC d κ σ w ω I = ((-6 * d * σ * ω ^ (2:ℕ) - 3 * σ ^ (2:ℕ) * ω ^ (2:ℕ) - 3 * w ^ (2:ℕ)
        * ω ^ (2:ℕ) + 15 * ω ^ (4:ℕ) + 3 * ω ^ (2:ℕ) * κ : ℝ) : ℂ) + ((-6 * d * ω ^ (3:ℕ) - 12 * σ *
        ω ^ (3:ℕ) : ℝ) : ℂ) * I := by
    simp only [zkDC]
    push_cast
    ring
  have hα : 0 < 2 * σ + d := by positivity
  have hΔ0 : zkDC d κ σ w ω I ≠ 0 := by
    rw [hΔ]
    intro h
    have h' := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        zero_im] at h'
    nlinarith [mul_pos (pow_pos hω 3) hα]
  have hA : IsUnit (jacobianC f 0).det := by
    rw [hJ, zk_det, hdetC]
    exact isUnit_iff_ne_zero.mpr hdet'
  have h2' : IsUnit (shift2 (jacobianC f 0) ω).det := by
    rw [hJ, shift2, zk_det2 hj h1c h2c]
    exact isUnit_iff_ne_zero.mpr hΔ0
  have hr : jacobianC f 0 *ᵥ (((a * b * w - κ * (σ ^ 2 + w ^ 2) : ℝ) : ℂ)⁻¹ •
      zkRC a d κ ν σ w ω) = bilinC f 0 (zkQC a d κ σ w ω I) (star (zkQC a d κ σ w ω I)) := by
    rw [Matrix.mulVec_smul, hJ, zk_r hj h1c h2c, hB, hq, hdetC, smul_smul,
      inv_mul_cancel₀ hdet', one_smul]
  have hs : shift2 (jacobianC f 0) ω *ᵥ ((zkDC d κ σ w ω I)⁻¹ • zkSC a d κ ν σ w ω I) =
      bilinC f 0 (zkQC a d κ σ w ω I) (zkQC a d κ σ w ω I) := by
    rw [Matrix.mulVec_smul, hJ, shift2, zk_S hj h1c h2c, hB, smul_smul, inv_mul_cancel₀ hΔ0,
      one_smul]
  have hpair : ∀ (z : ℂ) (v : Fin 4 → ℂ),
      pairing ((starRingEnd ℂ z)⁻¹ • zkLC a d σ w ω I) v = z⁻¹ * pairing (zkLC a d σ w ω I) v := by
    intro z v
    simp [pairing_apply, Finset.mul_sum, mul_assoc]
  rw [firstLyapunov_eq_of_solve hA h2' hr hs, (bilinC f 0 _).map_smul, (bilinC f 0 _).map_smul,
    hC, hB, hB, hq, (pairing _).map_smul, (pairing _).map_smul, hpair, hpair, hpair, smul_eq_mul,
    smul_eq_mul]
  rw [(zk_Y1 (hR a) (hR d) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = ((-4 * a ^ (3:ℕ) * d * σ * w ^ (3:ℕ) * ω ^ (2:ℕ) - 4 * a ^ (3:ℕ) * σ ^ (2:ℕ) *
          w ^ (3:ℕ) * ω ^ (2:ℕ) - 3 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * κ - 4 * a ^ (3:ℕ) *
          w ^ (5:ℕ) * ω ^ (2:ℕ) - 3 * a ^ (3:ℕ) * w ^ (5:ℕ) * κ + 4 * a ^ (3:ℕ) * w ^ (3:ℕ) *
          ω ^ (4:ℕ) + 3 * a ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) * κ : ℝ) : ℂ) + ((-4 * a ^ (3:ℕ) * σ *
          w ^ (3:ℕ) * ω ^ (3:ℕ) - 2 * a ^ (3:ℕ) * σ * w ^ (3:ℕ) * ω * κ : ℝ) : ℂ) * I
          by push_cast; ring),
    (zk_Y2 (hR a) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = (((a ^ (3:ℕ) * σ ^ (6:ℕ) * w * ω ^ (4:ℕ) + 2 * a ^ (3:ℕ) * σ ^ (6:ℕ) * w * ω ^ (2:ℕ)
          * κ + a ^ (3:ℕ) * σ ^ (6:ℕ) * w * κ ^ (2:ℕ) + a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) *
          ω ^ (4:ℕ) + 3 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) * κ + 2 * a ^ (3:ℕ) *
          σ ^ (4:ℕ) * w ^ (3:ℕ) * κ ^ (2:ℕ) + 3 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w * ω ^ (6:ℕ) + 6 *
          a ^ (3:ℕ) * σ ^ (4:ℕ) * w * ω ^ (4:ℕ) * κ + 3 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w * ω ^ (2:ℕ) *
          κ ^ (2:ℕ) - a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) * ω ^ (4:ℕ) + a ^ (3:ℕ) * σ ^ (2:ℕ) *
          w ^ (5:ℕ) * κ ^ (2:ℕ) - 2 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (6:ℕ) - 2 * a ^ (3:ℕ)
          * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (4:ℕ) * κ + 3 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w * ω ^ (8:ℕ) + 6 *
          a ^ (3:ℕ) * σ ^ (2:ℕ) * w * ω ^ (6:ℕ) * κ + 3 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w * ω ^ (4:ℕ) *
          κ ^ (2:ℕ) - a ^ (3:ℕ) * w ^ (7:ℕ) * ω ^ (4:ℕ) - a ^ (3:ℕ) * w ^ (7:ℕ) * ω ^ (2:ℕ) * κ + 3
          * a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (6:ℕ) + 4 * a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (4:ℕ) * κ +
          a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (2:ℕ) * κ ^ (2:ℕ) - 3 * a ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (8:ℕ) - 5
          * a ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (6:ℕ) * κ - 2 * a ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (4:ℕ) *
          κ ^ (2:ℕ) + a ^ (3:ℕ) * w * ω ^ (10:ℕ) + 2 * a ^ (3:ℕ) * w * ω ^ (8:ℕ) * κ + a ^ (3:ℕ) * w
          * ω ^ (6:ℕ) * κ ^ (2:ℕ)) + ν * (-2 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * ω ^ (2:ℕ) - 2 *
          a ^ (3:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * κ - 4 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * ω ^ (2:ℕ)
          - 4 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ - 2 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) *
          ω ^ (4:ℕ) - 2 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * ω ^ (2:ℕ) * κ - 2 * a ^ (3:ℕ) * σ *
          w ^ (6:ℕ) * ω ^ (2:ℕ) - 2 * a ^ (3:ℕ) * σ * w ^ (6:ℕ) * κ - 2 * a ^ (3:ℕ) * σ * w ^ (4:ℕ)
          * ω ^ (4:ℕ) - 2 * a ^ (3:ℕ) * σ * w ^ (4:ℕ) * ω ^ (2:ℕ) * κ) + ν ^ 2 * (a ^ (3:ℕ) *
          σ ^ (4:ℕ) * w ^ (3:ℕ) + 2 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) - a ^ (3:ℕ) * σ ^ (2:ℕ) *
          w ^ (3:ℕ) * ω ^ (2:ℕ) + a ^ (3:ℕ) * w ^ (7:ℕ) - a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (2:ℕ)) : ℝ) :
          ℂ) + (((8 * a ^ (3:ℕ) * d * w ^ (5:ℕ) * ω ^ (5:ℕ) + 4 * a ^ (3:ℕ) * d * w ^ (5:ℕ) *
          ω ^ (3:ℕ) * κ - 16 * a ^ (3:ℕ) * d * w ^ (3:ℕ) * ω ^ (7:ℕ) - 12 * a ^ (3:ℕ) * d *
          w ^ (3:ℕ) * ω ^ (5:ℕ) * κ + 8 * a ^ (3:ℕ) * d * w * ω ^ (9:ℕ) + 8 * a ^ (3:ℕ) * d * w *
          ω ^ (7:ℕ) * κ + 2 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w * ω ^ (5:ℕ) + 4 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w
          * ω ^ (3:ℕ) * κ + 2 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w * ω * κ ^ (2:ℕ) + 2 * a ^ (3:ℕ) *
          σ ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (3:ℕ) * κ + 2 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω *
          κ ^ (2:ℕ) + 8 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w * ω ^ (7:ℕ) + 16 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w *
          ω ^ (5:ℕ) * κ + 8 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w * ω ^ (3:ℕ) * κ ^ (2:ℕ) - 2 * a ^ (3:ℕ) * σ
          * w ^ (5:ℕ) * ω ^ (5:ℕ) - 2 * a ^ (3:ℕ) * σ * w ^ (5:ℕ) * ω ^ (3:ℕ) * κ - 12 * a ^ (3:ℕ) *
          σ * w ^ (3:ℕ) * ω ^ (7:ℕ) - 18 * a ^ (3:ℕ) * σ * w ^ (3:ℕ) * ω ^ (5:ℕ) * κ - 6 * a ^ (3:ℕ)
          * σ * w ^ (3:ℕ) * ω ^ (3:ℕ) * κ ^ (2:ℕ) + 14 * a ^ (3:ℕ) * σ * w * ω ^ (9:ℕ) + 28 *
          a ^ (3:ℕ) * σ * w * ω ^ (7:ℕ) * κ + 14 * a ^ (3:ℕ) * σ * w * ω ^ (5:ℕ) * κ ^ (2:ℕ)) + ν *
          (-4 * a ^ (3:ℕ) * d * σ * w ^ (2:ℕ) * ω ^ (5:ℕ) - 4 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) *
          ω ^ (3:ℕ) - 4 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * ω * κ - 4 * a ^ (3:ℕ) * σ ^ (2:ℕ) *
          w ^ (4:ℕ) * ω ^ (3:ℕ) - 4 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * ω * κ - 8 * a ^ (3:ℕ) *
          σ ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (5:ℕ) - 8 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * ω ^ (3:ℕ) * κ)
          + ν ^ 2 * (2 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω + 2 * a ^ (3:ℕ) * σ * w ^ (5:ℕ) * ω)
          : ℝ) : ℂ) * I by push_cast; ring),
    (zk_Y3 (hR a) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = (((24 * a ^ (3:ℕ) * d ^ (2:ℕ) * w ^ (5:ℕ) * ω ^ (4:ℕ) - 32 * a ^ (3:ℕ) * d ^ (2:ℕ) *
          w ^ (3:ℕ) * ω ^ (6:ℕ) + 8 * a ^ (3:ℕ) * d ^ (2:ℕ) * w * ω ^ (8:ℕ) - 64 * a ^ (3:ℕ) * d * σ
          * w ^ (3:ℕ) * ω ^ (6:ℕ) - 64 * a ^ (3:ℕ) * d * σ * w ^ (3:ℕ) * ω ^ (4:ℕ) * κ + 56 *
          a ^ (3:ℕ) * d * σ * w * ω ^ (8:ℕ) + 56 * a ^ (3:ℕ) * d * σ * w * ω ^ (6:ℕ) * κ - a ^ (3:ℕ)
          * σ ^ (6:ℕ) * w * ω ^ (4:ℕ) - 2 * a ^ (3:ℕ) * σ ^ (6:ℕ) * w * ω ^ (2:ℕ) * κ - a ^ (3:ℕ) *
          σ ^ (6:ℕ) * w * κ ^ (2:ℕ) - 5 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω ^ (4:ℕ) - 7 *
          a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) * κ - 2 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ)
          * κ ^ (2:ℕ) + 9 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w * ω ^ (6:ℕ) + 18 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w *
          ω ^ (4:ℕ) * κ + 9 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w * ω ^ (2:ℕ) * κ ^ (2:ℕ) - 7 * a ^ (3:ℕ) *
          σ ^ (2:ℕ) * w ^ (5:ℕ) * ω ^ (4:ℕ) - 8 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) * ω ^ (2:ℕ) * κ
          - a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) * κ ^ (2:ℕ) - 14 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) *
          ω ^ (6:ℕ) - 22 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (4:ℕ) * κ - 8 * a ^ (3:ℕ) *
          σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) * κ ^ (2:ℕ) + 49 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w * ω ^ (8:ℕ)
          + 98 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w * ω ^ (6:ℕ) * κ + 49 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w *
          ω ^ (4:ℕ) * κ ^ (2:ℕ) - 3 * a ^ (3:ℕ) * w ^ (7:ℕ) * ω ^ (4:ℕ) - 3 * a ^ (3:ℕ) * w ^ (7:ℕ)
          * ω ^ (2:ℕ) * κ + 9 * a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (6:ℕ) + 12 * a ^ (3:ℕ) * w ^ (5:ℕ) *
          ω ^ (4:ℕ) * κ + 3 * a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (2:ℕ) * κ ^ (2:ℕ) + 3 * a ^ (3:ℕ) *
          w ^ (3:ℕ) * ω ^ (8:ℕ) + 9 * a ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (6:ℕ) * κ + 6 * a ^ (3:ℕ) *
          w ^ (3:ℕ) * ω ^ (4:ℕ) * κ ^ (2:ℕ) - 9 * a ^ (3:ℕ) * w * ω ^ (10:ℕ) - 18 * a ^ (3:ℕ) * w *
          ω ^ (8:ℕ) * κ - 9 * a ^ (3:ℕ) * w * ω ^ (6:ℕ) * κ ^ (2:ℕ)) + ν * (16 * a ^ (3:ℕ) * d *
          w ^ (4:ℕ) * ω ^ (4:ℕ) - 16 * a ^ (3:ℕ) * d * w ^ (2:ℕ) * ω ^ (6:ℕ) + 2 * a ^ (3:ℕ) *
          σ ^ (5:ℕ) * w ^ (2:ℕ) * ω ^ (2:ℕ) + 2 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * κ + 4 *
          a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * ω ^ (2:ℕ) + 4 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ
          - 22 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * ω ^ (4:ℕ) - 22 * a ^ (3:ℕ) * σ ^ (3:ℕ) *
          w ^ (2:ℕ) * ω ^ (2:ℕ) * κ + 2 * a ^ (3:ℕ) * σ * w ^ (6:ℕ) * ω ^ (2:ℕ) + 2 * a ^ (3:ℕ) * σ
          * w ^ (6:ℕ) * κ - 6 * a ^ (3:ℕ) * σ * w ^ (4:ℕ) * ω ^ (4:ℕ) - 6 * a ^ (3:ℕ) * σ *
          w ^ (4:ℕ) * ω ^ (2:ℕ) * κ - 40 * a ^ (3:ℕ) * σ * w ^ (2:ℕ) * ω ^ (6:ℕ) - 40 * a ^ (3:ℕ) *
          σ * w ^ (2:ℕ) * ω ^ (4:ℕ) * κ) + ν ^ 2 * (-a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) - 2 *
          a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) + 13 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * ω ^ (2:ℕ) -
          a ^ (3:ℕ) * w ^ (7:ℕ) + 5 * a ^ (3:ℕ) * w ^ (5:ℕ) * ω ^ (2:ℕ) - 4 * a ^ (3:ℕ) * w ^ (3:ℕ)
          * ω ^ (4:ℕ)) : ℝ) : ℂ) + (((-24 * a ^ (3:ℕ) * d ^ (2:ℕ) * σ * w ^ (3:ℕ) * ω ^ (5:ℕ) + 24 *
          a ^ (3:ℕ) * d ^ (2:ℕ) * σ * w * ω ^ (7:ℕ) - 12 * a ^ (3:ℕ) * d * w ^ (5:ℕ) * ω ^ (3:ℕ) * κ
          + 12 * a ^ (3:ℕ) * d * w ^ (3:ℕ) * ω ^ (5:ℕ) * κ - 6 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w *
          ω ^ (5:ℕ) - 12 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w * ω ^ (3:ℕ) * κ - 6 * a ^ (3:ℕ) * σ ^ (5:ℕ) * w
          * ω * κ ^ (2:ℕ) - 12 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (5:ℕ) - 18 * a ^ (3:ℕ) *
          σ ^ (3:ℕ) * w ^ (3:ℕ) * ω ^ (3:ℕ) * κ - 6 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω *
          κ ^ (2:ℕ) - 12 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w * ω ^ (7:ℕ) - 24 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w *
          ω ^ (5:ℕ) * κ - 12 * a ^ (3:ℕ) * σ ^ (3:ℕ) * w * ω ^ (3:ℕ) * κ ^ (2:ℕ) - 6 * a ^ (3:ℕ) * σ
          * w ^ (5:ℕ) * ω ^ (5:ℕ) - 6 * a ^ (3:ℕ) * σ * w ^ (5:ℕ) * ω ^ (3:ℕ) * κ - 12 * a ^ (3:ℕ) *
          σ * w ^ (3:ℕ) * ω ^ (7:ℕ) - 6 * a ^ (3:ℕ) * σ * w ^ (3:ℕ) * ω ^ (5:ℕ) * κ + 6 * a ^ (3:ℕ)
          * σ * w ^ (3:ℕ) * ω ^ (3:ℕ) * κ ^ (2:ℕ) + 18 * a ^ (3:ℕ) * σ * w * ω ^ (9:ℕ) + 36 *
          a ^ (3:ℕ) * σ * w * ω ^ (7:ℕ) * κ + 18 * a ^ (3:ℕ) * σ * w * ω ^ (5:ℕ) * κ ^ (2:ℕ)) + ν *
          (-12 * a ^ (3:ℕ) * d * σ * w ^ (2:ℕ) * ω ^ (5:ℕ) + 12 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ)
          * ω ^ (3:ℕ) + 12 * a ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * ω * κ + 12 * a ^ (3:ℕ) * σ ^ (2:ℕ)
          * w ^ (4:ℕ) * ω ^ (3:ℕ) + 12 * a ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * ω * κ) + ν ^ 2 * (-6 *
          a ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω - 6 * a ^ (3:ℕ) * σ * w ^ (5:ℕ) * ω + 12 * a ^ (3:ℕ)
          * σ * w ^ (3:ℕ) * ω ^ (3:ℕ)) : ℝ) : ℂ) * I by push_cast; ring), hc, hΔ,
        re_projCombination_eq]
  · rw [projZ_split, show (2 * a * d * w * ω ^ (2:ℕ) + 4 * a * σ * w * ω ^ (2:ℕ)) ^ 2 +
          (-4 * a * d * σ * w * ω - 2 * a * σ ^ (2:ℕ) * w * ω - 2 * a * w ^ (3:ℕ) * ω +
          4 * a * w * ω ^ (3:ℕ) + 2 * a * w * ω * κ) ^ 2 =
          4 * a ^ 2 * ω ^ 2 * w ^ 2 * angleZeroR1 d σ w κ ω by
        unfold angleZeroR1; ring,
      show (-6 * d * σ * ω ^ (2:ℕ) - 3 * σ ^ (2:ℕ) * ω ^ (2:ℕ) - 3 * w ^ (2:ℕ) * ω ^ (2:ℕ) + 15 *
          ω ^ (4:ℕ) + 3 * ω ^ (2:ℕ) * κ) ^ 2 + (-6 * d * ω ^ (3:ℕ) - 12 * σ * ω ^ (3:ℕ)) ^ 2 = 9 *
          ω ^ 4 * angleZeroR2 d σ w κ ω by
        unfold angleZeroR2; ring]
    exact zk_final ha.ne' hdet.ne' hα.ne' hω.ne' hw.ne'
      (by unfold angleZeroR1; positivity) (by unfold angleZeroR2; positivity)
      (by linear_combination zk_key0 h1 h2 + ν * zk_key1 h1 h2 + ν ^ 2 * zk_key2 h1 h2)
  · exact hdet.ne'
  · positivity
  · rw [show (-6 * d * σ * ω ^ (2:ℕ) - 3 * σ ^ (2:ℕ) * ω ^ (2:ℕ) - 3 * w ^ (2:ℕ) * ω ^ (2:ℕ) + 15 *
        ω ^ (4:ℕ) + 3 * ω ^ (2:ℕ) * κ) ^ 2 + (-6 * d * ω ^ (3:ℕ) - 12 * σ * ω ^ (3:ℕ)) ^ 2 = (-6 * d
        * σ * ω ^ (2:ℕ) - 3 * σ ^ (2:ℕ) * ω ^ (2:ℕ) - 3 * w ^ (2:ℕ) * ω ^ (2:ℕ) + 15 * ω ^ (4:ℕ) + 3
        * ω ^ (2:ℕ) * κ) ^ 2 + (6 * d * ω ^ 3 + 12 * σ * ω ^ 3) ^ 2 by ring]
    positivity

end VSM
end powerlib.GFM.Line
