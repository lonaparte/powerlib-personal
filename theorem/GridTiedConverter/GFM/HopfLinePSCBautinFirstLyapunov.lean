import theorem.GridTiedConverter.GFM.HopfLinePSCBautinCriticalPair

/-! # Hopf and fold points of power synchronization on a dynamic line, part `BautinFirstLyapunov`

Part `BautinFirstLyapunov` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `pc_firstLyapunov` — theorem

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
namespace Internal
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

@[tmio M, powerlib_domain] theorem pc_firstLyapunov {f : State 3 → State 3}
    {g b κ ν σ w ω : ℝ} (hb : 0 < b) (hw : 0 < w) (hω : 0 < ω)
    (ha : 0 < 2 * σ - κ) (h1 : ω ^ 2 = σ ^ 2 + w ^ 2 - 2 * σ * κ)
    (h2 : g * b * w = 2 * σ * (ω ^ 2 + κ ^ 2))
    (hJ : jacobianC f 0 = pcJ g b κ σ w) (hB : ∀ u v, bilinC f 0 u v = pcBil g b ν u v)
    (hC : ∀ u v z, trilinC f 0 u v z = pcTri g b κ u v z) :
    firstLyapunov f 0 ω (pcQC b σ w ω I)
        ((starRingEnd ℂ (pcCC b κ σ w ω I))⁻¹ • pcLC b κ σ w ω I) =
      -(4 * σ ^ 3 * (κ ^ 2 + ω ^ 2) / (ω ^ 3 * w ^ 2 * (2 * σ - κ) *
          ((2 * σ - κ) ^ 2 + ω ^ 2) * ((2 * σ - κ) ^ 2 + 4 * ω ^ 2))) *
        bautinForm κ σ w (w * ν - σ * κ) := by
  have hj : (I : ℂ) ^ 2 = -1 := I_sq
  have hjc : starRingEnd ℂ I = -I := conj_I
  have h1c : (ω : ℂ) ^ 2 = (σ : ℂ) ^ 2 + (w : ℂ) ^ 2 - 2 * σ * κ := by exact_mod_cast h1
  have h2c : (g : ℂ) * b * w = 2 * σ * ((ω : ℂ) ^ 2 + (κ : ℂ) ^ 2) := by exact_mod_cast h2
  have hR := conj_ofReal
  have hq : star (pcQC b σ w ω I) = pcQC b σ w (-ω) I :=
    pc_star (hR b) (hR σ) (hR w) (hR ω) hjc
  have hdet : κ * (σ ^ 2 + w ^ 2) - g * b * w = -((2 * σ - κ) * ω ^ 2) := by
    linear_combination -h2 - κ * h1
  have hdet0 : κ * (σ ^ 2 + w ^ 2) - g * b * w ≠ 0 := by
    rw [hdet]
    have : 0 < (2 * σ - κ) * ω ^ 2 := by positivity
    linarith
  have hdet' : ((κ * (σ ^ 2 + w ^ 2) - g * b * w : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hdet0
  have hdetC : (κ : ℂ) * ((σ : ℂ) ^ 2 + (w : ℂ) ^ 2) - g * b * w =
      ((κ * (σ ^ 2 + w ^ 2) - g * b * w : ℝ) : ℂ) := by push_cast; ring
  have hc : pcCC b κ σ w ω I = ((-2 * b * w * ω ^ (2:ℕ) : ℝ) : ℂ) + ((-2 * b * κ * w * ω +
        4 * b * σ * w * ω : ℝ) : ℂ) * I := by
    simp only [pcCC]
    push_cast
    ring
  have hΔ : pcDC κ σ ω I = ((3 * κ * ω ^ (2:ℕ) - 6 * σ * ω ^ (2:ℕ) : ℝ) : ℂ) + ((-6 * ω ^ (3:ℕ) : ℝ)
        : ℂ) * I := by
    simp only [pcDC]
    push_cast
    ring
  have hΔ0 : pcDC κ σ ω I ≠ 0 := by
    rw [hΔ]
    intro h
    have h' := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        zero_im] at h'
    have : 0 < ω ^ 3 := by positivity
    linarith
  have hA : IsUnit (jacobianC f 0).det := by
    rw [hJ, pc_det, hdetC]
    exact isUnit_iff_ne_zero.mpr hdet'
  have h2' : IsUnit (shift2 (jacobianC f 0) ω).det := by
    rw [hJ, shift2, pc_det2 hj h1c h2c]
    exact isUnit_iff_ne_zero.mpr hΔ0
  have hr : jacobianC f 0 *ᵥ (((κ * (σ ^ 2 + w ^ 2) - g * b * w : ℝ) : ℂ)⁻¹ •
      pcRC g b κ ν σ w) = bilinC f 0 (pcQC b σ w ω I) (star (pcQC b σ w ω I)) := by
    rw [Matrix.mulVec_smul, hJ, pc_r hj h1c h2c, hB, hq, hdetC, smul_smul,
      inv_mul_cancel₀ hdet', one_smul]
  have hs : shift2 (jacobianC f 0) ω *ᵥ ((pcDC κ σ ω I)⁻¹ • pcSC g b κ ν σ w ω I) =
      bilinC f 0 (pcQC b σ w ω I) (pcQC b σ w ω I) := by
    rw [Matrix.mulVec_smul, hJ, shift2, pc_S hj h1c h2c, hB, smul_smul, inv_mul_cancel₀ hΔ0,
      one_smul]
  have hpair : ∀ (z : ℂ) (v : Fin 3 → ℂ),
      pairing ((starRingEnd ℂ z)⁻¹ • pcLC b κ σ w ω I) v = z⁻¹ * pairing (pcLC b κ σ w ω I) v := by
    intro z v
    simp [pairing_apply, Finset.mul_sum, mul_assoc]
  rw [firstLyapunov_eq_of_solve hA h2' hr hs, (bilinC f 0 _).map_smul, (bilinC f 0 _).map_smul,
    hC, hB, hB, hq, (pairing _).map_smul, (pairing _).map_smul, hpair, hpair, hpair, smul_eq_mul,
    smul_eq_mul]

  rw [(pc_Y1 (hR b) (hR κ) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = ((24 * b * κ ^ (4:ℕ) * σ ^ (3:ℕ) * w - 80 * b * κ ^ (3:ℕ) * σ ^ (4:ℕ) * w +
            104 * b * κ ^ (2:ℕ) * σ ^ (5:ℕ) * w + 40 * b * κ ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) -
            64 * b * κ * σ ^ (6:ℕ) * w - 64 * b * κ * σ ^ (4:ℕ) * w ^ (3:ℕ) + 16 * b * σ ^ (7:ℕ) * w
            + 32 * b * σ ^ (5:ℕ) * w ^ (3:ℕ) + 16 * b * σ ^ (3:ℕ) * w ^ (5:ℕ) : ℝ) : ℂ) +
            ((8 * b * κ ^ (3:ℕ) * σ ^ (3:ℕ) * w * ω - 16 * b * κ ^ (2:ℕ) * σ ^ (4:ℕ) * w * ω +
            8 * b * κ * σ ^ (5:ℕ) * w * ω + 8 * b * κ * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω : ℝ) : ℂ) * I
          by push_cast; ring),
    (pc_Y2 (hR b) (hR κ) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = ((-16 * g * b ^ (2:ℕ) * κ ^ (5:ℕ) * σ ^ (4:ℕ) +
            48 * g * b ^ (2:ℕ) * κ ^ (4:ℕ) * σ ^ (5:ℕ) - 48 * g * b ^ (2:ℕ) * κ ^ (3:ℕ) * σ ^ (6:ℕ)
            + 16 * g * b ^ (2:ℕ) * κ ^ (2:ℕ) * σ ^ (7:ℕ) + 16 * b * κ ^ (6:ℕ) * σ ^ (4:ℕ) * w -
            96 * b * κ ^ (5:ℕ) * σ ^ (5:ℕ) * w + 16 * b * κ ^ (4:ℕ) * ν * σ ^ (6:ℕ) +
            16 * b * κ ^ (4:ℕ) * ν * σ ^ (4:ℕ) * w ^ (2:ℕ) + 192 * b * κ ^ (4:ℕ) * σ ^ (6:ℕ) * w +
            32 * b * κ ^ (4:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) +
            8 * b * κ ^ (3:ℕ) * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w +
            8 * b * κ ^ (3:ℕ) * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) -
            48 * b * κ ^ (3:ℕ) * ν * σ ^ (7:ℕ) - 64 * b * κ ^ (3:ℕ) * ν * σ ^ (5:ℕ) * w ^ (2:ℕ) -
            16 * b * κ ^ (3:ℕ) * ν * σ ^ (3:ℕ) * w ^ (4:ℕ) - 160 * b * κ ^ (3:ℕ) * σ ^ (7:ℕ) * w -
            96 * b * κ ^ (3:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) -
            16 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (6:ℕ) * w -
            16 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) +
            48 * b * κ ^ (2:ℕ) * ν * σ ^ (8:ℕ) + 96 * b * κ ^ (2:ℕ) * ν * σ ^ (6:ℕ) * w ^ (2:ℕ) +
            48 * b * κ ^ (2:ℕ) * ν * σ ^ (4:ℕ) * w ^ (4:ℕ) + 48 * b * κ ^ (2:ℕ) * σ ^ (8:ℕ) * w +
            64 * b * κ ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (3:ℕ) + 16 * b * κ ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (5:ℕ)
            + 8 * b * κ * ν ^ (2:ℕ) * σ ^ (7:ℕ) * w + 16 * b * κ * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ)
            + 8 * b * κ * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) - 16 * b * κ * ν * σ ^ (9:ℕ) -
            48 * b * κ * ν * σ ^ (7:ℕ) * w ^ (2:ℕ) - 48 * b * κ * ν * σ ^ (5:ℕ) * w ^ (4:ℕ) -
            16 * b * κ * ν * σ ^ (3:ℕ) * w ^ (6:ℕ) : ℝ) : ℂ) +
            ((-16 * g * b ^ (2:ℕ) * κ ^ (4:ℕ) * σ ^ (4:ℕ) * ω +
            48 * g * b ^ (2:ℕ) * κ ^ (3:ℕ) * σ ^ (5:ℕ) * ω -
            48 * g * b ^ (2:ℕ) * κ ^ (2:ℕ) * σ ^ (6:ℕ) * ω + 16 * g * b ^ (2:ℕ) * κ * σ ^ (7:ℕ) * ω
            + 16 * b * κ ^ (5:ℕ) * σ ^ (4:ℕ) * w * ω - 96 * b * κ ^ (4:ℕ) * σ ^ (5:ℕ) * w * ω +
            16 * b * κ ^ (3:ℕ) * ν * σ ^ (6:ℕ) * ω +
            16 * b * κ ^ (3:ℕ) * ν * σ ^ (4:ℕ) * w ^ (2:ℕ) * ω +
            192 * b * κ ^ (3:ℕ) * σ ^ (6:ℕ) * w * ω + 32 * b * κ ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω
            + 8 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w * ω +
            8 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω -
            48 * b * κ ^ (2:ℕ) * ν * σ ^ (7:ℕ) * ω -
            64 * b * κ ^ (2:ℕ) * ν * σ ^ (5:ℕ) * w ^ (2:ℕ) * ω -
            16 * b * κ ^ (2:ℕ) * ν * σ ^ (3:ℕ) * w ^ (4:ℕ) * ω -
            160 * b * κ ^ (2:ℕ) * σ ^ (7:ℕ) * w * ω - 96 * b * κ ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) * ω
            - 16 * b * κ * ν ^ (2:ℕ) * σ ^ (6:ℕ) * w * ω -
            16 * b * κ * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω + 48 * b * κ * ν * σ ^ (8:ℕ) * ω +
            96 * b * κ * ν * σ ^ (6:ℕ) * w ^ (2:ℕ) * ω + 48 * b * κ * ν * σ ^ (4:ℕ) * w ^ (4:ℕ) * ω
            + 48 * b * κ * σ ^ (8:ℕ) * w * ω + 64 * b * κ * σ ^ (6:ℕ) * w ^ (3:ℕ) * ω +
            16 * b * κ * σ ^ (4:ℕ) * w ^ (5:ℕ) * ω + 8 * b * ν ^ (2:ℕ) * σ ^ (7:ℕ) * w * ω +
            16 * b * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) * ω +
            8 * b * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) * ω - 16 * b * ν * σ ^ (9:ℕ) * ω -
            48 * b * ν * σ ^ (7:ℕ) * w ^ (2:ℕ) * ω - 48 * b * ν * σ ^ (5:ℕ) * w ^ (4:ℕ) * ω -
            16 * b * ν * σ ^ (3:ℕ) * w ^ (6:ℕ) * ω : ℝ) : ℂ) * I
          by push_cast; ring),
    (pc_Y3 (hR b) (hR κ) (hR σ) (hR w) (hR ω) hjc hj h1c h2c).trans
      (show _ = ((-144 * g * b ^ (2:ℕ) * κ ^ (5:ℕ) * σ ^ (4:ℕ) +
            464 * g * b ^ (2:ℕ) * κ ^ (4:ℕ) * σ ^ (5:ℕ) -
            512 * g * b ^ (2:ℕ) * κ ^ (3:ℕ) * σ ^ (6:ℕ) +
            192 * g * b ^ (2:ℕ) * κ ^ (2:ℕ) * σ ^ (7:ℕ) + 16 * g * b ^ (2:ℕ) * κ * σ ^ (8:ℕ) -
            16 * g * b ^ (2:ℕ) * σ ^ (9:ℕ) + 336 * b * κ ^ (6:ℕ) * σ ^ (4:ℕ) * w +
            128 * b * κ ^ (5:ℕ) * ν * σ ^ (5:ℕ) - 1952 * b * κ ^ (5:ℕ) * σ ^ (5:ℕ) * w -
            96 * b * κ ^ (5:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) +
            64 * b * κ ^ (4:ℕ) * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w - 304 * b * κ ^ (4:ℕ) * ν * σ ^ (6:ℕ) -
            176 * b * κ ^ (4:ℕ) * ν * σ ^ (4:ℕ) * w ^ (2:ℕ) + 4256 * b * κ ^ (4:ℕ) * σ ^ (6:ℕ) * w +
            1120 * b * κ ^ (4:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) -
            88 * b * κ ^ (3:ℕ) * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w -
            24 * b * κ ^ (3:ℕ) * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) +
            80 * b * κ ^ (3:ℕ) * ν * σ ^ (7:ℕ) + 384 * b * κ ^ (3:ℕ) * ν * σ ^ (5:ℕ) * w ^ (2:ℕ) +
            48 * b * κ ^ (3:ℕ) * ν * σ ^ (3:ℕ) * w ^ (4:ℕ) - 4416 * b * κ ^ (3:ℕ) * σ ^ (7:ℕ) * w -
            3104 * b * κ ^ (3:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) -
            192 * b * κ ^ (3:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) -
            48 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (6:ℕ) * w +
            80 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) +
            304 * b * κ ^ (2:ℕ) * ν * σ ^ (8:ℕ) + 96 * b * κ ^ (2:ℕ) * ν * σ ^ (6:ℕ) * w ^ (2:ℕ) -
            208 * b * κ ^ (2:ℕ) * ν * σ ^ (4:ℕ) * w ^ (4:ℕ) + 2192 * b * κ ^ (2:ℕ) * σ ^ (8:ℕ) * w +
            3136 * b * κ ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (3:ℕ) +
            848 * b * κ ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (5:ℕ) + 104 * b * κ * ν ^ (2:ℕ) * σ ^ (7:ℕ) * w +
            80 * b * κ * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) -
            24 * b * κ * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) - 272 * b * κ * ν * σ ^ (9:ℕ) -
            496 * b * κ * ν * σ ^ (7:ℕ) * w ^ (2:ℕ) - 176 * b * κ * ν * σ ^ (5:ℕ) * w ^ (4:ℕ) +
            48 * b * κ * ν * σ ^ (3:ℕ) * w ^ (6:ℕ) - 416 * b * κ * σ ^ (9:ℕ) * w -
            1152 * b * κ * σ ^ (7:ℕ) * w ^ (3:ℕ) - 768 * b * κ * σ ^ (5:ℕ) * w ^ (5:ℕ) -
            96 * b * κ * σ ^ (3:ℕ) * w ^ (7:ℕ) - 32 * b * ν ^ (2:ℕ) * σ ^ (8:ℕ) * w -
            64 * b * ν ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (3:ℕ) - 32 * b * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (5:ℕ)
            + 64 * b * ν * σ ^ (10:ℕ) + 192 * b * ν * σ ^ (8:ℕ) * w ^ (2:ℕ) +
            192 * b * ν * σ ^ (6:ℕ) * w ^ (4:ℕ) + 64 * b * ν * σ ^ (4:ℕ) * w ^ (6:ℕ) +
            96 * b * σ ^ (8:ℕ) * w ^ (3:ℕ) + 160 * b * σ ^ (6:ℕ) * w ^ (5:ℕ) +
            64 * b * σ ^ (4:ℕ) * w ^ (7:ℕ) : ℝ) : ℂ) +
            ((-144 * g * b ^ (2:ℕ) * κ ^ (4:ℕ) * σ ^ (4:ℕ) * ω +
            480 * g * b ^ (2:ℕ) * κ ^ (3:ℕ) * σ ^ (5:ℕ) * ω -
            576 * g * b ^ (2:ℕ) * κ ^ (2:ℕ) * σ ^ (6:ℕ) * ω +
            288 * g * b ^ (2:ℕ) * κ * σ ^ (7:ℕ) * ω - 48 * g * b ^ (2:ℕ) * σ ^ (8:ℕ) * ω +
            144 * b * κ ^ (5:ℕ) * σ ^ (4:ℕ) * w * ω + 192 * b * κ ^ (4:ℕ) * ν * σ ^ (5:ℕ) * ω -
            960 * b * κ ^ (4:ℕ) * σ ^ (5:ℕ) * w * ω +
            96 * b * κ ^ (3:ℕ) * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w * ω -
            624 * b * κ ^ (3:ℕ) * ν * σ ^ (6:ℕ) * ω -
            240 * b * κ ^ (3:ℕ) * ν * σ ^ (4:ℕ) * w ^ (2:ℕ) * ω +
            2208 * b * κ ^ (3:ℕ) * σ ^ (6:ℕ) * w * ω +
            288 * b * κ ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω -
            216 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w * ω -
            24 * b * κ ^ (2:ℕ) * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * ω +
            720 * b * κ ^ (2:ℕ) * ν * σ ^ (7:ℕ) * ω +
            768 * b * κ ^ (2:ℕ) * ν * σ ^ (5:ℕ) * w ^ (2:ℕ) * ω +
            48 * b * κ ^ (2:ℕ) * ν * σ ^ (3:ℕ) * w ^ (4:ℕ) * ω -
            2304 * b * κ ^ (2:ℕ) * σ ^ (7:ℕ) * w * ω -
            1056 * b * κ ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) * ω +
            144 * b * κ * ν ^ (2:ℕ) * σ ^ (6:ℕ) * w * ω +
            144 * b * κ * ν ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * ω - 336 * b * κ * ν * σ ^ (8:ℕ) * ω -
            672 * b * κ * ν * σ ^ (6:ℕ) * w ^ (2:ℕ) * ω -
            336 * b * κ * ν * σ ^ (4:ℕ) * w ^ (4:ℕ) * ω + 1104 * b * κ * σ ^ (8:ℕ) * w * ω +
            1056 * b * κ * σ ^ (6:ℕ) * w ^ (3:ℕ) * ω + 144 * b * κ * σ ^ (4:ℕ) * w ^ (5:ℕ) * ω -
            24 * b * ν ^ (2:ℕ) * σ ^ (7:ℕ) * w * ω - 48 * b * ν ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (3:ℕ) * ω
            - 24 * b * ν ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) * ω + 48 * b * ν * σ ^ (9:ℕ) * ω +
            144 * b * ν * σ ^ (7:ℕ) * w ^ (2:ℕ) * ω + 144 * b * ν * σ ^ (5:ℕ) * w ^ (4:ℕ) * ω +
            48 * b * ν * σ ^ (3:ℕ) * w ^ (6:ℕ) * ω - 192 * b * σ ^ (9:ℕ) * w * ω -
            288 * b * σ ^ (7:ℕ) * w ^ (3:ℕ) * ω - 96 * b * σ ^ (5:ℕ) * w ^ (5:ℕ) * ω : ℝ) : ℂ) * I
          by push_cast; ring), hc, hΔ, re_projCombination_eq]
  · rw [pc_key h1 h2, show (-2 * b * w * ω ^ (2:ℕ)) ^ 2 + (-2 * b * κ * w * ω +
        4 * b * σ * w * ω) ^ 2 =
        4 * b ^ 2 * w ^ 2 * ω ^ 2 * ((2 * σ - κ) ^ 2 + ω ^ 2) by ring,
      show (3 * κ * ω ^ (2:ℕ) - 6 * σ * ω ^ (2:ℕ)) ^ 2 + (-6 * ω ^ (3:ℕ)) ^ 2 = 9 * ω ^ 4 * ((2 * σ
            - κ) ^ 2 + 4 * ω ^ 2) by ring]
    exact pc_final hb.ne' hω.ne' hw.ne' ha.ne' (by positivity) (by linear_combination hdet) rfl
  · exact hdet0
  · have : 0 < b * w * ω := by positivity
    positivity
  · have : 0 < ω ^ 3 := by positivity
    positivity


end Internal
end PSC
end powerlib.GFM.Line
