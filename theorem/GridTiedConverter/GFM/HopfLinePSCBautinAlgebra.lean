import theorem.GridTiedConverter.GFM.HopfLinePSCBautinKey

/-! # Hopf and fold points of power synchronization on a dynamic line, part `BautinAlgebra`

Part `BautinAlgebra` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `pc_star` — `star (pcQC B S W O j) = pcQC B S W (-O) j`
* `pc_det` — `(pcJ G B K S W).det = K * (S ^ 2 + W ^ 2) - G * B * W`
* `pc_re` — The real part of the combination of the projection formula.
* `pc_final` — theorem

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

@[tmio M, powerlib_domain] theorem pc_star {B S W O j : ℂ}
    (hB : starRingEnd ℂ B = B) (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W)
    (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j) :
    star (pcQC B S W O j) = pcQC B S W (-O) j := by
  ext k
  fin_cases k <;> simp only [Pi.star_apply, RCLike.star_def, pcQC, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul, map_add, map_pow, hB, hS,
      hW, hO, hjc] <;> ring

@[tmio M, powerlib_domain] theorem pc_det {G B K S W : ℂ} :
    (pcJ G B K S W).det = K * (S ^ 2 + W ^ 2) - G * B * W := by
  simp only [Matrix.det_fin_three, pcJ, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The real part of the combination of the projection formula. -/
@[tmio M, powerlib_domain] theorem pc_re (cr ci dr di y1r y1i y2r y2i y3r y3i e : ℝ)
    (he : e ≠ 0) (hc : cr ^ 2 + ci ^ 2 ≠ 0) (hd : dr ^ 2 + di ^ 2 ≠ 0) :
    (((cr : ℂ) + ci * I)⁻¹ * ((y1r : ℂ) + y1i * I) -
        2 * ((e : ℂ)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y2r : ℂ) + y2i * I))) +
        ((dr : ℂ) + di * I)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y3r : ℂ) + y3i * I))).re =
      pcZ cr ci dr di y1r y1i y2r y2i y3r y3i e / (e * ((cr ^ 2 + ci ^ 2) * (dr ^ 2 + di ^ 2))) :=
            by
  unfold pcZ
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
      sub_zero, zero_add, add_zero, mul_one, neg_zero, zero_div]
  have hc' : cr * cr + ci * ci ≠ 0 := by rw [← sq, ← sq]; exact hc
  have hd' : dr * dr + di * di ≠ 0 := by rw [← sq, ← sq]; exact hd
  have he' : e * e + 0 * 0 ≠ 0 := by simpa using mul_ne_zero he he
  field_simp
  ring

@[tmio M, powerlib_domain] theorem pc_final {Z e b σ ω w κ a B : ℝ} (hb : b ≠ 0)
    (hω : ω ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) (hK1 : a ^ 2 + ω ^ 2 ≠ 0) (he : e = -(a * ω ^ 2))
    (key : Z = 288 * σ ^ 3 * b ^ 2 * ω ^ 6 * (κ ^ 2 + ω ^ 2) * B) :
    1 / (2 * ω) * (Z / (e * ((4 * b ^ 2 * w ^ 2 * ω ^ 2 * (a ^ 2 + ω ^ 2)) *
        (9 * ω ^ 4 * (a ^ 2 + 4 * ω ^ 2))))) =
      -(4 * σ ^ 3 * (κ ^ 2 + ω ^ 2) / (ω ^ 3 * w ^ 2 * a * (a ^ 2 + ω ^ 2) * (a ^ 2 + 4 * ω ^ 2))) *
        B := by
  rw [key, he]
  field_simp
  ring


end Internal
end PSC
end powerlib.GFM.Line
