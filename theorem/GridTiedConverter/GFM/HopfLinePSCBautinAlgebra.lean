import theorem.GridTiedConverter.GFM.HopfLinePSCBautinKey

/-! # Hopf and fold points of power synchronization on a dynamic line, part `BautinAlgebra`

Part `BautinAlgebra` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `pc_star` — `star (pcQC B S W O j) = pcQC B S W (-O) j`
* `pc_det` — `(pcJ G B K S W).det = K * (S ^ 2 + W ^ 2) - G * B * W`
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
