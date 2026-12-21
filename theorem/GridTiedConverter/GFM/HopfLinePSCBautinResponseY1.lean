import theorem.GridTiedConverter.GFM.HopfLinePSCBautinCriticalVectors

/-! # Hopf and fold points of power synchronization on a dynamic line, part `BautinResponseY1`

Part `BautinResponseY1` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `pc_det2` — theorem
* `pc_norm` — `star (pcLC B K S W O j) ⬝ᵥ pcQC B S W O j = pcCC B K S W O j`
* `pc_Y1` — theorem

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

@[tmio M, powerlib_domain] theorem pc_det2 {G B K S W O j : ℂ}
    (hj : j ^ 2 = -1) (h1 : O ^ 2 = S ^ 2 + W ^ 2 - 2 * S * K)
    (h2 : G * B * W = 2 * S * (O ^ 2 + K ^ 2)) :
    ((2 * O * j) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - pcJ G B K S W).det = pcDC K S O j := by
  simp only [Matrix.det_fin_three, pcJ, pcDC, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  linear_combination (1) * h2 + (-4 * K * j ^ (2:ℕ) - 3 * K + 8 * S * j ^ (2:ℕ) + 8 * S +
      8 * O * j ^ (3:ℕ) + 6 * O * j) * h1 + (8 * K ^ (2:ℕ) * S - 20 * K * S ^ (2:ℕ) -
      16 * K * S * O * j - 4 * K * W ^ (2:ℕ) + 8 * S ^ (3:ℕ) + 8 * S ^ (2:ℕ) * O * j +
      8 * S * W ^ (2:ℕ) + 8 * W ^ (2:ℕ) * O * j) * hj

@[tmio M, powerlib_domain] theorem pc_norm {B K S W O j : ℂ}
    (hB : starRingEnd ℂ B = B) (hK : starRingEnd ℂ K = K) (hS : starRingEnd ℂ S = S)
    (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j)
    (hj : j ^ 2 = -1) (h1 : O ^ 2 = S ^ 2 + W ^ 2 - 2 * S * K) :
    star (pcLC B K S W O j) ⬝ᵥ pcQC B S W O j = pcCC B K S W O j := by
  simp only [Pi.star_apply, RCLike.star_def, pcLC, pcQC, pcCC, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul, map_sub, map_neg, hB, hK,
      hS, hW, hO, hjc]
  linear_combination (3 * B * W * j ^ (2:ℕ) + 2 * B * W) * h1 + (-6 * B * K * S * W +
      3 * B * S ^ (2:ℕ) * W + 3 * B * W ^ (3:ℕ)) * hj

@[tmio M, powerlib_domain] theorem pc_Y1 {G B K S W O j : ℂ}
    (hB : starRingEnd ℂ B = B) (hK : starRingEnd ℂ K = K) (hS : starRingEnd ℂ S = S)
    (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j)
    (hj : j ^ 2 = -1) (h1 : O ^ 2 = S ^ 2 + W ^ 2 - 2 * S * K)
    (h2 : G * B * W = 2 * S * (O ^ 2 + K ^ 2)) :
    pairing (pcLC B K S W O j) (pcTri G B K (pcQC B S W O j) (pcQC B S W O j) (pcQC B S W (-O) j)) =
      (24 * B * K ^ (4:ℕ) * S ^ (3:ℕ) * W - 80 * B * K ^ (3:ℕ) * S ^ (4:ℕ) * W +
        104 * B * K ^ (2:ℕ) * S ^ (5:ℕ) * W + 40 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) -
        64 * B * K * S ^ (6:ℕ) * W - 64 * B * K * S ^ (4:ℕ) * W ^ (3:ℕ) + 16 * B * S ^ (7:ℕ) * W +
        32 * B * S ^ (5:ℕ) * W ^ (3:ℕ) + 16 * B * S ^ (3:ℕ) * W ^ (5:ℕ)) +
        (8 * B * K ^ (3:ℕ) * S ^ (3:ℕ) * W * O - 16 * B * K ^ (2:ℕ) * S ^ (4:ℕ) * W * O +
        8 * B * K * S ^ (5:ℕ) * W * O + 8 * B * K * S ^ (3:ℕ) * W ^ (3:ℕ) * O) * j := by
  simp only [pairing_apply, pcLC, pcTri, pcQC, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.vecHead, Matrix.cons_val_fin_one, map_mul, map_sub, map_neg, hB, hK, hS, hW, hO, hjc]
  linear_combination (3 * B * S ^ (4:ℕ) * W + 4 * B * S ^ (3:ℕ) * W * O * j +
      6 * B * S ^ (2:ℕ) * W ^ (3:ℕ) + 2 * B * S ^ (2:ℕ) * W * O ^ (2:ℕ) * j ^ (2:ℕ) +
      4 * B * S * W ^ (3:ℕ) * O * j + 4 * B * S * W * O ^ (3:ℕ) * j ^ (3:ℕ) + 3 * B * W ^ (5:ℕ) +
      6 * B * W ^ (3:ℕ) * O ^ (2:ℕ) * j ^ (2:ℕ) + 3 * B * W * O ^ (4:ℕ) * j ^ (4:ℕ)) * h2 +
      (-12 * B * K ^ (3:ℕ) * S ^ (2:ℕ) * W * j ^ (4:ℕ) -
      8 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W * j ^ (6:ℕ) + 30 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W * j ^ (4:ℕ)
      + 4 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W * j ^ (2:ℕ) -
      4 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W * O * j ^ (7:ℕ) +
      8 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W * O * j ^ (3:ℕ) +
      6 * B * K ^ (2:ℕ) * S * W ^ (3:ℕ) * j ^ (4:ℕ) + 12 * B * K ^ (2:ℕ) * S * W ^ (3:ℕ) * j ^ (2:ℕ)
      + 6 * B * K ^ (2:ℕ) * S * W * O ^ (2:ℕ) * j ^ (4:ℕ) + 8 * B * K * S ^ (4:ℕ) * W * j ^ (6:ℕ) -
      32 * B * K * S ^ (4:ℕ) * W * j ^ (4:ℕ) - 8 * B * K * S ^ (4:ℕ) * W * j ^ (2:ℕ) +
      4 * B * K * S ^ (3:ℕ) * W * O * j ^ (7:ℕ) - 2 * B * K * S ^ (3:ℕ) * W * O * j ^ (5:ℕ) -
      16 * B * K * S ^ (3:ℕ) * W * O * j ^ (3:ℕ) + 8 * B * K * S ^ (2:ℕ) * W ^ (3:ℕ) * j ^ (6:ℕ) -
      16 * B * K * S ^ (2:ℕ) * W ^ (3:ℕ) * j ^ (4:ℕ) -
      24 * B * K * S ^ (2:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) +
      4 * B * K * S ^ (2:ℕ) * W * O ^ (2:ℕ) * j ^ (6:ℕ) -
      12 * B * K * S ^ (2:ℕ) * W * O ^ (2:ℕ) * j ^ (4:ℕ) + 4 * B * K * S * W ^ (3:ℕ) * O * j ^ (7:ℕ)
      + 6 * B * K * S * W ^ (3:ℕ) * O * j ^ (5:ℕ) + 2 * B * K * S * W * O ^ (3:ℕ) * j ^ (7:ℕ) -
      2 * B * S ^ (5:ℕ) * W * j ^ (6:ℕ) + 10 * B * S ^ (5:ℕ) * W * j ^ (4:ℕ) +
      2 * B * S ^ (5:ℕ) * W * j ^ (2:ℕ) + 6 * B * S ^ (5:ℕ) * W - B * S ^ (4:ℕ) * W * O * j ^ (7:ℕ)
      + B * S ^ (4:ℕ) * W * O * j ^ (5:ℕ) + 9 * B * S ^ (4:ℕ) * W * O * j ^ (3:ℕ) +
      8 * B * S ^ (4:ℕ) * W * O * j - 4 * B * S ^ (3:ℕ) * W ^ (3:ℕ) * j ^ (6:ℕ) +
      12 * B * S ^ (3:ℕ) * W ^ (3:ℕ) * j ^ (4:ℕ) + 12 * B * S ^ (3:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) +
      12 * B * S ^ (3:ℕ) * W ^ (3:ℕ) - 2 * B * S ^ (3:ℕ) * W * O ^ (2:ℕ) * j ^ (6:ℕ) +
      10 * B * S ^ (3:ℕ) * W * O ^ (2:ℕ) * j ^ (4:ℕ) + 4 * B * S ^ (3:ℕ) * W * O ^ (2:ℕ) * j ^ (2:ℕ)
      - 2 * B * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j ^ (7:ℕ) -
      2 * B * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j ^ (5:ℕ) + 6 * B * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j ^ (3:ℕ)
      + 8 * B * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j - B * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j ^ (7:ℕ) +
      B * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j ^ (5:ℕ) + 8 * B * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j ^ (3:ℕ) -
      2 * B * S * W ^ (5:ℕ) * j ^ (6:ℕ) + 2 * B * S * W ^ (5:ℕ) * j ^ (4:ℕ) +
      10 * B * S * W ^ (5:ℕ) * j ^ (2:ℕ) + 6 * B * S * W ^ (5:ℕ) -
      2 * B * S * W ^ (3:ℕ) * O ^ (2:ℕ) * j ^ (6:ℕ) + 2 * B * S * W ^ (3:ℕ) * O ^ (2:ℕ) * j ^ (4:ℕ)
      + 12 * B * S * W ^ (3:ℕ) * O ^ (2:ℕ) * j ^ (2:ℕ) - 2 * B * S * W * O ^ (4:ℕ) * j ^ (6:ℕ) +
      6 * B * S * W * O ^ (4:ℕ) * j ^ (4:ℕ) - B * W ^ (5:ℕ) * O * j ^ (7:ℕ) -
      3 * B * W ^ (5:ℕ) * O * j ^ (5:ℕ) - 3 * B * W ^ (5:ℕ) * O * j ^ (3:ℕ) -
      B * W ^ (3:ℕ) * O ^ (3:ℕ) * j ^ (7:ℕ) - 3 * B * W ^ (3:ℕ) * O ^ (3:ℕ) * j ^ (5:ℕ) -
      B * W * O ^ (5:ℕ) * j ^ (7:ℕ)) * h1 + (24 * B * K ^ (4:ℕ) * S ^ (3:ℕ) * W * j ^ (2:ℕ) -
      24 * B * K ^ (4:ℕ) * S ^ (3:ℕ) * W + 16 * B * K ^ (3:ℕ) * S ^ (4:ℕ) * W * j ^ (4:ℕ) -
      88 * B * K ^ (3:ℕ) * S ^ (4:ℕ) * W * j ^ (2:ℕ) + 80 * B * K ^ (3:ℕ) * S ^ (4:ℕ) * W +
      8 * B * K ^ (3:ℕ) * S ^ (3:ℕ) * W * O * j ^ (5:ℕ) -
      8 * B * K ^ (3:ℕ) * S ^ (3:ℕ) * W * O * j ^ (3:ℕ) - 8 * B * K ^ (3:ℕ) * S ^ (3:ℕ) * W * O * j
      - 24 * B * K ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) -
      24 * B * K ^ (2:ℕ) * S ^ (5:ℕ) * W * j ^ (4:ℕ) +
      118 * B * K ^ (2:ℕ) * S ^ (5:ℕ) * W * j ^ (2:ℕ) - 98 * B * K ^ (2:ℕ) * S ^ (5:ℕ) * W -
      12 * B * K ^ (2:ℕ) * S ^ (4:ℕ) * W * O * j ^ (5:ℕ) +
      16 * B * K ^ (2:ℕ) * S ^ (4:ℕ) * W * O * j ^ (3:ℕ) +
      24 * B * K ^ (2:ℕ) * S ^ (4:ℕ) * W * O * j -
      24 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * j ^ (4:ℕ) +
      92 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) -
      28 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) -
      12 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j ^ (5:ℕ) +
      8 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j +
      6 * B * K ^ (2:ℕ) * S * W ^ (5:ℕ) * j ^ (2:ℕ) + 6 * B * K ^ (2:ℕ) * S * W ^ (5:ℕ) +
      12 * B * K * S ^ (6:ℕ) * W * j ^ (4:ℕ) - 64 * B * K * S ^ (6:ℕ) * W * j ^ (2:ℕ) +
      52 * B * K * S ^ (6:ℕ) * W + 6 * B * K * S ^ (5:ℕ) * W * O * j ^ (5:ℕ) -
      10 * B * K * S ^ (5:ℕ) * W * O * j ^ (3:ℕ) - 24 * B * K * S ^ (5:ℕ) * W * O * j +
      24 * B * K * S ^ (4:ℕ) * W ^ (3:ℕ) * j ^ (4:ℕ) -
      96 * B * K * S ^ (4:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) + 40 * B * K * S ^ (4:ℕ) * W ^ (3:ℕ) +
      12 * B * K * S ^ (3:ℕ) * W ^ (3:ℕ) * O * j ^ (5:ℕ) -
      4 * B * K * S ^ (3:ℕ) * W ^ (3:ℕ) * O * j ^ (3:ℕ) - 24 * B * K * S ^ (3:ℕ) * W ^ (3:ℕ) * O * j
      + 12 * B * K * S ^ (2:ℕ) * W ^ (5:ℕ) * j ^ (4:ℕ) -
      32 * B * K * S ^ (2:ℕ) * W ^ (5:ℕ) * j ^ (2:ℕ) - 12 * B * K * S ^ (2:ℕ) * W ^ (5:ℕ) +
      6 * B * K * S * W ^ (5:ℕ) * O * j ^ (5:ℕ) + 6 * B * K * S * W ^ (5:ℕ) * O * j ^ (3:ℕ) -
      2 * B * S ^ (7:ℕ) * W * j ^ (4:ℕ) + 12 * B * S ^ (7:ℕ) * W * j ^ (2:ℕ) -
      10 * B * S ^ (7:ℕ) * W - B * S ^ (6:ℕ) * W * O * j ^ (5:ℕ) +
      2 * B * S ^ (6:ℕ) * W * O * j ^ (3:ℕ) + 7 * B * S ^ (6:ℕ) * W * O * j -
      6 * B * S ^ (5:ℕ) * W ^ (3:ℕ) * j ^ (4:ℕ) + 28 * B * S ^ (5:ℕ) * W ^ (3:ℕ) * j ^ (2:ℕ) -
      14 * B * S ^ (5:ℕ) * W ^ (3:ℕ) - 3 * B * S ^ (4:ℕ) * W ^ (3:ℕ) * O * j ^ (5:ℕ) +
      2 * B * S ^ (4:ℕ) * W ^ (3:ℕ) * O * j ^ (3:ℕ) + 13 * B * S ^ (4:ℕ) * W ^ (3:ℕ) * O * j -
      6 * B * S ^ (3:ℕ) * W ^ (5:ℕ) * j ^ (4:ℕ) + 20 * B * S ^ (3:ℕ) * W ^ (5:ℕ) * j ^ (2:ℕ) +
      2 * B * S ^ (3:ℕ) * W ^ (5:ℕ) - 3 * B * S ^ (2:ℕ) * W ^ (5:ℕ) * O * j ^ (5:ℕ) -
      2 * B * S ^ (2:ℕ) * W ^ (5:ℕ) * O * j ^ (3:ℕ) + 5 * B * S ^ (2:ℕ) * W ^ (5:ℕ) * O * j -
      2 * B * S * W ^ (7:ℕ) * j ^ (4:ℕ) + 4 * B * S * W ^ (7:ℕ) * j ^ (2:ℕ) + 6 * B * S * W ^ (7:ℕ)
      - B * W ^ (7:ℕ) * O * j ^ (5:ℕ) - 2 * B * W ^ (7:ℕ) * O * j ^ (3:ℕ) -
      B * W ^ (7:ℕ) * O * j) * hj


end Internal
end PSC
end powerlib.GFM.Line
