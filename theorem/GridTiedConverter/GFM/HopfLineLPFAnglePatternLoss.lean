import theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternPairing

/-! # The rotated pattern of the VSM with a power filter, part `Loss`

Part `Loss` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`; the model boundary,
the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`.

Results
* `AnglePattern.loss_trilin_pairing` — Lossless `⟨p̃, C(q, q, q̄)⟩` reduced.
* `AnglePattern.loss_bilin_pairing` — Lossless `⟨p̃, B(q, r̄)⟩` reduced.
* `AnglePattern.loss_shift_pairing` — Lossless `⟨p̃, B(q̄, s̄)⟩` reduced.
* `AnglePattern.loss_pairing_eq` — Lossless pairing `⟨p̃, q⟩` reduced.
* `AnglePattern.loss_shiftDet_eq` — Lossless `χ(2jO)` reduced.
* `AnglePattern.loss_det_eq` — Lossless `a₀` reduced.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix


/-- Lossless `⟨p̃, C(q, q, q̄)⟩` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_trilin_pairing {c d K g w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 2 * w) * (angleVecP c d g 0 w (-O) j ⬝ᵥ AnglePattern.trilin c g K (angleVecQ d 0 w O j)
        (angleVecQ d 0 w O j) (angleVecQ d 0 w (-O) j)) =
      -(w * c * (w ^ 2 - O ^ 2) ^ 4 * AngleKey.lossTrilin c K O) := by
  simp only [angleVecP, angleVecQ, AnglePattern.trilin, AngleKey.lossTrilin, dotProduct,
      Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-4 * c * w ^ (7:ℕ) + 12 * c * w ^ (5:ℕ) * O ^ (2:ℕ) -
    12 * c * w ^ (3:ℕ) * O ^ (4:ℕ) + 4 * c * w * O ^ (6:ℕ)) * hg0 +
    (c ^ (3:ℕ) * K * w * O ^ (8:ℕ) * j ^ (6:ℕ) +
    4 * c ^ (3:ℕ) * K * w ^ (3:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) -
    c ^ (3:ℕ) * K * w * O ^ (8:ℕ) * j ^ (4:ℕ) -
    4 * c ^ (3:ℕ) * g * w ^ (2:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) +
    6 * c ^ (3:ℕ) * K * w ^ (5:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (3:ℕ) * K * w ^ (3:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) +
    c ^ (3:ℕ) * K * w * O ^ (8:ℕ) * j ^ (2:ℕ) -
    12 * c ^ (3:ℕ) * g * w ^ (4:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    4 * c ^ (3:ℕ) * g * w ^ (2:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) +
    4 * c ^ (3:ℕ) * K * w ^ (7:ℕ) * O ^ (2:ℕ) - 6 * c ^ (3:ℕ) * K * w ^ (5:ℕ) * O ^ (4:ℕ) +
    4 * c ^ (3:ℕ) * K * w ^ (3:ℕ) * O ^ (6:ℕ) - c ^ (3:ℕ) * K * w * O ^ (8:ℕ) -
    12 * c ^ (3:ℕ) * g * w ^ (6:ℕ) * O ^ (2:ℕ) + 12 * c ^ (3:ℕ) * g * w ^ (4:ℕ) * O ^ (4:ℕ) -
    4 * c ^ (3:ℕ) * g * w ^ (2:ℕ) * O ^ (6:ℕ)) * hj

/-- Lossless `⟨p̃, B(q, r̄)⟩` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_bilin_pairing {c d K g N w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 4 * w ^ 2) * (angleVecP c d g 0 w (-O) j ⬝ᵥ AnglePattern.bilin c g N (angleVecQ d 0 w O j)
        (AnglePattern.solveJ c K g 0 w (AnglePattern.bilin c g N (angleVecQ d 0 w O j) (angleVecQ d
            0 w (-O) j)))) =
      -(c ^ 2 * (w ^ 2 - O ^ 2) ^ 4 * AngleKey.lossBilinRed c K N w O) := by
  simp only [angleVecP, angleVecQ, AnglePattern.bilin, AnglePattern.solveJ, AngleKey.lossBilinRed,
      dotProduct, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-c ^ (4:ℕ) * w ^ (10:ℕ) * O ^ (2:ℕ) + 5 * c ^ (4:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) -
    c ^ (2:ℕ) * w ^ (10:ℕ) * O ^ (4:ℕ) - 10 * c ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) +
    5 * c ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (6:ℕ) + 10 * c ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) -
    10 * c ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (8:ℕ) - 5 * c ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) +
    10 * c ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (10:ℕ) + c ^ (4:ℕ) * O ^ (12:ℕ) -
    5 * c ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (12:ℕ) + c ^ (2:ℕ) * O ^ (14:ℕ) +
    c ^ (4:ℕ) * K * w ^ (8:ℕ) * O ^ (2:ℕ) - 4 * c ^ (4:ℕ) * K * w ^ (6:ℕ) * O ^ (4:ℕ) +
    6 * c ^ (4:ℕ) * K * w ^ (4:ℕ) * O ^ (6:ℕ) - 4 * c ^ (4:ℕ) * K * w ^ (2:ℕ) * O ^ (8:ℕ) +
    c ^ (4:ℕ) * K * O ^ (10:ℕ) - c ^ (4:ℕ) * g * w ^ (9:ℕ) +
    4 * c ^ (4:ℕ) * g * w ^ (7:ℕ) * O ^ (2:ℕ) - 6 * c ^ (4:ℕ) * g * w ^ (5:ℕ) * O ^ (4:ℕ) +
    4 * c ^ (4:ℕ) * g * w ^ (3:ℕ) * O ^ (6:ℕ) - c ^ (4:ℕ) * g * w * O ^ (8:ℕ)) * hg0 +
    (((c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    c ^ (6:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    4 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) -
    c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) -
    c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    4 * c ^ (6:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) -
    c ^ (6:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ)) +
    (6 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) +
    c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) +
    c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) +
    6 * c ^ (6:ℕ) * K * g * w ^ (7:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (6:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) +
    c ^ (6:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ))) +
    ((4 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (10:ℕ) * O ^ (2:ℕ) -
    6 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) +
    4 * c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) -
    c ^ (6:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) -
    6 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    4 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ)) +
    (4 * c ^ (6:ℕ) * K * g * w ^ (9:ℕ) * O ^ (2:ℕ) - 6 * c ^ (6:ℕ) * K * g * w ^ (7:ℕ) * O ^ (4:ℕ) +
    4 * c ^ (6:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) - c ^ (6:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) -
    4 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (2:ℕ) +
    6 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) -
    4 * c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) +
    c ^ (6:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ)))) * hj

/-- Lossless `⟨p̃, B(q̄, s̄)⟩` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_shift_pairing {c d K g N w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hd : c * d = O ^ 2)
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 5 * w ^ 2) * (angleVecP c d g 0 w (-O) j ⬝ᵥ AnglePattern.bilin c g N (angleVecQ d 0 w (-O)
        j)
        (AnglePattern.solveShift c d K g 0 w O j (AnglePattern.bilin c g N (angleVecQ d 0 w O j)
            (angleVecQ d 0 w O j)))) =
      (w ^ 2 - O ^ 2) ^ 4 * (AngleKey.lossShiftRe c K N w O + AngleKey.lossShiftIm c K N w O
          * j) := by
  simp only [angleVecP, angleVecQ, AnglePattern.bilin, AnglePattern.solveShift,
      AngleKey.lossShiftRe, AngleKey.lossShiftIm, dotProduct, Fin.sum_univ_five,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (((2 * c ^ (5:ℕ) * d * w ^ (10:ℕ) * O * j -
    8 * c ^ (5:ℕ) * d * w ^ (8:ℕ) * O ^ (3:ℕ) * j - 8 * c ^ (4:ℕ) * w ^ (10:ℕ) * O ^ (3:ℕ) * j +
    12 * c ^ (5:ℕ) * d * w ^ (6:ℕ) * O ^ (5:ℕ) * j + 32 * c ^ (4:ℕ) * w ^ (8:ℕ) * O ^ (5:ℕ) * j -
    8 * c ^ (5:ℕ) * d * w ^ (4:ℕ) * O ^ (7:ℕ) * j - 48 * c ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (7:ℕ) * j +
    2 * c ^ (5:ℕ) * d * w ^ (2:ℕ) * O ^ (9:ℕ) * j) + ((32 * c ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (9:ℕ) * j -
    8 * c ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (11:ℕ) * j - 3 * c ^ (5:ℕ) * w ^ (10:ℕ) * O ^ (2:ℕ) -
    4 * c ^ (4:ℕ) * d * w ^ (10:ℕ) * O ^ (2:ℕ)) + (15 * c ^ (5:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) +
    16 * c ^ (4:ℕ) * d * w ^ (8:ℕ) * O ^ (4:ℕ) + c ^ (3:ℕ) * w ^ (10:ℕ) * O ^ (4:ℕ) -
    18 * c ^ (5:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) - 24 * c ^ (4:ℕ) * d * w ^ (6:ℕ) * O ^ (6:ℕ)))) +
    (((-c ^ (3:ℕ) * w ^ (8:ℕ) * O ^ (6:ℕ) - 6 * c ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) +
    16 * c ^ (4:ℕ) * d * w ^ (4:ℕ) * O ^ (8:ℕ) + 6 * c ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (8:ℕ)) +
    (21 * c ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) - 4 * c ^ (4:ℕ) * d * w ^ (2:ℕ) * O ^ (10:ℕ) -
    22 * c ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (10:ℕ) - 9 * c ^ (5:ℕ) * O ^ (12:ℕ) +
    25 * c ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (12:ℕ))) + ((-9 * c ^ (3:ℕ) * O ^ (14:ℕ) +
    3 * c ^ (5:ℕ) * K * w ^ (8:ℕ) * O ^ (2:ℕ) - 18 * c ^ (5:ℕ) * K * w ^ (4:ℕ) * O ^ (6:ℕ) +
    24 * c ^ (5:ℕ) * K * w ^ (2:ℕ) * O ^ (8:ℕ)) + (-9 * c ^ (5:ℕ) * K * O ^ (10:ℕ) +
    c ^ (5:ℕ) * g * w ^ (9:ℕ) + 6 * c ^ (5:ℕ) * g * w ^ (5:ℕ) * O ^ (4:ℕ) -
    16 * c ^ (5:ℕ) * g * w ^ (3:ℕ) * O ^ (6:ℕ) + 9 * c ^ (5:ℕ) * g * w * O ^ (8:ℕ))))) * hg0 +
    ((((2 * c ^ (6:ℕ) * w ^ (12:ℕ) * O ^ (3:ℕ) * j - 10 * c ^ (6:ℕ) * w ^ (10:ℕ) * O ^ (5:ℕ) * j +
    2 * c ^ (4:ℕ) * w ^ (12:ℕ) * O ^ (5:ℕ) * j + 20 * c ^ (6:ℕ) * w ^ (8:ℕ) * O ^ (7:ℕ) * j) +
    (-10 * c ^ (4:ℕ) * w ^ (10:ℕ) * O ^ (7:ℕ) * j - 20 * c ^ (6:ℕ) * w ^ (6:ℕ) * O ^ (9:ℕ) * j +
    20 * c ^ (4:ℕ) * w ^ (8:ℕ) * O ^ (9:ℕ) * j + 10 * c ^ (6:ℕ) * w ^ (4:ℕ) * O ^ (11:ℕ) * j -
    20 * c ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (11:ℕ) * j)) + ((-2 * c ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (13:ℕ) * j +
    10 * c ^ (4:ℕ) * w ^ (4:ℕ) * O ^ (13:ℕ) * j - 2 * c ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (15:ℕ) * j -
    4 * c ^ (5:ℕ) * w ^ (12:ℕ) * O ^ (4:ℕ)) + (20 * c ^ (5:ℕ) * w ^ (10:ℕ) * O ^ (6:ℕ) -
    4 * c ^ (3:ℕ) * w ^ (12:ℕ) * O ^ (6:ℕ) - 40 * c ^ (5:ℕ) * w ^ (8:ℕ) * O ^ (8:ℕ) +
    20 * c ^ (3:ℕ) * w ^ (10:ℕ) * O ^ (8:ℕ) + 40 * c ^ (5:ℕ) * w ^ (6:ℕ) * O ^ (10:ℕ)))) +
    (((-40 * c ^ (3:ℕ) * w ^ (8:ℕ) * O ^ (10:ℕ) - 20 * c ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (12:ℕ) +
    40 * c ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (12:ℕ) + 4 * c ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (14:ℕ)) +
    (-20 * c ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (14:ℕ) + 4 * c ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (16:ℕ) +
    2 * c ^ (6:ℕ) * K * w ^ (12:ℕ) * O * j - 10 * c ^ (6:ℕ) * K * w ^ (10:ℕ) * O ^ (3:ℕ) * j +
    20 * c ^ (6:ℕ) * K * w ^ (8:ℕ) * O ^ (5:ℕ) * j)) +
    ((-20 * c ^ (6:ℕ) * K * w ^ (6:ℕ) * O ^ (7:ℕ) * j +
    10 * c ^ (6:ℕ) * K * w ^ (4:ℕ) * O ^ (9:ℕ) * j - 2 * c ^ (6:ℕ) * K * w ^ (2:ℕ) * O ^ (11:ℕ) * j
    - 4 * c ^ (5:ℕ) * K * w ^ (12:ℕ) * O ^ (2:ℕ)) + (20 * c ^ (5:ℕ) * K * w ^ (10:ℕ) * O ^ (4:ℕ) -
    40 * c ^ (5:ℕ) * K * w ^ (8:ℕ) * O ^ (6:ℕ) + 40 * c ^ (5:ℕ) * K * w ^ (6:ℕ) * O ^ (8:ℕ) -
    20 * c ^ (5:ℕ) * K * w ^ (4:ℕ) * O ^ (10:ℕ) +
    4 * c ^ (5:ℕ) * K * w ^ (2:ℕ) * O ^ (12:ℕ))))) * hd +
    (((((8 * c ^ (6:ℕ) * g * w ^ (3:ℕ) * O ^ (11:ℕ) * j ^ (9:ℕ) -
    4 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) * j ^ (8:ℕ) +
    4 * c ^ (7:ℕ) * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (8:ℕ) +
    4 * c ^ (6:ℕ) * d * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (8:ℕ) +
    2 * c ^ (7:ℕ) * d * g * w ^ (3:ℕ) * O ^ (9:ℕ) * j ^ (7:ℕ)) +
    (32 * c ^ (6:ℕ) * g * w ^ (5:ℕ) * O ^ (9:ℕ) * j ^ (7:ℕ) -
    8 * c ^ (6:ℕ) * g * w ^ (3:ℕ) * O ^ (11:ℕ) * j ^ (7:ℕ) -
    17 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    16 * c ^ (7:ℕ) * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    16 * c ^ (6:ℕ) * d * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    4 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) * j ^ (6:ℕ))) +
    ((-4 * c ^ (7:ℕ) * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (6:ℕ) -
    4 * c ^ (6:ℕ) * d * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (6:ℕ) +
    8 * c ^ (7:ℕ) * d * g * w ^ (5:ℕ) * O ^ (7:ℕ) * j ^ (5:ℕ) +
    48 * c ^ (6:ℕ) * g * w ^ (7:ℕ) * O ^ (7:ℕ) * j ^ (5:ℕ) -
    2 * c ^ (7:ℕ) * d * g * w ^ (3:ℕ) * O ^ (9:ℕ) * j ^ (5:ℕ)) +
    (-32 * c ^ (6:ℕ) * g * w ^ (5:ℕ) * O ^ (9:ℕ) * j ^ (5:ℕ) +
    8 * c ^ (6:ℕ) * g * w ^ (3:ℕ) * O ^ (11:ℕ) * j ^ (5:ℕ) -
    c ^ (7:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) -
    28 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) +
    24 * c ^ (7:ℕ) * g * w ^ (7:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) +
    24 * c ^ (6:ℕ) * d * g * w ^ (7:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ)))) +
    (((17 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) -
    16 * c ^ (7:ℕ) * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) -
    16 * c ^ (6:ℕ) * d * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) -
    4 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) * j ^ (4:ℕ) +
    4 * c ^ (7:ℕ) * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (4:ℕ)) +
    (4 * c ^ (6:ℕ) * d * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (4:ℕ) +
    9 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (6:ℕ) +
    12 * c ^ (7:ℕ) * d * g * w ^ (7:ℕ) * O ^ (5:ℕ) * j ^ (3:ℕ) +
    32 * c ^ (6:ℕ) * g * w ^ (9:ℕ) * O ^ (5:ℕ) * j ^ (3:ℕ) -
    8 * c ^ (7:ℕ) * d * g * w ^ (5:ℕ) * O ^ (7:ℕ) * j ^ (3:ℕ) -
    48 * c ^ (6:ℕ) * g * w ^ (7:ℕ) * O ^ (7:ℕ) * j ^ (3:ℕ))) +
    ((2 * c ^ (7:ℕ) * d * g * w ^ (3:ℕ) * O ^ (9:ℕ) * j ^ (3:ℕ) +
    32 * c ^ (6:ℕ) * g * w ^ (5:ℕ) * O ^ (9:ℕ) * j ^ (3:ℕ) -
    8 * c ^ (6:ℕ) * g * w ^ (3:ℕ) * O ^ (11:ℕ) * j ^ (3:ℕ) -
    4 * c ^ (7:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) +
    c ^ (7:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ)) +
    (-22 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    16 * c ^ (7:ℕ) * g * w ^ (9:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    16 * c ^ (6:ℕ) * d * g * w ^ (9:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    28 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    24 * c ^ (7:ℕ) * g * w ^ (7:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    24 * c ^ (6:ℕ) * d * g * w ^ (7:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ))))) +
    ((((-17 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) +
    16 * c ^ (7:ℕ) * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) +
    16 * c ^ (6:ℕ) * d * g * w ^ (5:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) +
    4 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (7:ℕ) * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (2:ℕ)) +
    (-4 * c ^ (6:ℕ) * d * g * w ^ (3:ℕ) * O ^ (10:ℕ) * j ^ (2:ℕ) +
    16 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) * j ^ (4:ℕ) -
    9 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (4:ℕ) +
    8 * c ^ (7:ℕ) * d * g * w ^ (9:ℕ) * O ^ (3:ℕ) * j +
    8 * c ^ (6:ℕ) * g * w ^ (11:ℕ) * O ^ (3:ℕ) * j -
    12 * c ^ (7:ℕ) * d * g * w ^ (7:ℕ) * O ^ (5:ℕ) * j)) +
    ((-32 * c ^ (6:ℕ) * g * w ^ (9:ℕ) * O ^ (5:ℕ) * j +
    8 * c ^ (7:ℕ) * d * g * w ^ (5:ℕ) * O ^ (7:ℕ) * j +
    48 * c ^ (6:ℕ) * g * w ^ (7:ℕ) * O ^ (7:ℕ) * j -
    2 * c ^ (7:ℕ) * d * g * w ^ (3:ℕ) * O ^ (9:ℕ) * j -
    32 * c ^ (6:ℕ) * g * w ^ (5:ℕ) * O ^ (9:ℕ) * j) +
    (8 * c ^ (6:ℕ) * g * w ^ (3:ℕ) * O ^ (11:ℕ) * j -
    6 * c ^ (7:ℕ) * K * g * w ^ (7:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) +
    4 * c ^ (7:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) -
    c ^ (7:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) -
    8 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (10:ℕ) * O ^ (2:ℕ) +
    4 * c ^ (7:ℕ) * g * w ^ (11:ℕ) * O ^ (2:ℕ)))) +
    (((4 * c ^ (6:ℕ) * d * g * w ^ (11:ℕ) * O ^ (2:ℕ) +
    22 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) - 16 * c ^ (7:ℕ) * g * w ^ (9:ℕ) * O ^ (4:ℕ)
    - 16 * c ^ (6:ℕ) * d * g * w ^ (9:ℕ) * O ^ (4:ℕ) -
    28 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ)) +
    (24 * c ^ (7:ℕ) * g * w ^ (7:ℕ) * O ^ (6:ℕ) + 24 * c ^ (6:ℕ) * d * g * w ^ (7:ℕ) * O ^ (6:ℕ) +
    17 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) - 16 * c ^ (7:ℕ) * g * w ^ (5:ℕ) * O ^ (8:ℕ)
    - 16 * c ^ (6:ℕ) * d * g * w ^ (5:ℕ) * O ^ (8:ℕ) -
    4 * c ^ (7:ℕ) * N ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ))) +
    ((4 * c ^ (7:ℕ) * g * w ^ (3:ℕ) * O ^ (10:ℕ) + 4 * c ^ (6:ℕ) * d * g * w ^ (3:ℕ) * O ^ (10:ℕ) +
    6 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) -
    16 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) +
    9 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (7:ℕ) * K * g * w ^ (9:ℕ) * O ^ (2:ℕ)) + (6 * c ^ (7:ℕ) * K * g * w ^ (7:ℕ) * O ^ (4:ℕ)
    - 4 * c ^ (7:ℕ) * K * g * w ^ (5:ℕ) * O ^ (6:ℕ) + c ^ (7:ℕ) * K * g * w ^ (3:ℕ) * O ^ (8:ℕ) -
    6 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) +
    16 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (6:ℕ) -
    9 * c ^ (7:ℕ) * g ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ)))))) * hj

/-- Lossless pairing `⟨p̃, q⟩` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_pairing_eq {c d K g w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hd : c * d = O ^ 2)
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 3 * w) * (angleVecP c d g 0 w (-O) j ⬝ᵥ angleVecQ d 0 w O j) =
      -2 * O * j * w * c ^ 2 * (w ^ 2 - O ^ 2) * (AngleKey.lossCubRe c K w O
          + AngleKey.lossCubIm c w O * j) := by
  simp only [angleVecP, angleVecQ, AngleKey.lossCubRe, AngleKey.lossCubIm, dotProduct,
      Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (2 * c ^ (2:ℕ) * w * O * j) * hg0 + (-2 * c ^ (2:ℕ) * w ^ (5:ℕ) * O * j +
    4 * c ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j - 2 * c ^ (2:ℕ) * w * O ^ (5:ℕ) * j -
    c ^ (3:ℕ) * w ^ (5:ℕ) + 2 * c ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) - c ^ (3:ℕ) * w * O ^ (4:ℕ)) * hd
    + (-3 * c ^ (3:ℕ) * w * O ^ (6:ℕ) * j ^ (4:ℕ) - 2 * c ^ (4:ℕ) * w * O ^ (5:ℕ) * j ^ (3:ℕ) -
    2 * c ^ (3:ℕ) * d * w * O ^ (5:ℕ) * j ^ (3:ℕ) - c ^ (4:ℕ) * d * w * O ^ (4:ℕ) * j ^ (2:ℕ) -
    6 * c ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) + 3 * c ^ (3:ℕ) * w * O ^ (6:ℕ) * j ^ (2:ℕ) -
    4 * c ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j - 4 * c ^ (3:ℕ) * d * w ^ (3:ℕ) * O ^ (3:ℕ) * j +
    2 * c ^ (4:ℕ) * w * O ^ (5:ℕ) * j + 2 * c ^ (3:ℕ) * d * w * O ^ (5:ℕ) * j -
    2 * c ^ (4:ℕ) * d * w ^ (3:ℕ) * O ^ (2:ℕ) - c ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ) +
    c ^ (4:ℕ) * d * w * O ^ (4:ℕ) + 2 * c ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) -
    c ^ (3:ℕ) * w * O ^ (6:ℕ)) * hj

/-- Lossless `χ(2jO)` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_shiftDet_eq {c d K g w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hd : c * d = O ^ 2)
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 3 * w) * (AnglePattern.shiftDet c d K g 0 w O j) =
      -3 * O ^ 2 * w * c ^ 2 * (AngleKey.lossCub2Re c K w O + AngleKey.lossCub2Im c w O * j) := by
  simp only [AnglePattern.shiftDet, AngleKey.lossCub2Re, AngleKey.lossCub2Im]
  linear_combination (c ^ (2:ℕ) * w) * hg0 + (2 * c ^ (3:ℕ) * w ^ (3:ℕ) * O * j -
    8 * c ^ (3:ℕ) * w * O ^ (3:ℕ) * j - 4 * c ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    16 * c ^ (2:ℕ) * w * O ^ (4:ℕ)) * hd + (32 * c ^ (3:ℕ) * w * O ^ (5:ℕ) * j ^ (3:ℕ) +
    16 * c ^ (4:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) + 16 * c ^ (3:ℕ) * d * w * O ^ (4:ℕ) * j ^ (2:ℕ) +
    8 * c ^ (4:ℕ) * d * w * O ^ (3:ℕ) * j + 8 * c ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
    32 * c ^ (3:ℕ) * w * O ^ (5:ℕ) * j + 4 * c ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    4 * c ^ (3:ℕ) * d * w ^ (3:ℕ) * O ^ (2:ℕ) - 16 * c ^ (4:ℕ) * w * O ^ (4:ℕ) -
    16 * c ^ (3:ℕ) * d * w * O ^ (4:ℕ) - 4 * c ^ (4:ℕ) * K * w * O ^ (2:ℕ)) * hj

/-- Lossless `a₀` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.loss_det_eq {c K g w O : ℂ}
    (hg0 : c ^ 2 * w * g = (w ^ 2 - O ^ 2) * (c ^ 2 * K + O ^ 4 + c ^ 2 * O ^ 2)) :
    (c ^ 2 * w) * (c * (g * w - K * (0 ^ 2 + w ^ 2))) =
      w * c * O ^ 2 * AngleKey.lossConstRed c K w O := by
  simp only [AngleKey.lossConstRed]
  linear_combination (c * w) * hg0



end VSMLPF
end powerlib.GFM.Line
