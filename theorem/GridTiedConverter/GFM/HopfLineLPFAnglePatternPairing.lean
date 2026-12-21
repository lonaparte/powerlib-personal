import theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternShift

/-! # The rotated pattern of the VSM with a power filter, part `Pairing`

Part `Pairing` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`; the model boundary,
the literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`.

Results
* `AnglePattern.pairing_eq` — The pairing `⟨p̃, q⟩` reduced: `c w (−2jO) ĉ(jO) L`.
* `AnglePattern.shiftDet_eq` — `χ(2jO)` reduced: `−6 c² σ w O² ĉ(2jO)` (cubic values times `2σ`).
* `AnglePattern.det_eq` — `a₀ = c (g w − K ρ)` reduced.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePattern`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix


/-- The pairing `⟨p̃, q⟩` reduced: `c w (−2jO) ĉ(jO) L`. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.pairing_eq {c d g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hg : 2 * σ * c * w * g =
      (d * c - O ^ 2) * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2)) :
    (2 * σ * c * w) * (angleVecP c d g σ w (-O) j ⬝ᵥ angleVecQ d σ w O j) =
      c * w * (-2 * O * j) * (AngleKey.cubRe c d σ w O + AngleKey.cubIm c d σ w O * j) * ((σ ^ 2
          + w ^ 2 - O ^ 2) + 2 * σ * O * j) := by
  simp only [angleVecP, angleVecQ, AngleKey.cubRe, AngleKey.cubIm, dotProduct, Fin.sum_univ_five,
      Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (2 * c * w * O * j + 2 * c * σ * w) * hg +
    (((-6 * c * σ * w * O ^ (6:ℕ) * j ^ (4:ℕ) - 4 * c ^ (2:ℕ) * σ * w * O ^ (5:ℕ) * j ^ (3:ℕ) -
    4 * c * d * σ * w * O ^ (5:ℕ) * j ^ (3:ℕ) - 24 * c * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j ^ (3:ℕ) -
    2 * c ^ (2:ℕ) * d * σ * w * O ^ (4:ℕ) * j ^ (2:ℕ) -
    16 * c ^ (2:ℕ) * σ ^ (2:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) -
    16 * c * d * σ ^ (2:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ)) +
    (-36 * c * σ ^ (3:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) -
    12 * c * σ * w ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) + 6 * c * σ * w * O ^ (6:ℕ) * j ^ (2:ℕ) -
    8 * c ^ (2:ℕ) * σ ^ (3:ℕ) * w * O ^ (3:ℕ) * j - 8 * c * d * σ ^ (3:ℕ) * w * O ^ (3:ℕ) * j -
    16 * c * σ ^ (4:ℕ) * w * O ^ (3:ℕ) * j - 8 * c ^ (2:ℕ) * σ * w ^ (3:ℕ) * O ^ (3:ℕ) * j)) +
    ((-8 * c * d * σ * w ^ (3:ℕ) * O ^ (3:ℕ) * j - 16 * c * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j +
    4 * c ^ (2:ℕ) * σ * w * O ^ (5:ℕ) * j + 4 * c * d * σ * w * O ^ (5:ℕ) * j +
    8 * c * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j + 4 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w * O ^ (2:ℕ) -
    2 * c * σ ^ (5:ℕ) * w * O ^ (2:ℕ)) + (-4 * c ^ (2:ℕ) * d * σ * w ^ (3:ℕ) * O ^ (2:ℕ) -
    4 * c * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) - 2 * c * σ * w ^ (5:ℕ) * O ^ (2:ℕ) +
    2 * c ^ (2:ℕ) * d * σ * w * O ^ (4:ℕ) - 4 * c * σ ^ (3:ℕ) * w * O ^ (4:ℕ) +
    4 * c * σ * w ^ (3:ℕ) * O ^ (4:ℕ) - 2 * c * σ * w * O ^ (6:ℕ)))) * hj

/-- `χ(2jO)` reduced: `−6 c² σ w O² ĉ(2jO)` (cubic values times `2σ`). Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.shiftDet_eq {c d K g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hK : 2 * σ * c * K = (d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2)
    (hg : 2 * σ * c * w * g =
      (d * c - O ^ 2) * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2)) :
    (2 * σ * c) * (2 * σ * c * w) * (AnglePattern.shiftDet c d K g σ w O j) =
      2 * c ^ 2 * σ * w * (-3 * O ^ 2) * (AngleKey.cub2Re c d σ w O + AngleKey.cub2Im c d σ w O
          * j) := by
  simp only [AnglePattern.shiftDet, AngleKey.cub2Re, AngleKey.cub2Im]
  linear_combination (-8 * c ^ (2:ℕ) * σ ^ (2:ℕ) * w * O * j - 2 * c ^ (2:ℕ) * σ ^ (3:ℕ) * w -
    2 * c ^ (2:ℕ) * σ * w ^ (3:ℕ) + 8 * c ^ (2:ℕ) * σ * w * O ^ (2:ℕ)) * hK +
    (2 * c ^ (2:ℕ) * σ * w) * hg + (128 * c ^ (2:ℕ) * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j ^ (3:ℕ) +
    64 * c ^ (3:ℕ) * σ ^ (2:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) +
    64 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) +
    128 * c ^ (2:ℕ) * σ ^ (3:ℕ) * w * O ^ (4:ℕ) * j ^ (2:ℕ) +
    32 * c ^ (3:ℕ) * d * σ ^ (2:ℕ) * w * O ^ (3:ℕ) * j +
    64 * c ^ (3:ℕ) * σ ^ (3:ℕ) * w * O ^ (3:ℕ) * j +
    64 * c ^ (2:ℕ) * d * σ ^ (3:ℕ) * w * O ^ (3:ℕ) * j +
    32 * c ^ (2:ℕ) * σ ^ (4:ℕ) * w * O ^ (3:ℕ) * j +
    32 * c ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
    128 * c ^ (2:ℕ) * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j + 32 * c ^ (3:ℕ) * d * σ ^ (3:ℕ) * w * O ^ (2:ℕ)
    + 16 * c ^ (3:ℕ) * σ ^ (4:ℕ) * w * O ^ (2:ℕ) + 16 * c ^ (2:ℕ) * d * σ ^ (4:ℕ) * w * O ^ (2:ℕ) +
    16 * c ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    16 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) -
    64 * c ^ (3:ℕ) * σ ^ (2:ℕ) * w * O ^ (4:ℕ) - 64 * c ^ (2:ℕ) * d * σ ^ (2:ℕ) * w * O ^ (4:ℕ) -
    128 * c ^ (2:ℕ) * σ ^ (3:ℕ) * w * O ^ (4:ℕ) -
    16 * c ^ (3:ℕ) * K * σ ^ (2:ℕ) * w * O ^ (2:ℕ)) * hj

/-- `a₀ = c (g w − K ρ)` reduced. Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.det_eq {c d K g σ w O : ℂ}
    (hK : 2 * σ * c * K = (d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2)
    (hg : 2 * σ * c * w * g =
      (d * c - O ^ 2) * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2)) :
    (2 * σ * c) * (2 * σ * c * w) * (c * (g * w - K * (σ ^ 2 + w ^ 2))) =
      2 * w * σ * O ^ 2 * c ^ 2 * AngleKey.constRed c d σ w O := by
  simp only [AngleKey.constRed]
  linear_combination (-2 * c ^ (2:ℕ) * σ ^ (3:ℕ) * w - 2 * c ^ (2:ℕ) * σ * w ^ (3:ℕ)) * hK +
    (2 * c ^ (2:ℕ) * σ * w) * hg


end VSMLPF
end powerlib.GFM.Line
