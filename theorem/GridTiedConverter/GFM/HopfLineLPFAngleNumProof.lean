import theorem.GridTiedConverter.GFM.HopfLineLPFAngleNumIm

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex

/-- The explicit real part of the reduced numerator `Û` equals its factored form. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.numRe_eq (c d N σ w O : ℝ) :
    AngleKey.numRe c d N σ w O = -3 * w ^ 2 * O ^ 2 * AngleKey.constRed c d σ w O *
        (AngleKey.trilinRe c d σ w O * AngleKey.cub2Re c d σ w O - AngleKey.trilinIm c d σ w O
            * AngleKey.cub2Im c d σ w O) +
      6 * AngleKey.bilinRed c d N σ w O * ((σ ^ 2 + w ^ 2 - O ^ 2) * AngleKey.cub2Re c d σ w O -
        2 * σ * O * AngleKey.cub2Im c d σ w O) + AngleKey.constRed c d σ w O
            * AngleKey.shiftRe c d N σ w O := by
  simp only [AngleKey.numRe, AngleKey.constRed, AngleKey.trilinRe, AngleKey.trilinIm,
      AngleKey.cub2Re, AngleKey.cub2Im, AngleKey.bilinRed, AngleKey.shiftRe]
  ring

/-- The explicit imaginary part of `Û` equals its factored form. Static algebra. -/
@[tmio M, powerlib_domain] theorem AngleKey.numIm_eq (c d N σ w O : ℝ) :
    AngleKey.numIm c d N σ w O = -3 * w ^ 2 * O ^ 2 * AngleKey.constRed c d σ w O *
        (AngleKey.trilinRe c d σ w O * AngleKey.cub2Im c d σ w O + AngleKey.trilinIm c d σ w O
            * AngleKey.cub2Re c d σ w O) +
      6 * AngleKey.bilinRed c d N σ w O * ((σ ^ 2 + w ^ 2 - O ^ 2) * AngleKey.cub2Im c d σ w O +
        2 * σ * O * AngleKey.cub2Re c d σ w O) + AngleKey.constRed c d σ w O
            * AngleKey.shiftIm c d N σ w O := by
  simp only [AngleKey.numIm, AngleKey.constRed, AngleKey.trilinRe, AngleKey.trilinIm,
      AngleKey.cub2Re, AngleKey.cub2Im, AngleKey.bilinRed, AngleKey.shiftIm]
  ring

end VSMLPF
end powerlib.GFM.Line
