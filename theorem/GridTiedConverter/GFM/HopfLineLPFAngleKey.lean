import theorem.GridTiedConverter.GFM.HopfLineLPFAngleLossless

/-! # The Bautin form of the VSM with a power filter on a dynamic line at every operating angle

Model boundary.
* Polynomial algebra only, no model and no behaviour: the reduced factors of Kuznetsov's
  projection formula for the first Lyapunov coefficient of the five-state VSM with a power
  filter on a dynamic R–L line (`Line.VSMLPF`), read in the frame rotated with the operating
  angle (`theorem/GridTiedConverter/GFM/HopfLineLPFAnglePattern.lean`), and the key identity of
  their projection. The atoms are `c = ω_c`, `d = D/M`, `N = ν = P_ref/M`, `σ = R/L`, `w = ω₀`
  and the Hopf frequency `O = ω`; the reactive power `K = Q/M` and the gain `g = E²/(M L)` are
  eliminated by the two Hopf relations (`2σcK = (dc − O²)(σ² + w² − O²) − 2σ(d + c)O²`,
  `2σcw g = (dc − O²)((σ² + w² − O²)² + 4σ²O²)`). The lossless line (`σ = 0`) has its own
  atoms `c`, `K = κ`, `N`, `w`, `O` (`d = O²/c` and `g` eliminated).

Source: the projection formula of Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.),
§3.5 and §5.4; the reductions, the factorizations and the Bautin forms were derived with exact
multivariate polynomial arithmetic (python-flint `fmpz_mpoly`: rational elimination of `K` and
`g`, Gaussian divisibility, factorization; untrusted discovery evidence) and every identity is
checked here by `ring`, the key identity split along the powers of `σ`
(`AngleKey.key` from nineteen coefficient identities).

Results.
* **The Bautin form at every operating angle** `Line.VSMLPF.angleBautin c d ν σ w ω =
  𝔅₀ + 4σ²wc 𝔉 ν (ν w c − (σ² + w² + ω²)(c d − ω²))` (degree 24, 1976 terms when expanded):
  `Line.VSMLPF.angleBautin0` (`𝔅₀`, 1208 terms, by its coefficients
  `Line.VSMLPF.angleBautin0Coeff` in the powers of `d`), `Line.VSMLPF.angleBautinF` (`𝔉`,
  260 terms); both even in `w` and `ω`.
* **The Bautin form of the lossless line** `Line.VSMLPF.lossBautin c κ ν w ω` (96 terms).
* The reduced factors: `AngleKey.cubRe`, `AngleKey.cubIm`, `AngleKey.cub2Re`, `AngleKey.cub2Im`
  (`2σ` times the cubic cofactor at `jω`, `2jω`), `AngleKey.constRed` (`a₀`), the reduced
  pairings `AngleKey.trilinRe`, `AngleKey.trilinIm`, `AngleKey.bilinRed`, `AngleKey.shiftRe`,
  `AngleKey.shiftIm`; the reduced numerator `Û` (`AngleKey.numRe`, `AngleKey.numIm`: 456 and 346
  terms; `AngleKey.numRe_eq`, `AngleKey.numIm_eq`, its factored form
  `Û = −3w²ω² A Z₁ ĉ₂ + 6 G₂ L ĉ₂ + A Z₃`) and `W = j ĉ(jω) ĉ(2jω)` (`AngleKey.denRe`,
  `AngleKey.denIm`).
* **`AngleKey.key`**: `Re(Û conj W) = 6σω 𝔅` for all values of the atoms.
* The lossless analogues `AngleKey.lossTrilin`, `AngleKey.lossConstRed`, `AngleKey.lossCubRe`,
  `AngleKey.lossCubIm`, `AngleKey.lossCub2Re`, `AngleKey.lossCub2Im`, `AngleKey.lossBilinRed`,
  `AngleKey.lossShiftRe`, `AngleKey.lossShiftIm`, `AngleKey.lossNumRe`, `AngleKey.lossNumIm`
  (`AngleKey.lossNumRe_eq`, `AngleKey.lossNumIm_eq`), `AngleKey.lossDenRe`,
  `AngleKey.lossDenIm` and **`AngleKey.lossKey`** (`Re(Û₀ conj W₀) = −3ωc⁴ 𝔅_L`); the casts
  `AngleKey.*_cast` of the polynomial definitions from `ℝ` to `ℂ`.
-/
