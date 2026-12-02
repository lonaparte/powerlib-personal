import theorem.GridTiedConverter.GFM.HopfLineLPF
import theorem.GridTiedConverter.GFM.HopfLineLPFSliceY3PolynomialData

/-! # The first Lyapunov coefficient of the VSM with a power filter on the zero-current slice

Model boundary.
* The five-state VSM + power filter `Line.VSMLPF` of
  `theorem/GridTiedConverter/GFM/Line/Model.lean`, unchanged: state `(δ, ω, P_f, i_d, i_q)`, grid dq
  frame at `ω₀`, export-positive power, constant `E`, `M ω̇ = P_ref − P_f − D ω`,
  `Ṗ_f = ω_c (P_e − P_f)`, `L i̇ = E e^{jδ} − V − (R + jX) i`; no voltage loop, inner loops, PLL,
  delay or PWM. Read about a selected angle (`Line.VSMLPF.Model`), translated so that the
  operating point is the origin.
* The zero-current slice (`Line.VSMLPF.Model.OnSlice`): `δ* = 0` and `V = E`, so the operating
  current vanishes (balance forces `P_ref = 0`, and `Q = 0`). Every physical model on the slice;
  at a Hopf point (`Line.VSMLPF.Model.HopfAt`), the quintic has `±iω` and a Hurwitz cubic
  cofactor.
* Level: Lyapunov instability and local asymptotic stability (LeanForControl's `Unstable`,
  `LocalAsymptoticStable`) of the operating point, through `Line.VSMLPF.family`. Off the slice
  the all-parameter closed form is `theorem/GridTiedConverter/GFM/HopfLineLPFAngle.lean`.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4 (the
projection formula `NormalForm.LyapunovCoefficient.firstLyapunov_eq_of_solve`); the Hopf laws of
`theorem/GridTiedConverter/GFM/HopfLineLPF.lean` and `theorem/Dynamics/HopfDichotomy.lean`; the
quintic Routh–Hurwitz criterion of `theorem/Criteria/Routh5.lean` (Orlando's boundary `Δ₄ = 0`).
The closed form was derived with exact computer algebra (SymPy, untrusted): in the coordinates
`(δ, ω, P_f/M, (L/E) i_d, (L/E) i_q)` the slice depends on `d = D/M`, `c = ω_c`, `g = E²/(M L)`,
`σ = R/L`, `w = ω₀`; the two Hopf relations are linear in `c` (`c Q_c = P_c`,
`Q_c = d (σ² + w² − ω²) − 2σω²`) and in `g`, so `c` and `g` are eliminated with powers of `Q_c`
(`(ω² + c²) Q_c = c g w > 0`). Every identity is proved here by `linear_combination` with its
certificate, split under the heartbeat limit: the eigenvector, resolvent and reduction lemmas
(`sl_right` … `sl_Y3`), and the key identity along the powers of `d` (`sl_key0` … `sl_key8`).
Sanity check (untrusted, outside the proof): the closed form reproduces the exact witnesses of
`HopfLineLPF.lean`, `ℓ₁ = −14341/14450` and `ℓ₁ = 795686360348046533/264278927960175000`.

Results.
* `Line.VSMLPF.sliceBautin`, `Line.VSMLPF.sliceBautinCoeff`: the Bautin form of the slice,
  `𝔅(d, σ, w, ω) = Σ_k d^k 𝔅_k(σ, w, ω)`, a polynomial of degree 23 with 336 terms, even in `w`;
  `Line.VSMLPF.slicePairRe`, `slicePairIm`, `sliceShiftRe`, `sliceShiftIm`: `Q_c ⟨p̃, q⟩` and
  `Q_c χ(2iω)` with `c`, `g` eliminated (`χ(s) = s (s + d)(s + c)((s + σ)² + w²) + c g w`).
* The slice pattern: `Line.VSMLPF.sliceVecQ`, `Line.VSMLPF.sliceVecP`,
  `Line.VSMLPF.slicePairing`, `Line.VSMLPF.sliceScale`; the critical pair of a slice model
  `Line.VSMLPF.Model.sliceQ`, `Line.VSMLPF.Model.sliceP`
  (`Line.VSMLPF.Model.isCriticalPair_slice`).
* **`Line.VSMLPF.Model.firstLyapunov_slice`** (closed form): at a Hopf point `ω` of a physical
  slice model,
  `ℓ₁ = −9 ω⁷ (ω² + d²) ((σ² + w² − ω²)² + 4σ²ω²) 𝔅 / ((Re² Ĉ + Im² Ĉ)(Re² χ̂ + Im² χ̂))`.
* **`Line.VSMLPF.Model.sign_firstLyapunov_slice`** (sign law): for every critical pair,
  `sign ℓ₁ = −sign 𝔅(D/M, R/L, ω₀, ω)`.
* `Line.VSMLPF.Model.sliceOmega`: the Hopf frequency read from the coefficients,
  `ω = √(a₀ Δ₂/Δ₃)` (`Line.VSMLPF.Model.hopfAt_sliceOmega`: a boundary point `Δ₄ = 0`,
  `Δ₂, Δ₃ > 0` of the quintic Routh region is a Hopf point at this `ω`);
  `Line.VSMLPF.Model.SliceDegenerate`: the degenerate balanced slice models (`Δ₃ = 0` of the
  quintic, or `Δ₄ = 0`, `Δ₂, Δ₃ > 0` and `𝔅` vanishing at `sliceOmega`).
* The `ω` row of the critical pair (the only row the damping derivative of the Jacobian reads):
  `Line.VSMLPF.sliceTransversality` `𝔗(d, σ, w, ω)` (degree 6, 17 terms,
  `d Re Ĉ − ω Im Ĉ = 2 ω² w 𝔗`); `Line.VSMLPF.Model.re_sliceP_one_mul_sliceQ_one`:
  `Re(conj p₁ q₁) = 2 w² ω⁴ ((σ² + w² − ω²)² + 4σ²ω²) 𝔗 / (Re² Ĉ + Im² Ĉ)`;
  `Line.VSMLPF.Model.sign_re_sliceP_one_mul_sliceQ_one`: its sign is `sign 𝔗`.
* The `δ` row (read by the inverse-inertia derivative of the Jacobian):
  `Line.VSMLPF.sliceInertia` `𝔍(d, σ, w, ω)` (13 terms, `ω Re Ĉ + d Im Ĉ = ω w 𝔍`);
  `Line.VSMLPF.Model.re_sliceP_one_mul_sliceQ_zero`:
  `Re(conj p₁ q₀) = −w² ω² ((σ² + w² − ω²)² + 4σ²ω²) 𝔍 / (Re² Ĉ + Im² Ĉ)`;
  `Line.VSMLPF.Model.sign_re_sliceP_one_mul_sliceQ_zero`: its sign is `−sign 𝔍`.
* The two forms never vanish together: `Line.VSMLPF.sliceTransversality_sq_add_sliceInertia_sq`
  (`ω² w² (4ω² 𝔗² + 𝔍²) = (d² + ω²)(Re² Ĉ + Im² Ĉ)`, an identity for all values) and
  `Line.VSMLPF.Model.sliceInertia_ne_zero_of_sliceTransversality_eq_zero` (`𝔗 = 0 ⇒ 𝔍 ≠ 0` at a
  slice Hopf point, `Re Ĉ > 0`). The transversality coefficients along the damping and the
  inverse inertia and the Hopf cycles are in
  `theorem/GridTiedConverter/GFM/LineVSMLPFHopfCycle.lean`.
* Off the slice: the first Lyapunov coefficient at every angle and load, in closed form, with its
  sign law (`Line.VSMLPF.Model.firstLyapunov_crit`, `Line.VSMLPF.Model.sign_firstLyapunov_crit`),
  is `theorem/GridTiedConverter/GFM/HopfLineLPFAngle.lean` (rotated and scaled current frame, in
  which both Hopf relations are linear).

Family and connection conclusions.
No new family: connection conclusions on `Line.VSMLPF.family`.
* **`Line.VSMLPF.mem_den_locallyAsymptoticallyStable_of_sliceBautin_pos`** (supercritical) and
  **`Line.VSMLPF.mem_den_unstable_of_sliceBautin_neg`** (subcritical) at a Hopf point of a
  balanced physical slice model.
* **`Line.VSMLPF.mem_den_locallyAsymptoticallyStable_iff_slice`** (complete membership on the
  slice, off `Line.VSMLPF.Model.SliceDegenerate`): locally asymptotically stable iff balanced and
  either the strict quintic Routh conditions or a Hopf point with `𝔅 > 0`. The excluded cases are
  unstable: not balanced, a strict Routh violation (`Line.VSMLPF.mem_den_unstable`), a Hopf point
  with `𝔅 < 0`; on the slice `a₀ = c g w > 0`, so there is no fold, and `Δ₂ = 0` forces `Δ₃ = 0`.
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

/-! ## The slice pattern

Polynomial vectors in complex atoms `d, c, g, σ, w`, the frequency `O` and a square root `j` of
`−1`, under the slice Hopf relations
`h1 : c Q_c = P_c` and `h2 : c g w = O² ((d + c)(σ² + w² − O²) + 2σ(dc − O²))`. -/

/-- The Jacobian pattern of the zero-current slice in the scaled coordinates
`(δ, ω, P_f/M, (L/E) i_d, (L/E) i_q)`. -/
def Internal.slJ (d c g σ w : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 1, 0, 0, 0; 0, -d, -1, 0, 0; 0, 0, -c, c * g, 0; 0, 0, 0, -σ, w; 1, 0, 0, -w, -σ]


/-- The third-derivative pattern of the slice. -/
def Internal.slTri (c g : ℂ) (u v z : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![0, 0, -(c * g * (u 0 * v 0 * z 3 + u 0 * v 3 * z 0 + u 3 * v 0 * z 0)), 0, -(u 0 * v 0 * z 0)]



/-- `w` times the solution of `J r = B(q, q̄)`. -/
def Internal.slR (σ w O : ℂ) : Fin 5 → ℂ :=
  ![σ ^ (5:ℕ) + 2 * σ ^ (3:ℕ) * w ^ (2:ℕ) + σ * w ^ (4:ℕ) + 4 * σ * w ^ (2:ℕ) * O ^ (2:ℕ) -
    σ * O ^ (4:ℕ), 0, 0, 2 * σ ^ (3:ℕ) * w + 2 * σ * w ^ (3:ℕ) + 2 * σ * w * O ^ (2:ℕ), σ ^ (4:ℕ) -
    w ^ (4:ℕ) + 2 * w ^ (2:ℕ) * O ^ (2:ℕ) - O ^ (4:ℕ)]

/-- `χ = det(2iω − J)` of the slice. -/
def Internal.slChi (d c g σ w O j : ℂ) : ℂ :=
  2 * d * c * σ ^ (2:ℕ) * O * j - 8 * d * c * σ * O ^ (2:ℕ) + 2 * d * c * w ^ (2:ℕ) * O * j -
    8 * d * c * O ^ (3:ℕ) * j - 4 * d * σ ^ (2:ℕ) * O ^ (2:ℕ) - 16 * d * σ * O ^ (3:ℕ) * j -
    4 * d * w ^ (2:ℕ) * O ^ (2:ℕ) + 16 * d * O ^ (4:ℕ) + c * g * w - 4 * c * σ ^ (2:ℕ) * O ^ (2:ℕ) -
    16 * c * σ * O ^ (3:ℕ) * j - 4 * c * w ^ (2:ℕ) * O ^ (2:ℕ) + 16 * c * O ^ (4:ℕ) -
    8 * σ ^ (2:ℕ) * O ^ (3:ℕ) * j + 32 * σ * O ^ (4:ℕ) - 8 * w ^ (2:ℕ) * O ^ (3:ℕ) * j +
    32 * O ^ (5:ℕ) * j


/-- **The pairing `⟨p̃, q⟩`** of the slice pattern (`p̃` conjugated: `O ↦ −O`). -/
def slicePairing (d c σ w O j : ℂ) : ℂ :=
  -d * c * σ ^ (2:ℕ) * w - 4 * d * c * σ * w * O * j - d * c * w ^ (3:ℕ) + 3 * d * c * w * O ^ (2:ℕ)
    - 2 * d * σ ^ (2:ℕ) * w * O * j + 6 * d * σ * w * O ^ (2:ℕ) - 2 * d * w ^ (3:ℕ) * O * j +
    4 * d * w * O ^ (3:ℕ) * j - 2 * c * σ ^ (2:ℕ) * w * O * j + 6 * c * σ * w * O ^ (2:ℕ) -
    2 * c * w ^ (3:ℕ) * O * j + 4 * c * w * O ^ (3:ℕ) * j + 3 * σ ^ (2:ℕ) * w * O ^ (2:ℕ) +
    8 * σ * w * O ^ (3:ℕ) * j + 3 * w ^ (3:ℕ) * O ^ (2:ℕ) - 5 * w * O ^ (4:ℕ)

@[tmio M, powerlib_domain] theorem Internal.sl_right {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) =
      O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d))
    (h2 : c * g * w = O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    slJ d c g σ w *ᵥ sliceVecQ d σ w O j = (O * j) • sliceVecQ d σ w O j := by
  ext k
  fin_cases k <;> simp only [slJ, sliceVecQ, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-2 * σ * O ^ (2:ℕ)) * hj
  · linear_combination (-σ ^ (2:ℕ) * O ^ (2:ℕ) - w ^ (2:ℕ) * O ^ (2:ℕ) + O ^ (4:ℕ)) * hj
  · linear_combination (O * j) * h1 + (1) * h2 + (d * σ ^ (2:ℕ) * O ^ (2:ℕ) +
      d * w ^ (2:ℕ) * O ^ (2:ℕ) - d * O ^ (4:ℕ) - 2 * σ * O ^ (4:ℕ)) * hj
  · ring
  · linear_combination (-O ^ (2:ℕ)) * hj

@[tmio M, powerlib_domain] theorem Internal.sl_left {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (h1 : c * (d * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * O ^ 2) =
      O ^ 2 * (σ ^ 2 + w ^ 2 - O ^ 2 + 2 * σ * d))
    (h2 : c * g * w = O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    (slJ d c g σ w)ᵀ *ᵥ sliceVecP d c σ w O j = (-(O * j)) • sliceVecP d c σ w O j := by
  ext k
  fin_cases k <;> simp only [slJ, sliceVecP, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (d * w * O ^ (2:ℕ) + c * w * O ^ (2:ℕ)) * hj
  · linear_combination (w * O ^ (2:ℕ)) * hj
  · ring
  · linear_combination (-O * j) * h1 + (1) * h2 + (d * c * σ * O ^ (2:ℕ) - d * O ^ (4:ℕ) -
      c * O ^ (4:ℕ) - σ * O ^ (4:ℕ)) * hj
  · linear_combination (d * c * w * O ^ (2:ℕ) - w * O ^ (4:ℕ)) * hj

@[tmio M, powerlib_domain] theorem Internal.sl_r {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1) :
    slJ d c g σ w *ᵥ slR σ w O = w • slBil c g (sliceVecQ d σ w O j) (sliceVecQ d σ w (-O) j) := by
  ext k
  fin_cases k <;> simp only [slJ, slR, slBil, sliceVecQ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · ring
  · linear_combination (4 * c * g * σ * w * O ^ (2:ℕ)) * hj
  · linear_combination (-4 * σ ^ (2:ℕ) * w * O ^ (2:ℕ)) * hj
  · ring

@[tmio M, powerlib_domain] theorem Internal.sl_S {d c g σ w O j : ℂ}
    (hj : j ^ 2 = -1) :
    ((2 * O * j) • (1 : Matrix (Fin 5) (Fin 5) ℂ) - slJ d c g σ w) *ᵥ slS d c g σ w O j =
      (w * slChi d c g σ w O j) • slBil c g (sliceVecQ d σ w O j) (sliceVecQ d σ w O j) := by
  ext k
  fin_cases k <;> simp only [slJ, slS, slChi, slBil, sliceVecQ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  · linear_combination (-16 * c * g * σ ^ (4:ℕ) * w * O ^ (2:ℕ) -
      16 * c * g * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) + 68 * c * g * σ ^ (2:ℕ) * w * O ^ (4:ℕ) +
      12 * c * g * w ^ (3:ℕ) * O ^ (4:ℕ) - 12 * c * g * w * O ^ (6:ℕ)) * hj
  · linear_combination (-4 * c * g * σ ^ (5:ℕ) * w * O ^ (2:ℕ) -
      8 * c * g * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) + 96 * c * g * σ ^ (3:ℕ) * w * O ^ (4:ℕ) -
      4 * c * g * σ * w ^ (5:ℕ) * O ^ (2:ℕ) + 48 * c * g * σ * w ^ (3:ℕ) * O ^ (4:ℕ) -
      92 * c * g * σ * w * O ^ (6:ℕ)) * hj
  · linear_combination (((-12 * d * c ^ (2:ℕ) * g * σ ^ (4:ℕ) * w * O ^ (2:ℕ) -
      8 * d * c ^ (2:ℕ) * g * σ ^ (3:ℕ) * w * O ^ (3:ℕ) * j -
      16 * d * c ^ (2:ℕ) * g * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
      84 * d * c ^ (2:ℕ) * g * σ ^ (2:ℕ) * w * O ^ (4:ℕ) -
      8 * d * c ^ (2:ℕ) * g * σ * w ^ (3:ℕ) * O ^ (3:ℕ) * j +
      32 * d * c ^ (2:ℕ) * g * σ * w * O ^ (5:ℕ) * j -
      4 * d * c ^ (2:ℕ) * g * w ^ (5:ℕ) * O ^ (2:ℕ)) +
      (20 * d * c ^ (2:ℕ) * g * w ^ (3:ℕ) * O ^ (4:ℕ) - 16 * d * c ^ (2:ℕ) * g * w * O ^ (6:ℕ) +
      4 * d * c * g * σ ^ (5:ℕ) * w * O ^ (2:ℕ) + 8 * d * c * g * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ)
      + 16 * d * c * g * σ ^ (3:ℕ) * w * O ^ (4:ℕ) + 64 * d * c * g * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j
      + 4 * d * c * g * σ * w ^ (5:ℕ) * O ^ (2:ℕ))) + ((-4 * d * c * g * σ * w * O ^ (6:ℕ) -
      4 * c ^ (2:ℕ) * g ^ (2:ℕ) * σ * w ^ (2:ℕ) * O ^ (2:ℕ) +
      112 * c ^ (2:ℕ) * g * σ ^ (3:ℕ) * w * O ^ (4:ℕ) +
      64 * c ^ (2:ℕ) * g * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j +
      48 * c ^ (2:ℕ) * g * σ * w ^ (3:ℕ) * O ^ (4:ℕ) - 96 * c ^ (2:ℕ) * g * σ * w * O ^ (6:ℕ) -
      16 * c * g * σ ^ (4:ℕ) * w * O ^ (4:ℕ)) + (32 * c * g * σ ^ (3:ℕ) * w * O ^ (5:ℕ) * j -
      64 * c * g * σ ^ (2:ℕ) * w * O ^ (6:ℕ) + 32 * c * g * σ * w ^ (3:ℕ) * O ^ (5:ℕ) * j -
      128 * c * g * σ * w * O ^ (7:ℕ) * j + 16 * c * g * w ^ (5:ℕ) * O ^ (4:ℕ) -
      32 * c * g * w ^ (3:ℕ) * O ^ (6:ℕ) + 16 * c * g * w * O ^ (8:ℕ)))) * hj
  · linear_combination (((4 * d * c * σ ^ (5:ℕ) * w * O ^ (2:ℕ) +
      8 * d * c * σ ^ (4:ℕ) * w * O ^ (3:ℕ) * j + 8 * d * c * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) -
      16 * d * c * σ ^ (3:ℕ) * w * O ^ (4:ℕ) + 8 * d * c * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) * j -
      32 * d * c * σ ^ (2:ℕ) * w * O ^ (5:ℕ) * j + 4 * d * c * σ * w ^ (5:ℕ) * O ^ (2:ℕ)) +
      (-4 * d * c * σ * w * O ^ (6:ℕ) - 32 * d * σ ^ (4:ℕ) * w * O ^ (4:ℕ) -
      64 * d * σ ^ (3:ℕ) * w * O ^ (5:ℕ) * j - 16 * d * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
      16 * d * w ^ (5:ℕ) * O ^ (4:ℕ) - 32 * d * w ^ (3:ℕ) * O ^ (6:ℕ) + 16 * d * w * O ^ (8:ℕ) -
      8 * c * g * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ))) + ((-4 * c * g * w ^ (4:ℕ) * O ^ (2:ℕ) +
      4 * c * g * w ^ (2:ℕ) * O ^ (4:ℕ) - 32 * c * σ ^ (4:ℕ) * w * O ^ (4:ℕ) -
      64 * c * σ ^ (3:ℕ) * w * O ^ (5:ℕ) * j - 16 * c * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
      16 * c * w ^ (5:ℕ) * O ^ (4:ℕ) - 32 * c * w ^ (3:ℕ) * O ^ (6:ℕ) + 16 * c * w * O ^ (8:ℕ)) +
      (-16 * σ ^ (5:ℕ) * w * O ^ (4:ℕ) - 32 * σ ^ (4:ℕ) * w * O ^ (5:ℕ) * j -
      32 * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) + 64 * σ ^ (3:ℕ) * w * O ^ (6:ℕ) -
      32 * σ ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) * j + 128 * σ ^ (2:ℕ) * w * O ^ (7:ℕ) * j -
      16 * σ * w ^ (5:ℕ) * O ^ (4:ℕ) + 16 * σ * w * O ^ (8:ℕ)))) * hj
  · linear_combination (((4 * d * c * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) +
      8 * d * c * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) - 24 * d * c * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ)
      + 4 * d * c * w ^ (6:ℕ) * O ^ (2:ℕ) - 8 * d * c * w ^ (4:ℕ) * O ^ (4:ℕ)) +
      (4 * d * c * w ^ (2:ℕ) * O ^ (6:ℕ) - 32 * d * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
      32 * d * σ * w ^ (4:ℕ) * O ^ (4:ℕ) + 32 * d * σ * w ^ (2:ℕ) * O ^ (6:ℕ) -
      12 * c * g * σ ^ (3:ℕ) * w * O ^ (2:ℕ))) + ((-4 * c * g * σ * w ^ (3:ℕ) * O ^ (2:ℕ) +
      20 * c * g * σ * w * O ^ (4:ℕ) - 32 * c * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
      32 * c * σ * w ^ (4:ℕ) * O ^ (4:ℕ) + 32 * c * σ * w ^ (2:ℕ) * O ^ (6:ℕ)) +
      (-16 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) - 32 * σ ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) +
      96 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) - 16 * w ^ (6:ℕ) * O ^ (4:ℕ) +
      32 * w ^ (4:ℕ) * O ^ (6:ℕ) - 16 * w ^ (2:ℕ) * O ^ (8:ℕ)))) * hj

@[tmio M, powerlib_domain] theorem Internal.sl_norm {d c σ w O j : ℂ} (hj : j ^ 2 = -1) :
    sliceVecP d c σ w (-O) j ⬝ᵥ sliceVecQ d σ w O j = slicePairing d c σ w O j := by
  simp only [sliceVecP, sliceVecQ, slicePairing, dotProduct, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination (-d * c * w * O ^ (2:ℕ) - 2 * d * σ * w * O ^ (2:ℕ) - 2 * c * σ * w * O ^ (2:ℕ)
    - σ ^ (2:ℕ) * w * O ^ (2:ℕ) - w ^ (3:ℕ) * O ^ (2:ℕ) + 2 * w * O ^ (4:ℕ)) * hj

/-- The real part of `w Q_c ⟨p̃, C(q, q, q̄)⟩`, reduced modulo the Hopf relations. -/
def Internal.slY1r {R : Type*} [CommRing R] (d σ w O : R) : R :=
  ((-4 * d ^ (2:ℕ) * σ ^ (8:ℕ) * w ^ (2:ℕ) * O ^ (2:ℕ) -
    16 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (4:ℕ) * O ^ (2:ℕ) -
    8 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) -
    24 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (2:ℕ) -
    8 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) -
    16 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (2:ℕ)) +
    (24 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) -
    8 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) - 4 * d ^ (2:ℕ) * w ^ (10:ℕ) * O ^ (2:ℕ) +
    16 * d ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ) - 24 * d ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) +
    16 * d ^ (2:ℕ) * w ^ (4:ℕ) * O ^ (8:ℕ) - 4 * d ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ))) +
    ((-4 * σ ^ (8:ℕ) * w ^ (2:ℕ) * O ^ (4:ℕ) - 16 * σ ^ (6:ℕ) * w ^ (4:ℕ) * O ^ (4:ℕ) -
    8 * σ ^ (6:ℕ) * w ^ (2:ℕ) * O ^ (6:ℕ) - 24 * σ ^ (4:ℕ) * w ^ (6:ℕ) * O ^ (4:ℕ) -
    8 * σ ^ (4:ℕ) * w ^ (2:ℕ) * O ^ (8:ℕ) - 16 * σ ^ (2:ℕ) * w ^ (8:ℕ) * O ^ (4:ℕ)) +
    (24 * σ ^ (2:ℕ) * w ^ (6:ℕ) * O ^ (6:ℕ) - 8 * σ ^ (2:ℕ) * w ^ (2:ℕ) * O ^ (10:ℕ) -
    4 * w ^ (10:ℕ) * O ^ (4:ℕ) + 16 * w ^ (8:ℕ) * O ^ (6:ℕ) - 24 * w ^ (6:ℕ) * O ^ (8:ℕ) +
    16 * w ^ (4:ℕ) * O ^ (10:ℕ) - 4 * w ^ (2:ℕ) * O ^ (12:ℕ)))

/-- The imaginary part of `w Q_c ⟨p̃, C(q, q, q̄)⟩`, reduced modulo the Hopf relations. -/
def Internal.slY1i {R : Type*} [CommRing R] (d σ w O : R) : R :=
  -4 * d ^ (2:ℕ) * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (3:ℕ) -
    12 * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (3:ℕ) -
    4 * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) -
    12 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (3:ℕ) +
    8 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) - 4 * d ^ (2:ℕ) * σ * w ^ (8:ℕ) * O ^ (3:ℕ) +
    12 * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * O ^ (5:ℕ) - 12 * d ^ (2:ℕ) * σ * w ^ (4:ℕ) * O ^ (7:ℕ) +
    4 * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * O ^ (9:ℕ) - 4 * σ ^ (7:ℕ) * w ^ (2:ℕ) * O ^ (5:ℕ) -
    12 * σ ^ (5:ℕ) * w ^ (4:ℕ) * O ^ (5:ℕ) - 4 * σ ^ (5:ℕ) * w ^ (2:ℕ) * O ^ (7:ℕ) -
    12 * σ ^ (3:ℕ) * w ^ (6:ℕ) * O ^ (5:ℕ) + 8 * σ ^ (3:ℕ) * w ^ (4:ℕ) * O ^ (7:ℕ) +
    4 * σ ^ (3:ℕ) * w ^ (2:ℕ) * O ^ (9:ℕ) - 4 * σ * w ^ (8:ℕ) * O ^ (5:ℕ) +
    12 * σ * w ^ (6:ℕ) * O ^ (7:ℕ) - 12 * σ * w ^ (4:ℕ) * O ^ (9:ℕ) + 4 * σ * w ^ (2:ℕ) * O ^ (11:ℕ)

/-- The real part of `w Q_c ⟨p̃, B(q, w r)⟩`, reduced modulo the Hopf relations. -/
def Internal.slY2r {R : Type*} [CommRing R] (d σ w O : R) : R :=
  (((d ^ (2:ℕ) * σ ^ (10:ℕ) * w * O ^ (2:ℕ) + 3 * d ^ (2:ℕ) * σ ^ (8:ℕ) * w ^ (3:ℕ) * O ^ (2:ℕ) +
    d ^ (2:ℕ) * σ ^ (8:ℕ) * w * O ^ (4:ℕ) + 2 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w ^ (5:ℕ) * O ^ (2:ℕ)) +
    (-2 * d ^ (2:ℕ) * σ ^ (6:ℕ) * w * O ^ (6:ℕ) - 2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (7:ℕ) * O ^ (2:ℕ)
    + 2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ) +
    2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (6:ℕ) - 2 * d ^ (2:ℕ) * σ ^ (4:ℕ) * w * O ^ (8:ℕ)))
    + ((-3 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (9:ℕ) * O ^ (2:ℕ) +
    8 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (4:ℕ) -
    6 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ) + d ^ (2:ℕ) * σ ^ (2:ℕ) * w * O ^ (10:ℕ) -
    d ^ (2:ℕ) * w ^ (11:ℕ) * O ^ (2:ℕ)) + (5 * d ^ (2:ℕ) * w ^ (9:ℕ) * O ^ (4:ℕ) -
    10 * d ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (6:ℕ) + 10 * d ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (8:ℕ) -
    5 * d ^ (2:ℕ) * w ^ (3:ℕ) * O ^ (10:ℕ) + d ^ (2:ℕ) * w * O ^ (12:ℕ)))) +
    (((σ ^ (10:ℕ) * w * O ^ (4:ℕ) + 3 * σ ^ (8:ℕ) * w ^ (3:ℕ) * O ^ (4:ℕ) +
    σ ^ (8:ℕ) * w * O ^ (6:ℕ) + 2 * σ ^ (6:ℕ) * w ^ (5:ℕ) * O ^ (4:ℕ)) +
    (-2 * σ ^ (6:ℕ) * w * O ^ (8:ℕ) - 2 * σ ^ (4:ℕ) * w ^ (7:ℕ) * O ^ (4:ℕ) +
    2 * σ ^ (4:ℕ) * w ^ (5:ℕ) * O ^ (6:ℕ) + 2 * σ ^ (4:ℕ) * w ^ (3:ℕ) * O ^ (8:ℕ) -
    2 * σ ^ (4:ℕ) * w * O ^ (10:ℕ))) + ((-3 * σ ^ (2:ℕ) * w ^ (9:ℕ) * O ^ (4:ℕ) +
    8 * σ ^ (2:ℕ) * w ^ (7:ℕ) * O ^ (6:ℕ) - 6 * σ ^ (2:ℕ) * w ^ (5:ℕ) * O ^ (8:ℕ) +
    σ ^ (2:ℕ) * w * O ^ (12:ℕ) - w ^ (11:ℕ) * O ^ (4:ℕ)) + (5 * w ^ (9:ℕ) * O ^ (6:ℕ) -
    10 * w ^ (7:ℕ) * O ^ (8:ℕ) + 10 * w ^ (5:ℕ) * O ^ (10:ℕ) - 5 * w ^ (3:ℕ) * O ^ (12:ℕ) +
    w * O ^ (14:ℕ))))

/-- The imaginary part of `w Q_c ⟨p̃, B(q, w r)⟩`, reduced modulo the Hopf relations. -/
def Internal.slY2i {R : Type*} [CommRing R] (d σ w O : R) : R :=
  2 * d ^ (2:ℕ) * σ ^ (9:ℕ) * w * O ^ (3:ℕ) + 4 * d ^ (2:ℕ) * σ ^ (7:ℕ) * w ^ (3:ℕ) * O ^ (3:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (7:ℕ) * w * O ^ (5:ℕ) - 4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (7:ℕ) * O ^ (3:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (5:ℕ) +
    4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (7:ℕ) - 4 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w * O ^ (9:ℕ) -
    2 * d ^ (2:ℕ) * σ * w ^ (9:ℕ) * O ^ (3:ℕ) + 8 * d ^ (2:ℕ) * σ * w ^ (7:ℕ) * O ^ (5:ℕ) -
    12 * d ^ (2:ℕ) * σ * w ^ (5:ℕ) * O ^ (7:ℕ) + 8 * d ^ (2:ℕ) * σ * w ^ (3:ℕ) * O ^ (9:ℕ) -
    2 * d ^ (2:ℕ) * σ * w * O ^ (11:ℕ) + 2 * σ ^ (9:ℕ) * w * O ^ (5:ℕ) +
    4 * σ ^ (7:ℕ) * w ^ (3:ℕ) * O ^ (5:ℕ) + 4 * σ ^ (7:ℕ) * w * O ^ (7:ℕ) -
    4 * σ ^ (3:ℕ) * w ^ (7:ℕ) * O ^ (5:ℕ) + 4 * σ ^ (3:ℕ) * w ^ (5:ℕ) * O ^ (7:ℕ) +
    4 * σ ^ (3:ℕ) * w ^ (3:ℕ) * O ^ (9:ℕ) - 4 * σ ^ (3:ℕ) * w * O ^ (11:ℕ) -
    2 * σ * w ^ (9:ℕ) * O ^ (5:ℕ) + 8 * σ * w ^ (7:ℕ) * O ^ (7:ℕ) - 12 * σ * w ^ (5:ℕ) * O ^ (9:ℕ) +
    8 * σ * w ^ (3:ℕ) * O ^ (11:ℕ) - 2 * σ * w * O ^ (13:ℕ)


end VSMLPF
end powerlib.GFM.Line
