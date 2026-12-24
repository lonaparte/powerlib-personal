import theorem.Dynamics.SparseComplexForm
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThree

/-! # The loaded one-axis machine: closed forms of the chain of `κ₃` (1)

`Loaded.kappa3_harmonic` decides the forced orbit of the pumped loaded one-axis machine in the
doubly degenerate case by the sign of `harmG harmData4 3`. The files
`OneAxisFieldLoadedKappaThreeChain01` … `Chain10` give every quantity of the graded harmonic
recursion behind it a closed form over the point
`lv = (ν, s, e, t, x, w, c, V, k) = (ν, σ, −1/τ, cot δ₀, ω₀K₁δ/(2H), ω₀, −K₂/(2H), V̂/T'_{d0},
D̂/(2H))`: `X · c · ∏ fᵢ^{nᵢ} = r + j i` with the factors `FS` (`ν, s, e, w, c, e + s,
e² + ν², s² + κ²ν² (κ = 1, …, 5), 3t² + 1`) and sparse integer polynomials `r`, `j`
(`SparseComplexForm`), each step checked by the kernel (`SparseComplexForm.step`,
`SparseComplexForm.step_inv`). This file: the atoms (the Hopf data, the pump, the damping, the
slopes and curvatures of `K₁`, `K₄`, through `t = cot δ₀`: `Loaded.kt_atoms`), the factors
(`Loaded.kt_facs`), the eigenvectors `r`, `u` and `r₃`, `u₃` of the Hopf core, the first-order
response `z`, the inverses of the characteristic polynomial at `0, 2jν, 4jν` and the second-order
response `w₀`, `w₁`, `w₂`.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded` at its Hopf point (`hβ`, `hγ`, `σ > 0`,
  `ν > 0`, `D₀ ≠ 0`, `H, T'_{d0}, ω₀ > 0`, `X'_d + X_e, X_d + X_e > 0`) for the atoms and the
  factors; every other closed form holds for any machine whose atoms have these closed forms and
  whose factors do not vanish (the hypotheses `hF`, `hA` of each step).

Source: `Loaded.rightVec`, `Loaded.leftVec`, `Loaded.fieldRight`, `Loaded.fieldLeft`, `Loaded.z`,
`Loaded.res`, `Loaded.w0`, `Loaded.w1`, `Loaded.w2` (`OneAxisFieldLoaded`), `HopfThree.hopfRight`,
`HopfThree.hopfLeft`, `HopfThree.hopfFieldRight`, `HopfThree.hopfFieldLeft`,
`HopfThree.hopfForced`, `HopfThree.hopfChar`, `HopfThree.hopfRes`; `Loaded.thresholdSign_eq`;
the closed forms of `OneAxisFieldLoadedHarmonicTwoLocus` (`K₁δδ`, `K₁δδδ` through `cot δ₀`);
P. Kundur, *Power System Stability and Control* (1994) §12.3.

Results.
* `KappaThreeChain.FS`, `KappaThreeChain.atomF`, `Loaded.lv`, `Loaded.ktAtoms` — the factors,
  the point and the atoms.
* `Loaded.kt_facs`, `Loaded.kt_atoms` — the factors do not vanish; the closed forms of the atoms.
* `Loaded.kt_rv0`, `Loaded.kt_rv1`, `Loaded.kt_rv2`, `Loaded.kt_ln`, `Loaded.kt_lni`,
    `Loaded.kt_lv0`, `Loaded.kt_lv1`, `Loaded.kt_lv2`, `Loaded.kt_fr0`, `Loaded.kt_fr1`,
    `Loaded.kt_fr2`, `Loaded.kt_fln`, `Loaded.kt_flni`, `Loaded.kt_fl0`, `Loaded.kt_fl1`,
    `Loaded.kt_fl2`, `Loaded.kt_dz`, `Loaded.kt_dzi`, `Loaded.kt_z0`, `Loaded.kt_z1`,
    `Loaded.kt_z2`, `Loaded.kt_hc0`, `Loaded.kt_hci0`, `Loaded.kt_hc1`, `Loaded.kt_hci1`,
    `Loaded.kt_hc2`, `Loaded.kt_hci2`, `Loaded.kt_hz0`, `Loaded.kt_hz1`, `Loaded.kt_hz2`,
    `Loaded.kt_w0_0`, `Loaded.kt_w0_1`, `Loaded.kt_w0_2`, `Loaded.kt_w1_0`, `Loaded.kt_w1_1`,
    `Loaded.kt_w1_2`, `Loaded.kt_w2_0`, `Loaded.kt_w2_1`, `Loaded.kt_w2_2`, `Loaded.kt_R2c_10`,
    `Loaded.kt_R2c_12`, `Loaded.kt_R2c_20`, `Loaded.kt_R2f_10`, `Loaded.kt_R2f_12`,
    `Loaded.kt_R2f_20`, `Loaded.kt_R2s_10`, `Loaded.kt_R2s_12`, `Loaded.kt_R2s_20` — the closed
    forms of the base vectors, of `z` and of the second-order response.

Corrections.
None: an extension (closed forms of the responses of `OneAxisFieldLoaded` in the variables of
`Loaded.harmG_two_locus`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Complex Matrix
open powerlib.ParametricResonance
open powerlib.Dynamics.SparseComplexForm
open powerlib.Dynamics.SparsePolyCertificate (Poly eval evalMon)

namespace KappaThreeChain

/-- The real factors of the denominators: `ν, s, e, w, c, e + s, e² + ν², s² + ν², s² + 4ν²,
`s² + 9ν², s² + 16ν², s² + 25ν², 3t² + 1` over `(ν, s, e, t, x, w, c, V, k)`. -/
def FS : List PPoly :=
  [(encode [(1, [1])]), (encode [(1, [0, 1])]), (encode [(1, [0, 0, 1])]),
   (encode [(1, [0, 0, 0, 0, 0, 1])]), (encode [(1, [0, 0, 0, 0, 0, 0, 1])]),
   (encode [(1, [0, 1]), (1, [0, 0, 1])]), (encode [(1, [2]), (1, [0, 0, 2])]),
   (encode [(1, [2]), (1, [0, 2])]), (encode [(4, [2]), (1, [0, 2])]),
   (encode [(9, [2]), (1, [0, 2])]), (encode [(16, [2]), (1, [0, 2])]),
   (encode [(25, [2]), (1, [0, 2])]), (encode [(1, []), (3, [0, 0, 0, 2])])]

/-- The closed form of the atom `ω₀`. -/
def aF_w : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `−K₁/(2H) = −κ/w`. -/
def aF_a : CForm :=
  ⟨1, [0, 0, 0, 1],
    encode [((Int.negSucc 0), [2]), ((Int.negSucc 0), [0, 1, 1]), ((Int.negSucc 0), [0, 0, 2])], []⟩
/-- The closed form of the atom `−D₀/(2H) = −(s + e)`. -/
def aF_b : CForm :=
  ⟨1, [],
    encode [((Int.negSucc 0), [0, 1]), ((Int.negSucc 0), [0, 0, 1])], []⟩
/-- The closed form of the atom `−K₂/(2H)`. -/
def aF_c : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `−K₄/T'_{d0} = −(e + s)(e² + ν²)/(w c)`. -/
def aF_d : CForm :=
  ⟨1, [0, 0, 0, 1, 1],
    encode [((Int.negSucc 0), [2, 1]), ((Int.negSucc 0), [2, 0, 1]), ((Int.negSucc 0), [0, 1, 2]),
       ((Int.negSucc 0), [0, 0, 3])], []⟩
/-- The closed form of the atom `−1/(K₃T'_{d0})`. -/
def aF_e : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 1])], []⟩
/-- The closed form of the atom `ν`. -/
def aF_nu : CForm :=
  ⟨1, [],
    encode [(1, [1])], []⟩
/-- The closed form of the atom `σ`. -/
def aF_sig : CForm :=
  ⟨1, [],
    encode [(1, [0, 1])], []⟩
/-- The closed form of the atom `V̂/T'_{d0}`. -/
def aF_V : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 0, 0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `D̂/(2H)`. -/
def aF_k : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 0, 0, 0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `K₁δ/(2H) = x/w`. -/
def aF_al : CForm :=
  ⟨1, [0, 0, 0, 1],
    encode [(1, [0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `K₁E/(2H) = −c t`. -/
def aF_be : CForm :=
  ⟨1, [],
    encode [((Int.negSucc 0), [0, 0, 0, 1, 0, 0, 1])], []⟩
/-- The closed form of the atom `K₄δ/T'_{d0} = −d t`. -/
def aF_ga : CForm :=
  ⟨1, [0, 0, 0, 1, 1],
    encode [(1, [2, 1, 0, 1]), (1, [2, 0, 1, 1]), (1, [0, 1, 2, 1]), (1, [0, 0, 3, 1])], []⟩
/-- The closed form of the atom `K₁δδ/(2H)`. -/
def aF_al2 : CForm :=
  ⟨1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    encode [((Int.negSucc 3), [2]), ((Int.negSucc 3), [0, 1, 1]), ((Int.negSucc 3), [0, 0, 2]),
       ((Int.negSucc 2), [0, 0, 0, 1, 1]), (3, [0, 0, 0, 3, 1])], []⟩
/-- The closed form of the atom `K₁δE/(2H) = c`. -/
def aF_be2 : CForm :=
  ⟨1, [],
    encode [(1, [0, 0, 0, 0, 0, 0, 1])], []⟩
/-- The closed form of the atom `K₄δδ/T'_{d0} = d`. -/
def aF_ga2 : CForm :=
  ⟨1, [0, 0, 0, 1, 1],
    encode [((Int.negSucc 0), [2, 1]), ((Int.negSucc 0), [2, 0, 1]), ((Int.negSucc 0), [0, 1, 2]),
       ((Int.negSucc 0), [0, 0, 3])], []⟩
/-- The closed form of the atom `K₁δδδ/(2H)`. -/
def aF_al3 : CForm :=
  ⟨1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    encode [((Int.negSucc 0), [0, 0, 0, 0, 1]), ((Int.negSucc 11), [2, 0, 0, 1]),
       ((Int.negSucc 11), [0, 1, 1, 1]), ((Int.negSucc 11), [0, 0, 2, 1]),
       ((Int.negSucc 14), [0, 0, 0, 2, 1])], []⟩
/-- The closed form of the atom `K₁δδδδ/(2H)`. -/
def aF_al4 : CForm :=
  ⟨1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    encode [(16, [2]), (16, [0, 1, 1]), (16, [0, 0, 2]), (15, [0, 0, 0, 1, 1]),
       ((Int.negSucc 11), [2, 0, 0, 2]), ((Int.negSucc 11), [0, 1, 1, 2]),
       ((Int.negSucc 11), [0, 0, 2, 2]), ((Int.negSucc 14), [0, 0, 0, 3, 1])], []⟩
/-- The closed forms of the atoms (`Loaded.ktAtoms`). -/
def atomF : List CForm :=
  [aF_w, aF_a, aF_b, aF_c, aF_d, aF_e, aF_nu, aF_sig, aF_V, aF_k, aF_al, aF_be, aF_ga, aF_al2,
   aF_be2, aF_ga2, aF_al3, aF_al4]

/-- The closed form of `m.rightVec 0`. -/
def F_rv0 : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 0), 64)]
  j :=
    [(1, 25)]

/-- The closed form of `m.rightVec 1`. -/
def F_rv1 : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 0), 3)]
  j :=
    [((Int.negSucc 0), 9)]

/-- The closed form of `m.rightVec 2`. -/
def F_rv2 : CForm where
  c := 1
  ns := [0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 11), ((Int.negSucc 0), 19), ((Int.negSucc 0), 74), ((Int.negSucc 0), 124)]
  j :=
    []

/-- The closed form of `((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 *
    ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ)
    : ℂ)))))`. -/
def F_ln : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 1), 155), (2, 259)]
  j :=
    [((Int.negSucc 1), 103), ((Int.negSucc 1), 389)]

/-- The closed form of `(((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 *
    ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ)
    : ℂ))))))⁻¹`. -/
def F_lni : CForm where
  c := 2
  ns := [1, 0, 0, 1, 0, 0, 1, 1]
  r :=
    [((Int.negSucc 0), 5), (1, 9)]
  j :=
    [(1, 3), (1, 14)]

/-- The closed form of `m.leftVec 0`. -/
def F_lv0 : CForm where
  c := 2
  ns := [1, 0, 0, 1, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 9)]
  j :=
    [((Int.negSucc 0), 3), ((Int.negSucc 0), 8), ((Int.negSucc 0), 14)]

/-- The closed form of `m.leftVec 1`. -/
def F_lv1 : CForm where
  c := 2
  ns := [1, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 1)]
  j :=
    [((Int.negSucc 0), 2)]

/-- The closed form of `m.leftVec 2`. -/
def F_lv2 : CForm where
  c := 2
  ns := [1, 0, 0, 0, 0, 0, 1, 1]
  r :=
    [((Int.negSucc 0), 101), (1, 169)]
  j :=
    [(1, 67), (1, 254)]

/-- The closed form of `((m.fieldRight 0 : ℝ) : ℂ)`. -/
def F_fr0 : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 0), 38), ((Int.negSucc 0), 64)]
  j :=
    []

/-- The closed form of `((m.fieldRight 1 : ℝ) : ℂ)`. -/
def F_fr1 : CForm where
  c := 1
  ns := []
  r :=
    [(1, 8), (1, 14)]
  j :=
    []

/-- The closed form of `((m.fieldRight 2 : ℝ) : ℂ)`. -/
def F_fr2 : CForm where
  c := 1
  ns := [0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 11), ((Int.negSucc 0), 19), ((Int.negSucc 0), 74), ((Int.negSucc 0), 124)]
  j :=
    []

/-- The closed form of `((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) ^
    2 + m.ν ^ 2) : ℝ) : ℂ)`. -/
def F_fln : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 0), 155), ((Int.negSucc 0), 259), ((Int.negSucc 0), 350), ((Int.negSucc 0), 584)]
  j :=
    []

/-- The closed form of `(((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0))
    ^ 2 + m.ν ^ 2) : ℝ) : ℂ))⁻¹`. -/
def F_flni : CForm where
  c := 1
  ns := [0, 0, 0, 1, 0, 1, 0, 1]
  r :=
    [((Int.negSucc 0), 0)]
  j :=
    []

/-- The closed form of `((m.fieldLeft 0 : ℝ) : ℂ)`. -/
def F_fl0 : CForm where
  c := 1
  ns := [0, 0, 0, 1, 0, 0, 0, 1]
  r :=
    [(1, 4)]
  j :=
    []

/-- The closed form of `((m.fieldLeft 1 : ℝ) : ℂ)`. -/
def F_fl1 : CForm where
  c := 1
  ns := [0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [(1, 0)]
  j :=
    []

/-- The closed form of `((m.fieldLeft 2 : ℝ) : ℂ)`. -/
def F_fl2 : CForm where
  c := 1
  ns := [0, 0, 0, 0, 0, 1, 0, 1]
  r :=
    [((Int.negSucc 0), 16)]
  j :=
    []

/-- The closed form of `(-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) +
    ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ))))`. -/
def F_dz : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 2), 11)]
  j :=
    [((Int.negSucc 5), 7)]

/-- The closed form of `((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ)
    + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))⁻¹`. -/
def F_dzi : CForm where
  c := 3
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 2)]
  j :=
    [(2, 1)]

/-- The closed form of `m.z 0`. -/
def F_z0 : CForm where
  c := 3
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 12596)]
  j :=
    [(2, 8397)]

/-- The closed form of `m.z 1`. -/
def F_z1 : CForm where
  c := 3
  ns := [1, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 3), 645)]
  j :=
    [((Int.negSucc 1), 968)]

/-- The closed form of `m.z 2`. -/
def F_z2 : CForm where
  c := 3
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 227), ((Int.negSucc 3), 379), ((Int.negSucc 0), 854),
     ((Int.negSucc 0), 1424)]
  j :=
    [((Int.negSucc 5), 151), ((Int.negSucc 1), 341), (2, 949)]

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0)`. -/
def F_hc0 : CForm where
  c := 1
  ns := []
  r :=
    [(1, 11)]
  j :=
    []

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹`. -/
def F_hci0 : CForm where
  c := 1
  ns := [2, 1]
  r :=
    [(1, 0)]
  j :=
    []

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I))`. -/
def F_hc1 : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 2), 11)]
  j :=
    [((Int.negSucc 5), 7)]

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹`. -/
def F_hci1 : CForm where
  c := 3
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 2)]
  j :=
    [(2, 1)]

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I))`. -/
def F_hc2 : CForm where
  c := 1
  ns := []
  r :=
    [((Int.negSucc 14), 11)]
  j :=
    [((Int.negSucc 59), 7)]

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I)))⁻¹`. -/
def F_hci2 : CForm where
  c := 15
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 2)]
  j :=
    [(4, 1)]

/-- The closed form of `((m.hZero m.z 0 : ℝ) : ℂ)`. -/
def F_hz0 : CForm where
  c := 1
  ns := []
  r :=
    []
  j :=
    []

/-- The closed form of `((m.hZero m.z 1 : ℝ) : ℂ)`. -/
def F_hz1 : CForm where
  c := 36
  ns := [4, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 14919046), ((Int.negSucc 5), 37975755), (2, 142409084), (2, 237348474)]
  j :=
    []

/-- The closed form of `((m.hZero m.z 2 : ℝ) : ℂ)`. -/
def F_hz2 : CForm where
  c := 36
  ns := [4, 0, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 6701603), ((Int.negSucc 0), 11169339), ((Int.negSucc 0), 41885024),
     ((Int.negSucc 0), 69808374)]
  j :=
    []

/-- The closed form of `((m.w0 0 : ℝ) : ℂ)`. -/
def F_w0_0 : CForm where
  c := 36
  ns := [6, 1, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [(1, 969738054), ((Int.negSucc 0), 1481054483), (5, 2468424139), ((Int.negSucc 2), 9256590524),
     ((Int.negSucc 2), 15427650874)]
  j :=
    []

/-- The closed form of `((m.w0 1 : ℝ) : ℂ)`. -/
def F_w0_1 : CForm where
  c := 1
  ns := []
  r :=
    []
  j :=
    []

/-- The closed form of `((m.w0 2 : ℝ) : ℂ)`. -/
def F_w0_2 : CForm where
  c := 36
  ns := [6, 1, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [(1, 10531091), (1, 17551819), (5, 26806415), (5, 44677359), (1, 65819324),
     ((Int.negSucc 2), 100524059), (1, 109698874), ((Int.negSucc 0), 167540099), (2, 279233499),
     ((Int.negSucc 2), 628275374), ((Int.negSucc 5), 1047125624), ((Int.negSucc 2), 1745209374)]
  j :=
    []

/-- The closed form of `m.w1 0`. -/
def F_w1_0 : CForm where
  c := 9
  ns := [3, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [((Int.negSucc 15), 772615), (4, 1738385), (8, 2897309)]
  j :=
    [((Int.negSucc 15), 1158923), ((Int.negSucc 7), 1931539), (2, 4345964)]

/-- The closed form of `m.w1 1`. -/
def F_w1_1 : CForm where
  c := 9
  ns := [2, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [(32, 89147), (16, 148579), ((Int.negSucc 3), 334304)]
  j :=
    [((Int.negSucc 31), 59431), (8, 133721), (16, 222869)]

/-- The closed form of `m.w1 2`. -/
def F_w1_2 : CForm where
  c := 9
  ns := [3, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [(8, 31463), (8, 52439), (8, 196649), (8, 327749)]
  j :=
    [((Int.negSucc 7), 20975), ((Int.negSucc 7), 34959), (2, 47195), (2, 78659),
     ((Int.negSucc 7), 131099), ((Int.negSucc 7), 218499), (2, 294974), (2, 491624)]

/-- The closed form of `m.w2 0`. -/
def F_w2_0 : CForm where
  c := 540
  ns := [6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1]
  r :=
    [((Int.negSucc 63), 3103161775), (32, 6982113995), ((Int.negSucc 383), 7898957247),
     (20, 11636856659), ((Int.negSucc 147), 17772653807), ((Int.negSucc 0), 26182927484),
     ((Int.negSucc 155), 29621089679), (17, 39988471067), (64, 49368482799),
     ((Int.negSucc 20), 66647451779), ((Int.negSucc 91), 111079086299),
     ((Int.negSucc 59), 185131810499), (3, 249927944174), (3, 416546573624)]
  j :=
    [((Int.negSucc 79), 4654742663), ((Int.negSucc 15), 7757904439), (4, 10473170993),
     ((Int.negSucc 207), 11848435871), (8, 17455284989), (176, 19747393119),
     ((Int.negSucc 111), 26658980711), ((Int.negSucc 7), 44431634519), (128, 74052724199),
     ((Int.negSucc 3), 99971177669), (48, 123421206999), ((Int.negSucc 27), 166618629449),
     ((Int.negSucc 23), 277697715749)]

/-- The closed form of `m.w2 1`. -/
def F_w2_1 : CForm where
  c := 135
  ns := [5, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1]
  r :=
    [(80, 358057127), (16, 596761879), ((Int.negSucc 3), 805628537), (208, 911418143),
     ((Int.negSucc 7), 1342714229), ((Int.negSucc 175), 1519030239), (112, 2050690823),
     (8, 3417818039), ((Int.negSucc 127), 5696363399), (4, 7690090589),
     ((Int.negSucc 47), 9493938999), (28, 12816817649), (24, 21361362749)]
  j :=
    [((Int.negSucc 63), 238704751), (32, 537085691), ((Int.negSucc 383), 607612095),
     (20, 895142819), ((Int.negSucc 147), 1367127215), ((Int.negSucc 0), 2014071344),
     ((Int.negSucc 155), 2278545359), (17, 3076036235), (64, 3797575599),
     ((Int.negSucc 20), 5126727059), ((Int.negSucc 91), 8544545099),
     ((Int.negSucc 59), 14240908499), (3, 19225226474), (3, 32042044124)]

/-- The closed form of `m.w2 2`. -/
def F_w2_2 : CForm where
  c := 540
  ns := [6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1]
  r :=
    [(20, 126373103), (20, 210621839), ((Int.negSucc 0), 284339483), (292, 321676991),
     ((Int.negSucc 0), 473899139), (164, 536128319), (43, 723773231), (20, 789831899),
     ((Int.negSucc 127), 893547199), (47, 1206288719), (20, 1316386499),
     ((Int.negSucc 0), 1777121774), (236, 2010481199), (3, 2714149619),
     ((Int.negSucc 0), 2961869624), (104, 3350801999), (49, 4523582699),
     ((Int.negSucc 127), 5584669999), (50, 7539304499), ((Int.negSucc 55), 12565507499),
     (3, 16963435124), ((Int.negSucc 59), 20942512499), (6, 28272391874), (3, 47120653124)]
  j :=
    [((Int.negSucc 15), 84248735), ((Int.negSucc 15), 140414559), (8, 189559655),
     ((Int.negSucc 335), 214451327), (8, 315932759), ((Int.negSucc 335), 357418879), (8, 482515487),
     ((Int.negSucc 15), 526554599), ((Int.negSucc 103), 804192479), ((Int.negSucc 15), 877590999),
     (8, 1085659847), (8, 1184747849), ((Int.negSucc 399), 1340320799),
     ((Int.negSucc 7), 1809433079), (8, 1974579749), ((Int.negSucc 287), 2233867999),
     ((Int.negSucc 31), 3015721799), ((Int.negSucc 127), 5026202999), (8, 6785374049),
     ((Int.negSucc 63), 8377004999), ((Int.negSucc 7), 11308956749), (48, 13961674999),
     ((Int.negSucc 39), 18848261249), ((Int.negSucc 23), 31413768749)]

/-- The closed form of `((m.R2c 1 0 : ℝ) : ℂ)`. -/
def F_R2c_10 : CForm where
  c := 36
  ns := [6, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]
  r :=
    [(10, 65101295), (2, 244129859), (2, 406883099), ((Int.negSucc 0), 820547584), (5, 1253199947),
     ((Int.negSucc 3), 2088666579), (23, 3189963503), (5, 5316605839), (4, 7832499674),
     ((Int.negSucc 8), 11962363139), (4, 13054166124), ((Int.negSucc 6), 19937271899),
     (2, 33228786499), ((Int.negSucc 2), 40206831664), (3, 61406797451),
     ((Int.negSucc 2), 74764769624), ((Int.negSucc 11), 102344662419),
     ((Int.negSucc 5), 124607949374), (15, 156308211695), ((Int.negSucc 2), 207679915624),
     (15, 260513686159), (12, 383792484074), ((Int.negSucc 8), 586155793859), (12, 639654140124),
     ((Int.negSucc 2), 976926323099), (6, 1628210538499), ((Int.negSucc 8), 3663473711624),
     ((Int.negSucc 17), 6105789519374), ((Int.negSucc 8), 10176315865624)]
  j :=
    []

/-- The closed form of `((m.R2c 1 2 : ℝ) : ℂ)`. -/
def F_R2c_12 : CForm where
  c := 36
  ns := [6, 1, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [((Int.negSucc 0), 3596846603), (1, 115398828544), ((Int.negSucc 0), 176245483595),
     (5, 293742472659), ((Int.negSucc 2), 1101534272474), ((Int.negSucc 2), 1835890454124)]
  j :=
    []

/-- The closed form of `((m.R2c 2 0 : ℝ) : ℂ)`. -/
def F_R2c_20 : CForm where
  c := 36
  ns := [6, 1, 0, 0, 0, 0, 0, 0, 1]
  r :=
    [(1, 11488463), (1, 19147439), (1, 71802899), (1, 119671499), ((Int.negSucc 0), 368588219),
     (1, 562934735), ((Int.negSucc 0), 614313699), ((Int.negSucc 3), 938224559),
     ((Int.negSucc 4), 1563707599), ((Int.negSucc 0), 2303676374), (4, 3518342099),
     ((Int.negSucc 0), 3839460624), (2, 5863903499), ((Int.negSucc 1), 9773172499),
     (3, 21989638124), (6, 36649396874), (3, 61082328124)]
  j :=
    []

/-- The closed form of `m.R2f 1 0`. -/
def F_R2f_10 : CForm where
  c := 9
  ns := [3, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [(16, 653751), ((Int.negSucc 3), 1470941), ((Int.negSucc 7), 2451569), (8, 3744215),
     (8, 6240359), (8, 23401349), (8, 39002249)]
  j :=
    [(16, 980627), (8, 1634379), ((Int.negSucc 7), 2496143), ((Int.negSucc 1), 3677354),
     ((Int.negSucc 7), 4160239), (2, 5616323), (2, 9360539), ((Int.negSucc 7), 15600899),
     ((Int.negSucc 7), 26001499), (2, 35102024), (2, 58503374)]

/-- The closed form of `m.R2f 1 2`. -/
def F_R2f_12 : CForm where
  c := 9
  ns := [3, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [((Int.negSucc 15), 91941303), (4, 206867933), (8, 344779889)]
  j :=
    [((Int.negSucc 15), 137911955), ((Int.negSucc 7), 229853259), (2, 517169834)]

/-- The closed form of `m.R2f 2 0`. -/
def F_R2f_20 : CForm where
  c := 9
  ns := [3, 0, 0, 0, 0, 0, 0, 0, 2]
  r :=
    [(16, 293663), (16, 489439), ((Int.negSucc 3), 660743), ((Int.negSucc 11), 1101239),
     (8, 1835399), (16, 3058999), ((Int.negSucc 3), 4129649), ((Int.negSucc 11), 6882749),
     ((Int.negSucc 7), 11471249)]
  j :=
    [(16, 440495), (24, 734159), (8, 1223599), ((Int.negSucc 1), 1651859), (14, 2753099),
     (24, 4588499), (8, 7647499), ((Int.negSucc 1), 10324124), ((Int.negSucc 1), 17206874)]

/-- The closed form of `m.R2s 1 0`. -/
def F_R2s_10 : CForm where
  c := 540
  ns := [6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1]
  r :=
    [((Int.negSucc 9599), 347206911), ((Int.negSucc 2039), 781215551),
     ((Int.negSucc 5759), 1302025919), ((Int.negSucc 89), 1757734991),
     ((Int.negSucc 1919), 2170043199), (64, 2625752271), (120, 2929558319), (360, 4882597199),
     ((Int.negSucc 31), 5907942611), (30, 6591506219), ((Int.negSucc 2495), 6683733055),
     ((Int.negSucc 19), 9846571019), (30, 10985843699), (708, 15038399375),
     ((Int.negSucc 17279), 17013138687), (1, 22154784794), (176, 25063998959), (27, 33836398595),
     ((Int.negSucc 7987), 38279562047), ((Int.negSucc 63), 41773331599), (20, 56393997659),
     ((Int.negSucc 5595), 63799270079), ((Int.negSucc 406), 86129014607), (112, 93989996099),
     (5632, 106332116799), (192, 128661861327), ((Int.negSucc 1752), 143548357679),
     (80, 156649993499), ((Int.negSucc 3), 211477491224), ((Int.negSucc 843), 239247262799),
     ((Int.negSucc 95), 289489187987), ((Int.negSucc 86), 322983804779), (4032, 327502919743),
     ((Int.negSucc 3), 352462485374), (104, 398745437999), ((Int.negSucc 59), 482481979979),
     ((Int.negSucc 40), 538306341299), ((Int.negSucc 127), 664575729999),
     ((Int.negSucc 35), 736881569423), (50, 897177235499), (3, 1085584454954), (528, 1228135949039),
     ((Int.negSucc 55), 1495295392499), ((Int.negSucc 98), 1657983531203), (876, 1875698540351),
     (3, 2018648779874), ((Int.negSucc 191), 2046893248399), ((Int.negSucc 59), 2492158987499),
     (60, 2763305885339), (492, 3126164233919), (6, 3364414633124), (129, 4220321715791),
     (336, 4605509808899), ((Int.negSucc 383), 5210273723199), (3, 5607357721874),
     (141, 7033869526319), (240, 7675849681499), ((Int.negSucc 11), 10362397070024),
     (708, 11723115877199), (9, 15826206434219), ((Int.negSucc 11), 17270661783374),
     (312, 19538526461999), (147, 26377010723699), ((Int.negSucc 383), 32564210769999),
     (150, 43961684539499), ((Int.negSucc 167), 73269474232499), (9, 98913790213874),
     ((Int.negSucc 179), 122115790387499), (18, 164856317023124), (9, 274760528371874)]
  j :=
    [((Int.negSucc 5759), 520810367), (3840, 868017279), ((Int.negSucc 1319), 1171823327),
     ((Int.negSucc 2639), 1953038879), ((Int.negSucc 59), 2636602487),
     ((Int.negSucc 1919), 3255064799), (80, 3938628407), ((Int.negSucc 179), 4394337479),
     (16, 6564380679), ((Int.negSucc 119), 7323895799), ((Int.negSucc 3), 8861913917),
     ((Int.negSucc 2687), 10025599583), ((Int.negSucc 7), 14769856529),
     ((Int.negSucc 191), 16709332639), ((Int.negSucc 59), 22557599063),
     ((Int.negSucc 6095), 25519708031), (16, 37595998439), (11184, 42532846719),
     ((Int.negSucc 3231), 57419343071), ((Int.negSucc 143), 62659997399), (4, 84590996489),
     (3496, 95698905119), ((Int.negSucc 63), 104433328999), ((Int.negSucc 171), 129193521911),
     (36, 140984994149), (5360, 159498175199), (240, 192992791991), (172, 215322536519),
     (32, 234974990249), ((Int.negSucc 287), 265830291999), (48, 321654653319), (328, 358870894199),
     ((Int.negSucc 11), 434233781981), (3456, 491254379615), ((Int.negSucc 127), 598118156999),
     ((Int.negSucc 23), 723722969969), (8, 807459511949), ((Int.negSucc 575), 818757299359),
     ((Int.negSucc 63), 996863594999), (540, 1105322354135), ((Int.negSucc 1007), 1250465693567),
     ((Int.negSucc 7), 1345765853249), (48, 1661439324999), (48, 1842203923559),
     ((Int.negSucc 1007), 2084109489279), ((Int.negSucc 39), 2242943088749), (24, 2813547810527),
     ((Int.negSucc 431), 3070339872599), ((Int.negSucc 23), 3738238481249), (12, 4144958828009),
     ((Int.negSucc 311), 4689246350879), ((Int.negSucc 191), 5117233120999), (24, 6330482573687),
     (108, 6908264713349), ((Int.negSucc 1199), 7815410584799), ((Int.negSucc 23), 10550804289479),
     (96, 11513774522249), ((Int.negSucc 863), 13025684307999), ((Int.negSucc 95), 17584673815799),
     ((Int.negSucc 383), 29307789692999), (24, 39565516085549), ((Int.negSucc 191), 48846316154999),
     ((Int.negSucc 23), 65942526809249), (144, 81410526924999),
     ((Int.negSucc 119), 109904211348749), ((Int.negSucc 71), 183173685581249)]

/-- The closed form of `m.R2s 1 2`. -/
def F_R2s_12 : CForm where
  c := 540
  ns := [6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1]
  r :=
    [(960, 19183181887), ((Int.negSucc 179), 43162159247), ((Int.negSucc 14), 97114858307),
     ((Int.negSucc 63), 369276251343), (32, 830871565523), ((Int.negSucc 383), 939975912511),
     (20, 1384785942539), ((Int.negSucc 147), 2114945803151), ((Int.negSucc 0), 3115768370714),
     ((Int.negSucc 155), 3524909671919), (17, 4758628057091), (64, 5874849453199),
     ((Int.negSucc 20), 7931046761819), ((Int.negSucc 91), 13218411269699),
     ((Int.negSucc 59), 22030685449499), (3, 29741425356824), (3, 49569042261374)]
  j :=
    [(960, 28774772831), (60, 64743238871), ((Int.negSucc 79), 553914377015),
     ((Int.negSucc 15), 923190628359), (4, 1246307348285), ((Int.negSucc 207), 1409963868767),
     (8, 2077178913809), (176, 2349939781279), ((Int.negSucc 111), 3172418704727),
     ((Int.negSucc 7), 5287364507879), (128, 8812274179799), ((Int.negSucc 3), 11896570142729),
     (48, 14687123632999), ((Int.negSucc 27), 19827616904549), ((Int.negSucc 23), 33046028174249)]

/-- The closed form of `m.R2s 2 0`. -/
def F_R2s_20 : CForm where
  c := 540
  ns := [6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1]
  r :=
    [((Int.negSucc 959), 61271807), ((Int.negSucc 959), 102119679), (180, 137861567),
     (180, 229769279), (15, 310188527), ((Int.negSucc 959), 382948799), (15, 516980879),
     ((Int.negSucc 959), 638247999), (180, 861634799), (64, 1179482303), (180, 1436057999),
     (15, 1938678299), (64, 1965803839), ((Int.negSucc 31), 2653835183), (384, 3002318591),
     (15, 3231130499), ((Int.negSucc 51), 4423058639), (384, 5003864319), (148, 6755216831),
     (44, 7371764399), (1, 9951881939), (304, 11258694719), (64, 12286273999),
     ((Int.negSucc 16), 15199237871), ((Int.negSucc 30), 16586469899), (476, 18764491199),
     (4, 25332063119), ((Int.negSucc 51), 27644116499), (320, 31274151999), (261, 42220105199),
     ((Int.negSucc 19), 46073527499), (1, 62199262124), (456, 70366841999),
     ((Int.negSucc 19), 94995236699), (1, 103665436874), (152, 117278069999),
     ((Int.negSucc 1), 158325394499), ((Int.negSucc 63), 195463449999), (110, 263875657499),
     (152, 439792762499), ((Int.negSucc 2), 593720229374), (60, 732987937499),
     ((Int.negSucc 5), 989533715624), ((Int.negSucc 2), 1649222859374)]
  j :=
    [((Int.negSucc 959), 91907711), ((Int.negSucc 959), 153179519), ((Int.negSucc 59), 206792351),
     ((Int.negSucc 59), 344653919), ((Int.negSucc 959), 574423199), ((Int.negSucc 959), 957371999),
     ((Int.negSucc 59), 1292452199), (80, 1769223455), ((Int.negSucc 59), 2154086999),
     (96, 2948705759), ((Int.negSucc 3), 3980752775), (208, 4503477887), (16, 4914509599),
     ((Int.negSucc 11), 6634587959), (32, 7505796479), (112, 10132825247), (72, 11057646599),
     ((Int.negSucc 175), 12509660799), (120, 16888042079), (96, 18429410999),
     ((Int.negSucc 3), 24879704849), (88, 28146736799), (16, 30715684999), (4, 37998094679),
     ((Int.negSucc 11), 41466174749), ((Int.negSucc 143), 46911227999), (144, 63330157799),
     ((Int.negSucc 7), 69110291249), ((Int.negSucc 223), 78185379999), (172, 105550262999),
     ((Int.negSucc 95), 175917104999), (4, 237488091749), ((Int.negSucc 175), 293195174999),
     (32, 395813486249), ((Int.negSucc 47), 488658624999), (52, 659689143749), (24, 1099481906249)]

end KappaThreeChain

open KappaThreeChain

namespace Loaded

variable (m : Loaded)

/-- The point `(ν, σ, −1/τ, cot δ₀, ω₀K₁δ/(2H), ω₀, −K₂/(2H), V̂/T'_{d0}, D̂/(2H))` of the
closed forms of the `κ₃` chain. -/
def lv : List ℝ :=
  [m.ν, m.sigma, -1 / m.tau, Real.cos m.δ0 / Real.sin m.δ0, m.ω₀ * (m.K1δ / (2 * m.H)), m.ω₀,
    -m.K2 / (2 * m.H), m.Vh / m.Td0, m.Dh / (2 * m.H)]

/-- The atoms of the closed forms of the `κ₃` chain: the Hopf data `ω₀`, `a = −K₁/(2H)`,
`b = −D₀/(2H)`, `c = −K₂/(2H)`, `d = −K₄/T'_{d0}`, `e = −1/(K₃T'_{d0})`, `ν`, `σ`, the pump
`V̂/T'_{d0}`, the damping `D̂/(2H)` and the slopes and curvatures of `K₁`, `K₄`. -/
def ktAtoms : List ℂ :=
  [(m.ω₀ : ℂ), ((-m.K1 / (2 * m.H) : ℝ) : ℂ), ((-m.D0 / (2 * m.H) : ℝ) : ℂ),
   ((-m.K2 / (2 * m.H) : ℝ) : ℂ), ((-m.K4 / m.Td0 : ℝ) : ℂ), ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ),
   (m.ν : ℂ), (m.sigma : ℂ), ((m.Vh / m.Td0 : ℝ) : ℂ), ((m.Dh / (2 * m.H) : ℝ) : ℂ),
   ((m.K1δ / (2 * m.H) : ℝ) : ℂ), ((m.K1E / (2 * m.H) : ℝ) : ℂ), ((m.K4δ / m.Td0 : ℝ) : ℂ),
   ((m.K1δδ / (2 * m.H) : ℝ) : ℂ), ((m.K1δE / (2 * m.H) : ℝ) : ℂ), ((m.K4δδ / m.Td0 : ℝ) : ℂ),
   ((m.K1δδδ / (2 * m.H) : ℝ) : ℂ), ((m.K1δδδδ / (2 * m.H) : ℝ) : ℂ)]

@[tmio M, powerlib_domain] private theorem lv_pv (q : Poly) : pv m.lv (encode q) = eval m.lv q :=
  pv_encode_len _ (by simp [lv]) q

/-- **The factors of the denominators do not vanish** at the point `lv` of a machine at its Hopf
point. -/
@[tmio M, powerlib_domain] theorem kt_facs (hH : 0 < m.H) (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2)
    (hσ : 0 < m.sigma) :
    ∀ f ∈ FS, pv m.lv f ≠ 0 := by
  obtain ⟨hK2, -, -⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have hτ : 0 < m.tau := by
    simp only [tau, K3, base, OneAxis.Machine.K₃]; exact mul_pos (div_pos ha hd) hT
  have hes : -1 / m.tau + m.sigma ≠ 0 := by
    rw [show -1 / m.tau + m.sigma = m.D0 / (2 * m.H) by simp only [sigma]; ring]
    exact div_ne_zero hD0 (by positivity)
  have hc : -m.K2 / (2 * m.H) ≠ 0 := div_ne_zero (neg_ne_zero.2 hK2) (by positivity)
  have he : -1 / m.tau ≠ 0 := div_ne_zero (by norm_num) hτ.ne'
  have hν0 : m.ν ≠ 0 := hν.ne'
  intro f hf
  simp only [FS, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [lv_pv] <;>
    simp only [eval, evalMon, lv, Int.cast_one, Int.cast_ofNat, pow_zero, pow_one, one_mul,
      mul_one, add_zero]
  · exact hν0
  · exact hσ.ne'
  · exact he
  · exact hω.ne'
  · exact hc
  · exact fun h => hes (by linarith)
  all_goals positivity

/-- **The closed forms of the atoms** at the Hopf point: `a w = −(ν² + s e + e²)`,
`d w c = −(e + s)(e² + ν²)`, `K₁E/(2H) = −c t`, `K₄δ/T'_{d0} = −d t`, `K₁δE/(2H) = c`,
`K₄δδ/T'_{d0} = d`, and `K₁δδ`, `K₁δδδ`, `K₁δδδδ = −5K₁δδ − 4K₁` through `t = cot δ₀`. -/
@[tmio M, powerlib_domain] theorem kt_atoms (hH : 0 < m.H) (hT : 0 < m.Td0) (ha : 0 < m.Xd' + m.Xe)
    (hd : 0 < m.Xd + m.Xe) (hω : 0 < m.ω₀) (hν : 0 < m.ν) (hD0 : m.D0 ≠ 0)
    (hβ : m.ν ^ 2 = m.ω₀ * m.K1 / (2 * m.H) + m.D0 / (2 * m.H * m.tau))
    (hγ : m.ω₀ * (m.K1 - m.K2 * m.K3 * m.K4) / (2 * m.H * m.tau) = m.sigma * m.ν ^ 2) :
    List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
      (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF := by
  obtain ⟨hK2, -, -⟩ := m.thresholdSign_eq hH hT ha hd hν hD0 hβ hγ
  have hsin : Real.sin m.δ0 ≠ 0 := by
    intro h0; apply hK2; simp [K2, base, OneAxis.Machine.K₂, h0]
  have hK3 : m.K3 ≠ 0 := by
    simp only [K3, base, OneAxis.Machine.K₃]; exact (div_pos ha hd).ne'
  have h1 : m.ν ^ 2 = -m.D0 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
      m.ω₀ * (-m.K1 / (2 * m.H)) := by
    have hβ' := hβ
    simp only [tau] at hβ'; rw [hβ']; field_simp; ring
  have h2 : m.ω₀ * (-m.K1 / (2 * m.H) * (-1 / (m.K3 * m.Td0)) -
        -m.K2 / (2 * m.H) * (-m.K4 / m.Td0)) =
        -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) * m.ν ^ 2 := by
    have hγ' := hγ
    simp only [tau, sigma] at hγ'
    rw [show -(-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) = 1 / (m.K3 * m.Td0) + m.D0 / (2 * m.H)
      by ring, ← hγ']
    field_simp
  have hb : -m.D0 / (2 * m.H) = -m.sigma - -1 / (m.K3 * m.Td0) := by
    simp only [sigma, tau]; ring
  rw [hb] at h1 h2
  have hA : m.ω₀ * (-m.K1 / (2 * m.H)) =
      (-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2 := by linarith
  have hDd : m.ω₀ * (-m.K2 / (2 * m.H)) * (-m.K4 / m.Td0) =
      -(-1 / (m.K3 * m.Td0) + m.sigma) * ((-1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) := by
    linear_combination (-1 / (m.K3 * m.Td0)) * hA - h2
  obtain ⟨t, ht⟩ : ∃ t, t = Real.cos m.δ0 / Real.sin m.δ0 := ⟨_, rfl⟩
  have htS : t * Real.sin m.δ0 = Real.cos m.δ0 := by rw [ht]; field_simp
  have hc2 : m.K1δδ * (3 * t ^ 2 + 1) = 3 * m.K1δ * t ^ 3 - 3 * m.K1δ * t - 4 * m.K1 := by
    simp only [K1δδ, K1δ, K1, base, OneAxis.Machine.K₁, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (12 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
        t ^ 2) * Real.sin_sq_add_cos_sq m.δ0 +
      3 * (-4 * Real.cos m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
        t ^ 2 - 4 * Real.sin m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
        t + m.E0 * m.V / (m.Xd' + m.Xe) * t ^ 2 - m.E0 * m.V / (m.Xd' + m.Xe)) * htS
  have hc3 : m.K1δδδ * (3 * t ^ 2 + 1) =
      -m.K1δ * (3 * t ^ 2 + 1) - 12 * t * (m.K1 + m.K1δ * t) := by
    simp only [K1δδδ, K1δ, K1, base, OneAxis.Machine.K₁, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (-12 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) *
        t) * Real.sin_sq_add_cos_sq m.δ0 -
      12 * (-Real.cos m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) * t -
        Real.sin m.δ0 * ((m.Xq - m.Xd') * m.V ^ 2 / ((m.Xq + m.Xe) * (m.Xd' + m.Xe))) +
        m.E0 * m.V / (m.Xd' + m.Xe) * t) * htS
  have hc4 : m.K1δδδδ = -5 * m.K1δδ - 4 * m.K1 := by
    simp only [K1δδδδ, K1δδ, K1, base, OneAxis.Machine.K₁]; ring
  have hβi : m.K1E / (2 * m.H) = -(-m.K2 / (2 * m.H)) * t := by
    rw [ht]; simp only [K1E, K2, base, OneAxis.Machine.K₂]; try field_simp
  have hγi : m.K4δ / m.Td0 = -(-m.K4 / m.Td0) * t := by
    rw [ht]; simp only [K4δ, K4, base, OneAxis.Machine.K₄]; try field_simp
  have hβ₂i : m.K1δE / (2 * m.H) = -m.K2 / (2 * m.H) := by
    simp only [K1δE, K2, base, OneAxis.Machine.K₂] <;> ring
  have hγ₂i : m.K4δδ / m.Td0 = -m.K4 / m.Td0 := by
    simp only [K4δδ, K4, base, OneAxis.Machine.K₄] <;> ring
  have h2' : m.K1δδ / (2 * m.H) * (m.ω₀ * (3 * t ^ 2 + 1)) =
      3 * (m.ω₀ * (m.K1δ / (2 * m.H))) * t ^ 3 - 3 * (m.ω₀ * (m.K1δ / (2 * m.H))) * t +
        4 * ((-m.sigma - -1 / (m.K3 * m.Td0)) * (-1 / (m.K3 * m.Td0)) - m.ν ^ 2) := by
    linear_combination (m.ω₀ / (2 * m.H)) * hc2 + 4 * hA
  rw [show atomF = [aF_w, aF_a, aF_b, aF_c, aF_d, aF_e, aF_nu, aF_sig, aF_V, aF_k, aF_al, aF_be,
      aF_ga, aF_al2, aF_be2, aF_ga2, aF_al3, aF_al4] from rfl, ktAtoms]
  refine .cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by
      decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form
      ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons
      ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩
      (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by
      decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.cons ⟨real_form
      ?_, by decide⟩ (.cons ⟨real_form ?_, by decide⟩ (.nil))))))))))))))))))
  all_goals simp only [aF_w, aF_a, aF_b, aF_c, aF_d, aF_e, aF_nu, aF_sig, aF_V, aF_k, aF_al, aF_be,
      aF_ga, aF_al2, aF_be2, aF_ga2, aF_al3, aF_al4, FS, pv_denP_cons, pv_denP_nil, lv_pv]
  all_goals simp only [eval, evalMon, lv, tau, ← ht, Int.cast_one, Int.cast_ofNat,
    Int.cast_negSucc, pow_zero, pow_one, one_mul, mul_one, add_zero, Nat.cast_one, Nat.cast_ofNat]
  all_goals first
    | ring1
    | (simp only [sigma, tau]; ring1)
    | linear_combination hA
    | linear_combination hDd
    | (rw [hβi]; ring1)
    | (rw [hγi]; linear_combination (-t) * hDd)
    | linear_combination h2'
    | exact hβ₂i
    | (rw [hβ₂i]; ring1)
    | (rw [hγ₂i]; linear_combination hDd)
    | linear_combination (m.ω₀ / (2 * m.H)) * hc3 + 12 * t * hA
    | (rw [hc4]; linear_combination (-5) * h2' + 4 * (3 * t ^ 2 + 1) * hA)

/-- The closed form of `m.rightVec 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_rv0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.rightVec 0) * ((F_rv0.c : ℂ) * (pv m.lv (denP FS F_rv0.ns) : ℂ)) =
      (pv m.lv F_rv0.r : ℂ) + (pv m.lv F_rv0.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.atom 0) (.sub (.mulI (.atom 6)) (.atom 5)))
    (by
      simp only [Loaded.rightVec, HopfThree.hopfRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.rightVec 1` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_rv1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.rightVec 1) * ((F_rv1.c : ℂ) * (pv m.lv (denP FS F_rv1.ns) : ℂ)) =
      (pv m.lv F_rv1.r : ℂ) + (pv m.lv F_rv1.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.mulI (.atom 6)) (.sub (.mulI (.atom 6)) (.atom 5)))
    (by
      simp only [Loaded.rightVec, HopfThree.hopfRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.rightVec 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_rv2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.rightVec 2) * ((F_rv2.c : ℂ) * (pv m.lv (denP FS F_rv2.ns) : ℂ)) =
      (pv m.lv F_rv2.r : ℂ) + (pv m.lv F_rv2.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.atom 0) (.atom 4))
    (by
      simp only [Loaded.rightVec, HopfThree.hopfRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 *
    ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ)
    : ℂ)))))` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_ln (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 * ((m.ν : ℂ) * I) * ((m.ν
        : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))) * ((F_ln.c
        : ℂ) * (pv m.lv (denP FS F_ln.ns) : ℂ)) =
      (pv m.lv F_ln.r : ℂ) + (pv m.lv F_ln.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.mul (.atom 0) (.sub (.mulI (.atom 6)) (.atom 5))) (.mul (.mul (.int 2) (.mulI (.atom
      6))) (.sub (.mulI (.atom 6)) (.add (.atom 2) (.atom 5)))))
    (by
      simp only [Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `(((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 *
    ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ)
    : ℂ))))))⁻¹` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_lni (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) * (2 * ((m.ν : ℂ) * I) *
        ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ))))))⁻¹) *
        ((F_lni.c : ℂ) * (pv m.lv (denP FS F_lni.ns) : ℂ)) =
      (pv m.lv F_lni.r : ℂ) + (pv m.lv F_lni.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 4) (ms := [2, 0, 0, 2, 0, 0, 1, 1]) (m.kt_ln hF hA) (by decide +kernel)

/-- The closed form of `m.leftVec 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_lv0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.leftVec 0) * ((F_lv0.c : ℂ) * (pv m.lv (denP FS F_lv0.ns) : ℂ)) =
      (pv m.lv F_lv0.r : ℂ) + (pv m.lv F_lv0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) *
      (2 * ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 *
      m.Td0) : ℝ) : ℂ))))))⁻¹]) (atomF ++ [F_lni])
    (List.rel_append hA (.cons ⟨m.kt_lni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.sub (.mulI (.atom 6)) (.atom 2)) (.sub (.mulI (.atom 6)) (.atom 5))))
    (by
      simp only [Loaded.leftVec, HopfThree.hopfLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
        Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.leftVec 1` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_lv1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.leftVec 1) * ((F_lv1.c : ℂ) * (pv m.lv (denP FS F_lv1.ns) : ℂ)) =
      (pv m.lv F_lv1.r : ℂ) + (pv m.lv F_lv1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) *
      (2 * ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 *
      m.Td0) : ℝ) : ℂ))))))⁻¹]) (atomF ++ [F_lni])
    (List.rel_append hA (.cons ⟨m.kt_lni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.atom 0) (.sub (.mulI (.atom 6)) (.atom 5))))
    (by
      simp only [Loaded.leftVec, HopfThree.hopfLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
        Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.leftVec 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_lv2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.leftVec 2) * ((F_lv2.c : ℂ) * (pv m.lv (denP FS F_lv2.ns) : ℂ)) =
      (pv m.lv F_lv2.r : ℂ) + (pv m.lv F_lv2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ : ℂ) * ((m.ν : ℂ) * I - ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)) *
      (2 * ((m.ν : ℂ) * I) * ((m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 *
      m.Td0) : ℝ) : ℂ))))))⁻¹]) (atomF ++ [F_lni])
    (List.rel_append hA (.cons ⟨m.kt_lni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.atom 0) (.atom 3)))
    (by
      simp only [Loaded.leftVec, HopfThree.hopfLeft, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
        Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.fieldRight 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fr0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldRight 0 : ℝ) : ℂ)) * ((F_fr0.c : ℂ) * (pv m.lv (denP FS F_fr0.ns) : ℂ)) =
      (pv m.lv F_fr0.r : ℂ) + (pv m.lv F_fr0.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.atom 0) (.atom 2))
    (by
      simp only [Loaded.fieldRight, HopfThree.hopfFieldRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.fieldRight 1 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fr1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldRight 1 : ℝ) : ℂ)) * ((F_fr1.c : ℂ) * (pv m.lv (denP FS F_fr1.ns) : ℂ)) =
      (pv m.lv F_fr1.r : ℂ) + (pv m.lv F_fr1.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.add (.atom 2) (.atom 5)) (.atom 2))
    (by
      simp only [Loaded.fieldRight, HopfThree.hopfFieldRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.fieldRight 2 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fr2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldRight 2 : ℝ) : ℂ)) * ((F_fr2.c : ℂ) * (pv m.lv (denP FS F_fr2.ns) : ℂ)) =
      (pv m.lv F_fr2.r : ℂ) + (pv m.lv F_fr2.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.atom 0) (.atom 4))
    (by
      simp only [Loaded.fieldRight, HopfThree.hopfFieldRight, Matrix.cons_val, Matrix.of_apply,
        Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) ^
    2 + m.ν ^ 2) : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fln (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) : ℝ)
        : ℂ)) * ((F_fln.c : ℂ) * (pv m.lv (denP FS F_fln.ns) : ℂ)) =
      (pv m.lv F_fln.r : ℂ) + (pv m.lv F_fln.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.mul (.atom 0) (.atom 2)) (.add (.mul (.add (.atom 2) (.atom 5)) (.add (.atom 2) (.atom
      5))) (.mul (.atom 6) (.atom 6))))
    (by
      simp only [Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `(((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0))
    ^ 2 + m.ν ^ 2) : ℝ) : ℂ))⁻¹` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_flni (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 * m.Td0)) ^ 2 + m.ν ^ 2) : ℝ)
        : ℂ))⁻¹) * ((F_flni.c : ℂ) * (pv m.lv (denP FS F_flni.ns) : ℂ)) =
      (pv m.lv F_flni.r : ℂ) + (pv m.lv F_flni.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 1) (ms := [0, 0, 0, 2, 0, 2, 0, 2]) (m.kt_fln hF hA) (by decide +kernel)

/-- The closed form of `((m.fieldLeft 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fl0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldLeft 0 : ℝ) : ℂ)) * ((F_fl0.c : ℂ) * (pv m.lv (denP FS F_fl0.ns) : ℂ)) =
      (pv m.lv F_fl0.r : ℂ) + (pv m.lv F_fl0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 *
      m.Td0)) ^ 2 + m.ν ^ 2) : ℝ) : ℂ))⁻¹]) (atomF ++ [F_flni])
    (List.rel_append hA (.cons ⟨m.kt_flni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.atom 5) (.atom 2)))
    (by
      simp only [Loaded.fieldLeft, HopfThree.hopfFieldLeft, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.fieldLeft 1 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fl1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldLeft 1 : ℝ) : ℂ)) * ((F_fl1.c : ℂ) * (pv m.lv (denP FS F_fl1.ns) : ℂ)) =
      (pv m.lv F_fl1.r : ℂ) + (pv m.lv F_fl1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 *
      m.Td0)) ^ 2 + m.ν ^ 2) : ℝ) : ℂ))⁻¹]) (atomF ++ [F_flni])
    (List.rel_append hA (.cons ⟨m.kt_flni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.atom 0) (.atom 2)))
    (by
      simp only [Loaded.fieldLeft, HopfThree.hopfFieldLeft, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.fieldLeft 2 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_fl2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.fieldLeft 2 : ℝ) : ℂ)) * ((F_fl2.c : ℂ) * (pv m.lv (denP FS F_fl2.ns) : ℂ)) =
      (pv m.lv F_fl2.r : ℂ) + (pv m.lv F_fl2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [(((m.ω₀ * (-m.D0 / (2 * m.H)) * ((-m.D0 / (2 * m.H) + -1 / (m.K3 *
      m.Td0)) ^ 2 + m.ν ^ 2) : ℝ) : ℂ))⁻¹]) (atomF ++ [F_flni])
    (List.rel_append hA (.cons ⟨m.kt_flni hF hA, by decide⟩ .nil))
    (.mul (.atom 18) (.mul (.atom 0) (.atom 3)))
    (by
      simp only [Loaded.fieldLeft, HopfThree.hopfFieldLeft, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `(-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) +
    ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ))))` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_dz (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 *
        m.Td0) : ℝ) : ℂ))))) * ((F_dz.c : ℂ) * (pv m.lv (denP FS F_dz.ns) : ℂ)) =
      (pv m.lv F_dz.r : ℂ) + (pv m.lv F_dz.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.mul (.mul (.mul (.int (-3)) (.atom 6)) (.atom 6)) (.sub (.mul (.int 2) (.mulI (.atom 6)))
      (.add (.atom 2) (.atom 5))))
    (by
      simp only [Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval, List.getD_cons_succ,
        List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ)
    + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))⁻¹` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_dzi (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) : ℝ) : ℂ) + ((-1 / (m.K3 *
        m.Td0) : ℝ) : ℂ)))))⁻¹) * ((F_dzi.c : ℂ) * (pv m.lv (denP FS F_dzi.ns) : ℂ)) =
      (pv m.lv F_dzi.r : ℂ) + (pv m.lv F_dzi.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 9) (ms := [4, 0, 0, 0, 0, 0, 0, 0, 1]) (m.kt_dz hF hA) (by
      decide +kernel)

/-- The closed form of `m.z 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_z0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.z 0) * ((F_z0.c : ℂ) * (pv m.lv (denP FS F_z0.ns) : ℂ)) =
      (pv m.lv F_z0.r : ℂ) + (pv m.lv F_z0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) :
      ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))⁻¹]) (atomF ++ [F_dzi])
    (List.rel_append hA (.cons ⟨m.kt_dzi hF hA, by decide⟩ .nil))
    (.mul (.mul (.atom 8) (.atom 18)) (.mul (.atom 0) (.atom 3)))
    (by
      simp only [Loaded.z, HopfThree.hopfForced, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.z 1` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_z1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.z 1) * ((F_z1.c : ℂ) * (pv m.lv (denP FS F_z1.ns) : ℂ)) =
      (pv m.lv F_z1.r : ℂ) + (pv m.lv F_z1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) :
      ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))⁻¹]) (atomF ++ [F_dzi])
    (List.rel_append hA (.cons ⟨m.kt_dzi hF hA, by decide⟩ .nil))
    (.mul (.mul (.atom 8) (.atom 18)) (.mul (.mul (.int 2) (.mulI (.atom 6))) (.atom 3)))
    (by
      simp only [Loaded.z, HopfThree.hopfForced, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.z 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_z2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.z 2) * ((F_z2.c : ℂ) * (pv m.lv (denP FS F_z2.ns) : ℂ)) =
      (pv m.lv F_z2.r : ℂ) + (pv m.lv F_z2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((-3 * (m.ν : ℂ) ^ 2 * (2 * (m.ν : ℂ) * I - (((-m.D0 / (2 * m.H) :
      ℝ) : ℂ) + ((-1 / (m.K3 * m.Td0) : ℝ) : ℂ)))))⁻¹]) (atomF ++ [F_dzi])
    (List.rel_append hA (.cons ⟨m.kt_dzi hF hA, by decide⟩ .nil))
    (.mul (.mul (.atom 8) (.atom 18)) (.sub (.mul (.mul (.int 2) (.mulI (.atom 6))) (.sub (.mul
      (.int 2) (.mulI (.atom 6))) (.atom 2))) (.mul (.atom 0) (.atom 1))))
    (by
      simp only [Loaded.z, HopfThree.hopfForced, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hc0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) 0)) * ((F_hc0.c : ℂ) * (pv m.lv (denP FS F_hc0.ns) : ℂ)) =
      (pv m.lv F_hc0.r : ℂ) + (pv m.lv F_hc0.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.sub (.sub (.mul (.mul (.int 0) (.sub (.int 0) (.atom 2))) (.sub (.int 0) (.atom 5))) (.mul
      (.mul (.atom 0) (.atom 1)) (.sub (.int 0) (.atom 5)))) (.mul (.mul (.atom 0) (.atom 3))
      (.atom 4)))
    (by
      simp only [HopfThree.hopfChar, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hci0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹) * ((F_hci0.c : ℂ) * (pv m.lv (denP FS F_hci0.ns) : ℂ)) =
      (pv m.lv F_hci0.r : ℂ) + (pv m.lv F_hci0.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 1) (ms := [4, 2]) (m.kt_hc0 hF hA) (by decide +kernel)

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I))` over the point
    `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hc1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I))) * ((F_hc1.c : ℂ) * (pv m.lv (denP
        FS F_hc1.ns) : ℂ)) =
      (pv m.lv F_hc1.r : ℂ) + (pv m.lv F_hc1.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.sub (.sub (.mul (.mul (.mul (.int 2) (.mulI (.atom 6))) (.sub (.mul (.int 2) (.mulI (.atom
      6))) (.atom 2))) (.sub (.mul (.int 2) (.mulI (.atom 6))) (.atom 5))) (.mul (.mul (.atom 0)
      (.atom 1)) (.sub (.mul (.int 2) (.mulI (.atom 6))) (.atom 5)))) (.mul (.mul (.atom 0) (.atom
      3)) (.atom 4)))
    (by
      simp only [HopfThree.hopfChar, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹` over the point
    `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hci1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹) * ((F_hci1.c : ℂ) * (pv m.lv
        (denP FS F_hci1.ns) : ℂ)) =
      (pv m.lv F_hci1.r : ℂ) + (pv m.lv F_hci1.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 9) (ms := [4, 0, 0, 0, 0, 0, 0, 0, 1]) (m.kt_hc1 hF hA) (by
      decide +kernel)

/-- The closed form of `(HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I))` over the
    point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hc2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    ((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I))) * ((F_hc2.c : ℂ) * (pv m.lv
        (denP FS F_hc2.ns) : ℂ)) =
      (pv m.lv F_hc2.r : ℂ) + (pv m.lv F_hc2.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.sub (.sub (.mul (.mul (.mul (.int 4) (.mulI (.atom 6))) (.sub (.mul (.int 4) (.mulI (.atom
      6))) (.atom 2))) (.sub (.mul (.int 4) (.mulI (.atom 6))) (.atom 5))) (.mul (.mul (.atom 0)
      (.atom 1)) (.sub (.mul (.int 4) (.mulI (.atom 6))) (.atom 5)))) (.mul (.mul (.atom 0) (.atom
      3)) (.atom 4)))
    (by
      simp only [HopfThree.hopfChar, Loaded.ktAtoms, List.cons_append, List.nil_append, CE.eval,
        List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 /
    (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I)))⁻¹` over the
    point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hci2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H)) (-m.K2 / (2 * m.H)) (-m.K4 /
        m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) * I)))⁻¹) * ((F_hci2.c : ℂ) * (pv
        m.lv (denP FS F_hci2.ns) : ℂ)) =
      (pv m.lv F_hci2.r : ℂ) + (pv m.lv F_hci2.j : ℂ) * I :=
  step_inv FS m.lv hF (κ := 225) (ms := [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) (m.kt_hc2 hF hA) (by
      decide +kernel)

/-- The closed form of `((m.hZero m.z 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hz0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.hZero m.z 0 : ℝ) : ℂ)) * ((F_hz0.c : ℂ) * (pv m.lv (denP FS F_hz0.ns) : ℂ)) =
      (pv m.lv F_hz0.r : ℂ) + (pv m.lv F_hz0.j : ℂ) * I :=
  step FS m.lv hF m.ktAtoms atomF
    hA
    (.int 0)
    (by
      simp only [Loaded.hZero, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.hZero m.z 1 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hz1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.hZero m.z 1 : ℝ) : ℂ)) * ((F_hz1.c : ℂ) * (pv m.lv (denP FS F_hz1.ns) : ℂ)) =
      (pv m.lv F_hz1.r : ℂ) + (pv m.lv F_hz1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.z 0, m.z 2]) (atomF ++ [F_z0, F_z2])
    (List.rel_append hA (.cons ⟨m.kt_z0 hF hA, by decide⟩ (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil)))
    (.neg (.divS 3 (.add (.mul (.atom 10) (.add (.mul (.re (.atom 18)) (.re (.atom 18))) (.mul (.im
      (.atom 18)) (.im (.atom 18))))) (.mul (.mul (.int 2) (.atom 11)) (.add (.mul (.re (.atom 18))
      (.re (.atom 19))) (.mul (.im (.atom 18)) (.im (.atom 19))))))))
    (by
      simp only [Loaded.hZero, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.hZero m.z 2 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_hz2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.hZero m.z 2 : ℝ) : ℂ)) * ((F_hz2.c : ℂ) * (pv m.lv (denP FS F_hz2.ns) : ℂ)) =
      (pv m.lv F_hz2.r : ℂ) + (pv m.lv F_hz2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.z 0]) (atomF ++ [F_z0])
    (List.rel_append hA (.cons ⟨m.kt_z0 hF hA, by decide⟩ .nil))
    (.neg (.divS 3 (.mul (.atom 12) (.add (.mul (.re (.atom 18)) (.re (.atom 18))) (.mul (.im
      (.atom 18)) (.im (.atom 18)))))))
    (by
      simp only [Loaded.hZero, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.w0 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w0_0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.w0 0 : ℝ) : ℂ)) * ((F_w0_0.c : ℂ) * (pv m.lv (denP FS F_w0_0.ns) : ℂ)) =
      (pv m.lv F_w0_0.r : ℂ) + (pv m.lv F_w0_0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹, ((m.hZero m.z 0 : ℝ) : ℂ),
      ((m.hZero m.z 1 : ℝ) : ℂ), ((m.hZero m.z 2 : ℝ) : ℂ)]) (atomF ++ [F_hci0, F_hz0, F_hz1,
      F_hz2])
    (List.rel_append hA (.cons ⟨m.kt_hci0 hF hA, by decide⟩ (.cons ⟨m.kt_hz0 hF hA, by decide⟩
      (.cons ⟨m.kt_hz1 hF hA, by decide⟩ (.cons ⟨m.kt_hz2 hF hA, by decide⟩ .nil)))))
    (.re (.mul (.atom 18) (.add (.add (.mul (.mul (.sub (.int 0) (.atom 2)) (.sub (.int 0) (.atom
      5))) (.atom 19)) (.mul (.mul (.atom 0) (.sub (.int 0) (.atom 5))) (.atom 20))) (.mul (.mul
      (.atom 0) (.atom 3)) (.atom 21)))))
    (by
      simp only [Loaded.w0, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.w0 1 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w0_1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.w0 1 : ℝ) : ℂ)) * ((F_w0_1.c : ℂ) * (pv m.lv (denP FS F_w0_1.ns) : ℂ)) =
      (pv m.lv F_w0_1.r : ℂ) + (pv m.lv F_w0_1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹, ((m.hZero m.z 0 : ℝ) : ℂ),
      ((m.hZero m.z 1 : ℝ) : ℂ), ((m.hZero m.z 2 : ℝ) : ℂ)]) (atomF ++ [F_hci0, F_hz0, F_hz1,
      F_hz2])
    (List.rel_append hA (.cons ⟨m.kt_hci0 hF hA, by decide⟩ (.cons ⟨m.kt_hz0 hF hA, by decide⟩
      (.cons ⟨m.kt_hz1 hF hA, by decide⟩ (.cons ⟨m.kt_hz2 hF hA, by decide⟩ .nil)))))
    (.re (.mul (.atom 18) (.add (.add (.mul (.add (.mul (.atom 1) (.sub (.int 0) (.atom 5))) (.mul
      (.atom 3) (.atom 4))) (.atom 19)) (.mul (.mul (.int 0) (.sub (.int 0) (.atom 5))) (.atom
      20))) (.mul (.mul (.int 0) (.atom 3)) (.atom 21)))))
    (by
      simp only [Loaded.w0, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.w0 2 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w0_2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.w0 2 : ℝ) : ℂ)) * ((F_w0_2.c : ℂ) * (pv m.lv (denP FS F_w0_2.ns) : ℂ)) =
      (pv m.lv F_w0_2.r : ℂ) + (pv m.lv F_w0_2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) 0))⁻¹, ((m.hZero m.z 0 : ℝ) : ℂ),
      ((m.hZero m.z 1 : ℝ) : ℂ), ((m.hZero m.z 2 : ℝ) : ℂ)]) (atomF ++ [F_hci0, F_hz0, F_hz1,
      F_hz2])
    (List.rel_append hA (.cons ⟨m.kt_hci0 hF hA, by decide⟩ (.cons ⟨m.kt_hz0 hF hA, by decide⟩
      (.cons ⟨m.kt_hz1 hF hA, by decide⟩ (.cons ⟨m.kt_hz2 hF hA, by decide⟩ .nil)))))
    (.re (.mul (.atom 18) (.add (.add (.mul (.mul (.atom 4) (.sub (.int 0) (.atom 2))) (.atom 19))
      (.mul (.mul (.atom 0) (.atom 4)) (.atom 20))) (.mul (.sub (.mul (.int 0) (.sub (.int 0)
      (.atom 2))) (.mul (.atom 0) (.atom 1))) (.atom 21)))))
    (by
      simp only [Loaded.w0, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w1 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w1_0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w1 0) * ((F_w1_0.c : ℂ) * (pv m.lv (denP FS F_w1_0.ns) : ℂ)) =
      (pv m.lv F_w1_0.r : ℂ) + (pv m.lv F_w1_0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹, m.z
      1]) (atomF ++ [F_hci1, F_z1])
    (List.rel_append hA (.cons ⟨m.kt_hci1 hF hA, by decide⟩ (.cons ⟨m.kt_z1 hF hA, by decide⟩
      .nil)))
    (.mul (.atom 18) (.add (.add (.mul (.mul (.sub (.mul (.int 2) (.mulI (.atom 6))) (.atom 2))
      (.sub (.mul (.int 2) (.mulI (.atom 6))) (.atom 5))) (.int 0)) (.mul (.mul (.atom 0) (.sub
      (.mul (.int 2) (.mulI (.atom 6))) (.atom 5))) (.mul (.neg (.atom 9)) (.atom 19)))) (.mul
      (.mul (.atom 0) (.atom 3)) (.int 0))))
    (by
      simp only [Loaded.w1, Loaded.shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.map_apply, Complex.coe_algebraMap, Loaded.res, HopfThree.hopfRes, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w1 1` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w1_1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w1 1) * ((F_w1_1.c : ℂ) * (pv m.lv (denP FS F_w1_1.ns) : ℂ)) =
      (pv m.lv F_w1_1.r : ℂ) + (pv m.lv F_w1_1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹, m.z
      1]) (atomF ++ [F_hci1, F_z1])
    (List.rel_append hA (.cons ⟨m.kt_hci1 hF hA, by decide⟩ (.cons ⟨m.kt_z1 hF hA, by decide⟩
      .nil)))
    (.mul (.atom 18) (.add (.add (.mul (.add (.mul (.atom 1) (.sub (.mul (.int 2) (.mulI (.atom
      6))) (.atom 5))) (.mul (.atom 3) (.atom 4))) (.int 0)) (.mul (.mul (.mul (.int 2) (.mulI
      (.atom 6))) (.sub (.mul (.int 2) (.mulI (.atom 6))) (.atom 5))) (.mul (.neg (.atom 9)) (.atom
      19)))) (.mul (.mul (.mul (.int 2) (.mulI (.atom 6))) (.atom 3)) (.int 0))))
    (by
      simp only [Loaded.w1, Loaded.shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.map_apply, Complex.coe_algebraMap, Loaded.res, HopfThree.hopfRes, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w1 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w1_2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w1 2) * ((F_w1_2.c : ℂ) * (pv m.lv (denP FS F_w1_2.ns) : ℂ)) =
      (pv m.lv F_w1_2.r : ℂ) + (pv m.lv F_w1_2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * m.ν : ℝ) : ℂ) * I)))⁻¹, m.z
      1]) (atomF ++ [F_hci1, F_z1])
    (List.rel_append hA (.cons ⟨m.kt_hci1 hF hA, by decide⟩ (.cons ⟨m.kt_z1 hF hA, by decide⟩
      .nil)))
    (.mul (.atom 18) (.add (.add (.mul (.mul (.atom 4) (.sub (.mul (.int 2) (.mulI (.atom 6)))
      (.atom 2))) (.int 0)) (.mul (.mul (.atom 0) (.atom 4)) (.mul (.neg (.atom 9)) (.atom 19))))
      (.mul (.sub (.mul (.mul (.int 2) (.mulI (.atom 6))) (.sub (.mul (.int 2) (.mulI (.atom 6)))
      (.atom 2))) (.mul (.atom 0) (.atom 1))) (.int 0))))
    (by
      simp only [Loaded.w1, Loaded.shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.map_apply, Complex.coe_algebraMap, Loaded.res, HopfThree.hopfRes, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w2 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w2_0 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w2 0) * ((F_w2_0.c : ℂ) * (pv m.lv (denP FS F_w2_0.ns) : ℂ)) =
      (pv m.lv F_w2_0.r : ℂ) + (pv m.lv F_w2_0.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) *
      I)))⁻¹, m.z 0, m.z 2]) (atomF ++ [F_hci2, F_z0, F_z2])
    (List.rel_append hA (.cons ⟨m.kt_hci2 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil))))
    (.mul (.atom 18) (.add (.add (.mul (.mul (.sub (.mul (.int 4) (.mulI (.atom 6))) (.atom 2))
      (.sub (.mul (.int 4) (.mulI (.atom 6))) (.atom 5))) (.int 0)) (.mul (.mul (.atom 0) (.sub
      (.mul (.int 4) (.mulI (.atom 6))) (.atom 5))) (.neg (.divS 3 (.add (.mul (.mul (.atom 10)
      (.atom 19)) (.atom 19)) (.mul (.mul (.mul (.int 2) (.atom 11)) (.atom 19)) (.atom 20)))))))
      (.mul (.mul (.atom 0) (.atom 3)) (.neg (.divS 3 (.mul (.mul (.atom 12) (.atom 19)) (.atom
      19)))))))
    (by
      simp only [Loaded.w2, Loaded.hTwo, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w2 1` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w2_1 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w2 1) * ((F_w2_1.c : ℂ) * (pv m.lv (denP FS F_w2_1.ns) : ℂ)) =
      (pv m.lv F_w2_1.r : ℂ) + (pv m.lv F_w2_1.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) *
      I)))⁻¹, m.z 0, m.z 2]) (atomF ++ [F_hci2, F_z0, F_z2])
    (List.rel_append hA (.cons ⟨m.kt_hci2 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil))))
    (.mul (.atom 18) (.add (.add (.mul (.add (.mul (.atom 1) (.sub (.mul (.int 4) (.mulI (.atom
      6))) (.atom 5))) (.mul (.atom 3) (.atom 4))) (.int 0)) (.mul (.mul (.mul (.int 4) (.mulI
      (.atom 6))) (.sub (.mul (.int 4) (.mulI (.atom 6))) (.atom 5))) (.neg (.divS 3 (.add (.mul
      (.mul (.atom 10) (.atom 19)) (.atom 19)) (.mul (.mul (.mul (.int 2) (.atom 11)) (.atom 19))
      (.atom 20))))))) (.mul (.mul (.mul (.int 4) (.mulI (.atom 6))) (.atom 3)) (.neg (.divS 3
      (.mul (.mul (.atom 12) (.atom 19)) (.atom 19)))))))
    (by
      simp only [Loaded.w2, Loaded.hTwo, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.w2 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_w2_2 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.w2 2) * ((F_w2_2.c : ℂ) * (pv m.lv (denP FS F_w2_2.ns) : ℂ)) =
      (pv m.lv F_w2_2.r : ℂ) + (pv m.lv F_w2_2.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((HopfThree.hopfChar m.ω₀ (-m.K1 / (2 * m.H)) (-m.D0 / (2 * m.H))
      (-m.K2 / (2 * m.H)) (-m.K4 / m.Td0) (-1 / (m.K3 * m.Td0)) (((2 * (2 * m.ν) : ℝ) : ℂ) *
      I)))⁻¹, m.z 0, m.z 2]) (atomF ++ [F_hci2, F_z0, F_z2])
    (List.rel_append hA (.cons ⟨m.kt_hci2 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil))))
    (.mul (.atom 18) (.add (.add (.mul (.mul (.atom 4) (.sub (.mul (.int 4) (.mulI (.atom 6)))
      (.atom 2))) (.int 0)) (.mul (.mul (.atom 0) (.atom 4)) (.neg (.divS 3 (.add (.mul (.mul
      (.atom 10) (.atom 19)) (.atom 19)) (.mul (.mul (.mul (.int 2) (.atom 11)) (.atom 19)) (.atom
      20))))))) (.mul (.sub (.mul (.mul (.int 4) (.mulI (.atom 6))) (.sub (.mul (.int 4) (.mulI
      (.atom 6))) (.atom 2))) (.mul (.atom 0) (.atom 1))) (.neg (.divS 3 (.mul (.mul (.atom 12)
      (.atom 19)) (.atom 19)))))))
    (by
      simp only [Loaded.w2, Loaded.hTwo, Loaded.res, HopfThree.hopfRes, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append, List.nil_append,
        CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.R2c 1 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2c_10 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.R2c 1 0 : ℝ) : ℂ)) * ((F_R2c_10.c : ℂ) * (pv m.lv (denP FS F_R2c_10.ns) : ℂ)) =
      (pv m.lv F_R2c_10.r : ℂ) + (pv m.lv F_R2c_10.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((m.w0 0 : ℝ) : ℂ), ((m.w0 2 : ℝ) : ℂ), m.z 0, m.z 2]) (atomF ++
      [F_w0_0, F_w0_2, F_z0, F_z2])
    (List.rel_append hA (.cons ⟨m.kt_w0_0 hF hA, by decide⟩ (.cons ⟨m.kt_w0_2 hF hA, by decide⟩
      (.cons ⟨m.kt_z0 hF hA, by decide⟩ (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil)))))
    (.sub (.neg (.add (.mul (.atom 10) (.atom 18)) (.mul (.atom 11) (.atom 19)))) (.divS 3 (.add
      (.mul (.atom 13) (.add (.mul (.re (.atom 20)) (.re (.atom 20))) (.mul (.im (.atom 20)) (.im
      (.atom 20))))) (.mul (.mul (.int 2) (.atom 14)) (.add (.mul (.re (.atom 20)) (.re (.atom
      21))) (.mul (.im (.atom 20)) (.im (.atom 21))))))))
    (by
      simp only [Loaded.R2c, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.R2c 1 2 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2c_12 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.R2c 1 2 : ℝ) : ℂ)) * ((F_R2c_12.c : ℂ) * (pv m.lv (denP FS F_R2c_12.ns) : ℂ)) =
      (pv m.lv F_R2c_12.r : ℂ) + (pv m.lv F_R2c_12.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((m.w0 0 : ℝ) : ℂ), m.z 0]) (atomF ++ [F_w0_0, F_z0])
    (List.rel_append hA (.cons ⟨m.kt_w0_0 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      .nil)))
    (.sub (.neg (.mul (.atom 11) (.atom 18))) (.divS 3 (.mul (.atom 14) (.add (.mul (.re (.atom
      19)) (.re (.atom 19))) (.mul (.im (.atom 19)) (.im (.atom 19)))))))
    (by
      simp only [Loaded.R2c, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `((m.R2c 2 0 : ℝ) : ℂ)` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2c_20 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (((m.R2c 2 0 : ℝ) : ℂ)) * ((F_R2c_20.c : ℂ) * (pv m.lv (denP FS F_R2c_20.ns) : ℂ)) =
      (pv m.lv F_R2c_20.r : ℂ) + (pv m.lv F_R2c_20.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [((m.w0 0 : ℝ) : ℂ), m.z 0]) (atomF ++ [F_w0_0, F_z0])
    (List.rel_append hA (.cons ⟨m.kt_w0_0 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      .nil)))
    (.sub (.neg (.mul (.atom 12) (.atom 18))) (.divS 3 (.mul (.atom 15) (.add (.mul (.re (.atom
      19)) (.re (.atom 19))) (.mul (.im (.atom 19)) (.im (.atom 19)))))))
    (by
      simp only [Loaded.R2c, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2f 1 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2f_10 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2f 1 0) * ((F_R2f_10.c : ℂ) * (pv m.lv (denP FS F_R2f_10.ns) : ℂ)) =
      (pv m.lv F_R2f_10.r : ℂ) + (pv m.lv F_R2f_10.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w1 0, m.w1 2]) (atomF ++ [F_w1_0, F_w1_2])
    (List.rel_append hA (.cons ⟨m.kt_w1_0 hF hA, by decide⟩ (.cons ⟨m.kt_w1_2 hF hA, by decide⟩
      .nil)))
    (.sub (.mul (.neg (.atom 10)) (.atom 18)) (.mul (.atom 11) (.atom 19)))
    (by
      simp only [Loaded.R2f, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2f 1 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2f_12 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2f 1 2) * ((F_R2f_12.c : ℂ) * (pv m.lv (denP FS F_R2f_12.ns) : ℂ)) =
      (pv m.lv F_R2f_12.r : ℂ) + (pv m.lv F_R2f_12.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w1 0]) (atomF ++ [F_w1_0])
    (List.rel_append hA (.cons ⟨m.kt_w1_0 hF hA, by decide⟩ .nil))
    (.mul (.neg (.atom 11)) (.atom 18))
    (by
      simp only [Loaded.R2f, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2f 2 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2f_20 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2f 2 0) * ((F_R2f_20.c : ℂ) * (pv m.lv (denP FS F_R2f_20.ns) : ℂ)) =
      (pv m.lv F_R2f_20.r : ℂ) + (pv m.lv F_R2f_20.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w1 0]) (atomF ++ [F_w1_0])
    (List.rel_append hA (.cons ⟨m.kt_w1_0 hF hA, by decide⟩ .nil))
    (.mul (.neg (.atom 12)) (.atom 18))
    (by
      simp only [Loaded.R2f, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2s 1 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2s_10 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2s 1 0) * ((F_R2s_10.c : ℂ) * (pv m.lv (denP FS F_R2s_10.ns) : ℂ)) =
      (pv m.lv F_R2s_10.r : ℂ) + (pv m.lv F_R2s_10.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w2 0, m.w2 2, m.z 0, m.z 2]) (atomF ++ [F_w2_0, F_w2_2, F_z0,
      F_z2])
    (List.rel_append hA (.cons ⟨m.kt_w2_0 hF hA, by decide⟩ (.cons ⟨m.kt_w2_2 hF hA, by decide⟩
      (.cons ⟨m.kt_z0 hF hA, by decide⟩ (.cons ⟨m.kt_z2 hF hA, by decide⟩ .nil)))))
    (.sub (.sub (.sub (.mul (.neg (.atom 10)) (.atom 18)) (.mul (.atom 11) (.atom 19))) (.divS 3
      (.mul (.mul (.atom 13) (.atom 20)) (.atom 20)))) (.divS 1 (.mul (.mul (.atom 14) (.atom 20))
      (.atom 21))))
    (by
      simp only [Loaded.R2s, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2s 1 2` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2s_12 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2s 1 2) * ((F_R2s_12.c : ℂ) * (pv m.lv (denP FS F_R2s_12.ns) : ℂ)) =
      (pv m.lv F_R2s_12.r : ℂ) + (pv m.lv F_R2s_12.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w2 0, m.z 0]) (atomF ++ [F_w2_0, F_z0])
    (List.rel_append hA (.cons ⟨m.kt_w2_0 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      .nil)))
    (.sub (.mul (.neg (.atom 11)) (.atom 18)) (.divS 3 (.mul (.mul (.atom 14) (.atom 19)) (.atom
      19))))
    (by
      simp only [Loaded.R2s, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

/-- The closed form of `m.R2s 2 0` over the point `lv`. -/
@[tmio M, powerlib_domain] theorem kt_R2s_20 (hF : ∀ f ∈ FS, pv m.lv f ≠ 0)
    (hA : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv m.lv (denP FS F.ns) : ℂ)) =
        (pv m.lv F.r : ℂ) + (pv m.lv F.j : ℂ) * I ∧ 0 < F.c) m.ktAtoms atomF) :
    (m.R2s 2 0) * ((F_R2s_20.c : ℂ) * (pv m.lv (denP FS F_R2s_20.ns) : ℂ)) =
      (pv m.lv F_R2s_20.r : ℂ) + (pv m.lv F_R2s_20.j : ℂ) * I :=
  step FS m.lv hF (m.ktAtoms ++ [m.w2 0, m.z 0]) (atomF ++ [F_w2_0, F_z0])
    (List.rel_append hA (.cons ⟨m.kt_w2_0 hF hA, by decide⟩ (.cons ⟨m.kt_z0 hF hA, by decide⟩
      .nil)))
    (.sub (.mul (.neg (.atom 12)) (.atom 18)) (.divS 3 (.mul (.mul (.atom 15) (.atom 19)) (.atom
      19))))
    (by
      simp only [Loaded.R2s, Matrix.cons_val, Matrix.of_apply, Loaded.ktAtoms, List.cons_append,
        List.nil_append, CE.eval, List.getD_cons_succ, List.getD_cons_zero]
      all_goals (try push_cast)
      all_goals ring)
    (by decide +kernel)

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
