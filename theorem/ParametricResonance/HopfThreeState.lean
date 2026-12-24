import theorem.ParametricResonance.BlockAveragingPhysical

/-! # The three-state Hopf core: eigen-data and forced response in closed form

The three-state core `A = [[0, w, 0], [a, b, c], [d, 0, e]]` (`hopfMat`) is the shape of the
Heffron–Phillips state matrix of a synchronous machine with field flux decay (angle, speed, flux).
Its characteristic polynomial is
`p(λ) = λ(λ − b)(λ − e) − w a(λ − e) − w c d = λ³ + αλ² + βλ + γ` with `α = −(b + e)`,
`β = b e − w a`, `γ = w(a e − c d)`. At a Hopf point `β = ν²`, `γ = αν²` it factors as
`(λ² + ν²)(λ + σ)`, `σ = −(b + e)`: the pair `±jν` and the real pole `−σ`. This file gives the
eigen-data in closed form, with no division by `c` or `d` (so the decoupled case `c d = 0` is
included):
* `r = (w(jν − e), jν(jν − e), w d)` and `u = ((jν − b)(jν − e), w(jν − e), w c)/N` with
  `N = w(jν − e)·2jν(jν + σ)` (`p'(jν) = 2jν(jν + σ)`), `A r = jν r`, `u A = jν u`, `u r = 1`;
* `r₃ = (w b, −σ b, w d)` and `u₃ = (e b, w b, w c)/(w b(σ² + ν²))`, `A r₃ = −σ r₃`,
  `u₃ A = −σ u₃`, `u₃ r₃ = 1` (for `b ≠ 0`);
* the forced response at `2jν`: `(2jνI − A) z = (0, 0, V)` for
  `z = V (w c, 2jν c, 2jν(2jν − b) − w a)/p(2jν)`, `p(2jν) = −3ν²(2jν + σ)` (`hopf_forced`);
* a perturbation of the `(1, 1)` entry acts on the pair through `u₁ r₁ = (jν − e)/(2(jν + σ))`
  (`hopf_damping`);
* the resolvent by the adjugate: `(sI − A) x = v` for `x = adj(sI − A) v / p(s)` whenever
  `p(s) = det(sI − A) ≠ 0` (`hopf_res`), and at a Hopf point `p(s) = (s² + ν²)(s + σ)`
  (`hopfChar_eq`).
With `σ > 0` the real modal coordinates follow from `BlockAveraging.modal_three` and
`BlockAveraging.stable_modal_three`.

Scope.
* Real `3 × 3` matrices of the shape `hopfMat w a b c d e` with `w ≠ 0`, `ν ≠ 0`, `b ≠ 0` at a
  Hopf point `ν² = b e − w a`, `w(a e − c d) = (b + e)·(−ν²)`; generic mathematics, no model
  family.

Source: the characteristic polynomial and eigenvectors of the Heffron–Phillips matrix
(P. Kundur, *Power System Stability and Control* (1994) §12.3; F. P. deMello, C. Concordia,
IEEE Trans. PAS-88 (1969)); `BlockAveraging.modal_three`, `BlockAveraging.stable_modal_three`.

Results.
* `hopfMat`, `hopfRight`, `hopfLeft`, `hopfFieldRight`, `hopfFieldLeft`, `hopfForced` — the core
  and its closed-form eigen-data and forced response.
* `hopf_eigen` — the eigen-equations and normalizations; `hopf_forced` — the forced response;
  `hopf_damping` — the action of the `(1, 1)` entry on the pair.
* `hopfChar`, `hopfRes`, `hopf_res`, `hopfChar_eq` — the characteristic polynomial and the
  resolvent.
* `hopf_closed`, `hopfForced_closed`, `hopfChar_closed`, `hopfRes_closed` — the eigen-data, the
  forced response, the characteristic polynomial and the resolvent in real rectangular form at
  a Hopf point with field pole `−s`.

Corrections.
None.

Family and connection conclusions.
None: generic linear algebra of three-state cores.
-/

noncomputable section
namespace powerlib.ParametricResonance.HopfThree

open Complex Matrix
open powerlib.ParametricResonance.BlockAveraging (expS physLeft physRight)
open Transform (complexSymm)

/-- The three-state core `[[0, w, 0], [a, b, c], [d, 0, e]]`. -/
def hopfMat (w a b c d e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, w, 0; a, b, c; d, 0, e]

/-- The right eigenvector of `jν`: `r = (w(jν − e), jν(jν − e), w d)`. -/
def hopfRight (w d e ν : ℝ) : Fin 3 → ℂ :=
  ![(w : ℂ) * ((ν : ℂ) * I - e), (ν : ℂ) * I * ((ν : ℂ) * I - e), (w : ℂ) * d]

/-- The left eigenvector of `jν`, normalized by `u r = 1`:
`u = ((jν − b)(jν − e), w(jν − e), w c)/(w(jν − e)·2jν(jν − b − e))`. -/
def hopfLeft (w b c e ν : ℝ) : Fin 3 → ℂ :=
  ((w : ℂ) * ((ν : ℂ) * I - e) * (2 * ((ν : ℂ) * I) * ((ν : ℂ) * I - (b + e))))⁻¹ •
    ![((ν : ℂ) * I - b) * ((ν : ℂ) * I - e), (w : ℂ) * ((ν : ℂ) * I - e), (w : ℂ) * c]

/-- The right eigenvector of the real pole `b + e`: `r₃ = (w b, (b + e) b, w d)`. -/
def hopfFieldRight (w b d e : ℝ) : Fin 3 → ℝ := ![w * b, (b + e) * b, w * d]

/-- The left eigenvector of the real pole, `u₃ = (e b, w b, w c)/(w b((b + e)² + ν²))`. -/
def hopfFieldLeft (w b c e ν : ℝ) : Fin 3 → ℝ :=
  (w * b * ((b + e) ^ 2 + ν ^ 2))⁻¹ • ![e * b, w * b, w * c]

/-- The forced response at `2jν` to the input `(0, 0, V)`:
`z = V (w c, 2jν c, 2jν(2jν − b) − w a)/(−3ν²(2jν − b − e))`. -/
def hopfForced (w a b c e ν : ℝ) (V : ℂ) : Fin 3 → ℂ :=
  (V / (-3 * (ν : ℂ) ^ 2 * (2 * (ν : ℂ) * I - (b + e)))) •
    ![(w : ℂ) * c, 2 * (ν : ℂ) * I * c,
      2 * (ν : ℂ) * I * (2 * (ν : ℂ) * I - b) - (w : ℂ) * a]

/-- `x + jy ≠ 0` for `y ≠ 0`. -/
@[tmio T, powerlib_foundation] private theorem im_ne {x y : ℝ} (hy : y ≠ 0) :
    (y : ℂ) * I - x ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hy this

/-- **The eigen-data of the Hopf core.** At `ν² = b e − w a`, `w(a e − c d) = −(b + e)ν²`
(`w, ν, b ≠ 0`): `A r = jν r`, `u A = jν u`, `u r = 1`, `A r₃ = (b + e) r₃`, `u₃ A = (b + e) u₃`,
`u₃ r₃ = 1`. -/
@[tmio T, powerlib_foundation] theorem hopf_eigen {w a b c d e ν : ℝ} (hw : w ≠ 0)
    (hν : ν ≠ 0) (hb : b ≠ 0) (h1 : ν ^ 2 = b * e - w * a)
    (h2 : w * (a * e - c * d) = -(b + e) * ν ^ 2) :
    (hopfMat w a b c d e).map (algebraMap ℝ ℂ) *ᵥ hopfRight w d e ν =
        ((ν : ℂ) * I) • hopfRight w d e ν ∧
      hopfLeft w b c e ν ᵥ* (hopfMat w a b c d e).map (algebraMap ℝ ℂ) =
        ((ν : ℂ) * I) • hopfLeft w b c e ν ∧
      hopfLeft w b c e ν ⬝ᵥ hopfRight w d e ν = 1 ∧
      hopfMat w a b c d e *ᵥ hopfFieldRight w b d e = (b + e) • hopfFieldRight w b d e ∧
      hopfFieldLeft w b c e ν ᵥ* hopfMat w a b c d e = (b + e) • hopfFieldLeft w b c e ν ∧
      hopfFieldLeft w b c e ν ⬝ᵥ hopfFieldRight w b d e = 1 := by
  have h1c : (w : ℂ) * a = b * e - (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h1; push_cast at this; linear_combination this
  have h2c : (w : ℂ) * (a * e - c * d) = -(b + e) * (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h2; push_cast at this; linear_combination this
  have h1' : w * a = b * e - ν ^ 2 := by linear_combination h1
  have hI := Complex.I_sq
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have he := im_ne (x := e) hν
  have hbe : (ν : ℂ) * I - ((b : ℂ) + e) ≠ 0 := by
    have := im_ne (x := b + e) hν; push_cast at this; exact this
  have hN : (w : ℂ) * ((ν : ℂ) * I - e) * (2 * ((ν : ℂ) * I) * ((ν : ℂ) * I - (b + e))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hwc he)
      (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hνc I_ne_zero)) hbe)
  have hN3 : w * b * ((b + e) ^ 2 + ν ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hw hb) (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [hopfMat, hopfRight, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · linear_combination (ν : ℂ) * I * h1c - h2c + (ν : ℂ) ^ 2 * (b + e - ν * I) * hI
    · ring
  · rw [hopfLeft, smul_vecMul, smul_comm]
    congr 1
    funext i
    fin_cases i <;>
      simp [hopfMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · linear_combination (ν : ℂ) * I * h1c - h2c + (ν : ℂ) ^ 2 * (b + e - ν * I) * hI
    · ring
    · ring
  · rw [hopfLeft, smul_dotProduct, smul_eq_mul, inv_mul_eq_one₀ hN]
    simp [hopfRight, dotProduct, Fin.sum_univ_three]
    linear_combination -(e * w * h1c) + w * h2c - b * (ν : ℂ) ^ 2 * w * hI
  · funext i
    fin_cases i <;>
      simp [hopfMat, hopfFieldRight, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ring
    · linear_combination (b + e) * h1' - h2
    · ring
  · rw [hopfFieldLeft, smul_vecMul, smul_comm]
    congr 1
    funext i
    fin_cases i <;>
      simp [hopfMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · linear_combination (b + e) * h1' - h2
    · ring
    · ring
  · rw [hopfFieldLeft, smul_dotProduct, smul_eq_mul, inv_mul_eq_one₀ hN3]
    simp [hopfFieldRight, dotProduct, Fin.sum_univ_three]
    linear_combination -(e * w * h1') + w * h2

/-- **The forced response of the Hopf core at `2jν`.** At `ν² = b e − w a`,
`w(a e − c d) = −(b + e)ν²` (`ν ≠ 0`), `(2jνI − A) z = (0, 0, V)` for `z = hopfForced`. -/
@[tmio T, powerlib_foundation] theorem hopf_forced {w a b c d e ν : ℝ} (hν : ν ≠ 0)
    (h1 : ν ^ 2 = b * e - w * a) (h2 : w * (a * e - c * d) = -(b + e) * ν ^ 2) (V : ℂ) :
    (((2 * ν : ℝ) : ℂ) * I) • hopfForced w a b c e ν V -
        (hopfMat w a b c d e).map (algebraMap ℝ ℂ) *ᵥ hopfForced w a b c e ν V = ![0, 0, V] := by
  have h1c : (w : ℂ) * a = b * e - (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h1; push_cast at this; linear_combination this
  have h2c : (w : ℂ) * (a * e - c * d) = -(b + e) * (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h2; push_cast at this; linear_combination this
  have hI := Complex.I_sq
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hbe : 2 * (ν : ℂ) * I - ((b : ℂ) + e) ≠ 0 := by
    have := im_ne (x := b + e) (mul_ne_zero two_ne_zero hν); push_cast at this
    convert this using 2
  have hp : -3 * (ν : ℂ) ^ 2 * (2 * (ν : ℂ) * I - (b + e)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hνc)) hbe
  have key : (((2 * ν : ℝ) : ℂ) * I) • ![(w : ℂ) * c, 2 * (ν : ℂ) * I * c,
        2 * (ν : ℂ) * I * (2 * (ν : ℂ) * I - b) - (w : ℂ) * a] -
      (hopfMat w a b c d e).map (algebraMap ℝ ℂ) *ᵥ ![(w : ℂ) * c, 2 * (ν : ℂ) * I * c,
        2 * (ν : ℂ) * I * (2 * (ν : ℂ) * I - b) - (w : ℂ) * a] =
      ![0, 0, -3 * (ν : ℂ) ^ 2 * (2 * (ν : ℂ) * I - (b + e))] := by
    funext i
    fin_cases i <;>
      simp [hopfMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    all_goals first | ring1 | linear_combination -(2 * (ν : ℂ) * I) * h1c + h2c -
        4 * (ν : ℂ) ^ 2 * (b + e - 2 * ν * I) * hI
  rw [hopfForced, smul_comm, Matrix.mulVec_smul, ← smul_sub, key]
  funext i
  have hbe' : (ν : ℂ) * 2 * I - ((b : ℂ) + e) ≠ 0 := by convert hbe using 2; ring
  fin_cases i <;> simp
  field_simp

/-- **A perturbation of the `(1, 1)` entry acts on the pair through**
`u₁ r₁ = (jν − e)/(2(jν − b − e))` (`w ≠ 0`, `ν ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem hopf_damping {w b c d e ν : ℝ} (hw : w ≠ 0)
    (hν : ν ≠ 0) :
    hopfLeft w b c e ν 1 * hopfRight w d e ν 1 =
      ((ν : ℂ) * I - e) / (2 * ((ν : ℂ) * I - (b + e))) := by
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have he := im_ne (x := e) hν
  have hbe : (ν : ℂ) * I - ((b : ℂ) + e) ≠ 0 := by
    have := im_ne (x := b + e) hν; push_cast at this; exact this
  simp [hopfLeft, hopfRight]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The characteristic polynomial `p(s) = det(sI − A) = s(s − b)(s − e) − w a(s − e) − w c d`. -/
def hopfChar (w a b c d e : ℝ) (s : ℂ) : ℂ :=
  s * (s - b) * (s - e) - (w : ℂ) * a * (s - e) - (w : ℂ) * c * d

/-- The resolvent `(sI − A)⁻¹ v = adj(sI − A) v / p(s)` of the Hopf core. -/
def hopfRes (w a b c d e : ℝ) (s : ℂ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (hopfChar w a b c d e s)⁻¹ •
    ![(s - b) * (s - e) * v 0 + (w : ℂ) * (s - e) * v 1 + (w : ℂ) * c * v 2,
      ((a : ℂ) * (s - e) + (c : ℂ) * d) * v 0 + s * (s - e) * v 1 + s * c * v 2,
      (d : ℂ) * (s - b) * v 0 + (w : ℂ) * d * v 1 + (s * (s - b) - (w : ℂ) * a) * v 2]

/-- **The resolvent of the Hopf core**: `(sI − A) hopfRes s v = v` whenever `p(s) ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem hopf_res {w a b c d e : ℝ} {s : ℂ}
    (hp : hopfChar w a b c d e s ≠ 0) (v : Fin 3 → ℂ) :
    s • hopfRes w a b c d e s v - (hopfMat w a b c d e).map (algebraMap ℝ ℂ) *ᵥ
      hopfRes w a b c d e s v = v := by
  set X : Fin 3 → ℂ :=
    ![(s - b) * (s - e) * v 0 + (w : ℂ) * (s - e) * v 1 + (w : ℂ) * c * v 2,
      ((a : ℂ) * (s - e) + (c : ℂ) * d) * v 0 + s * (s - e) * v 1 + s * c * v 2,
      (d : ℂ) * (s - b) * v 0 + (w : ℂ) * d * v 1 + (s * (s - b) - (w : ℂ) * a) * v 2] with hX
  have key : s • X - (hopfMat w a b c d e).map (algebraMap ℝ ℂ) *ᵥ X =
      hopfChar w a b c d e s • v := by
    funext i
    fin_cases i <;>
      simp [hX, hopfMat, hopfChar, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hopfRes, Matrix.mulVec_smul, smul_comm, ← smul_sub, key, smul_smul, inv_mul_cancel₀ hp,
    one_smul]

/-- **At a Hopf point the characteristic polynomial factors**: with `ν² = b e − w a`,
`w(a e − c d) = −(b + e)ν²`, `p(s) = (s² + ν²)(s − (b + e))`. -/
@[tmio T, powerlib_foundation] theorem hopfChar_eq {w a b c d e ν : ℝ}
    (h1 : ν ^ 2 = b * e - w * a) (h2 : w * (a * e - c * d) = -(b + e) * ν ^ 2) (s : ℂ) :
    hopfChar w a b c d e s = (s ^ 2 + (ν : ℂ) ^ 2) * (s - (b + e)) := by
  have h1c : (w : ℂ) * a = b * e - (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h1; push_cast at this; linear_combination this
  have h2c : (w : ℂ) * (a * e - c * d) = -(b + e) * (ν : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h2; push_cast at this; linear_combination this
  rw [hopfChar]
  linear_combination (-(s : ℂ)) * h1c + h2c

/-- **The characteristic polynomial at a Hopf point with field pole `−s`**: with
`w a = (−s − e)e − ν²`, `w c d = −(e + s)(e² + ν²)` (`b = −s − e`),
`p(S) = (S² + ν²)(S + s)`. -/
@[tmio T, powerlib_foundation] theorem hopfChar_closed {w a c d e s ν : ℝ}
    (ha : w * a = (-s - e) * e - ν ^ 2) (hd : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (S : ℂ) :
    hopfChar w a (-s - e) c d e S = (S ^ 2 + (ν : ℂ) ^ 2) * (S + s) := by
  have h1 : ν ^ 2 = (-s - e) * e - w * a := by linarith
  have h2 : w * (a * e - c * d) = -((-s - e) + e) * ν ^ 2 := by linear_combination e * ha - hd
  rw [hopfChar_eq h1 h2]; push_cast; ring

/-- **The forced response of the Hopf core in real rectangular form.** For
`w a = (−s − e)e − ν²` (`b = −s − e`) and `ν ≠ 0`, `hopfForced` (input `V`) has the real and
imaginary parts below, with `a` eliminated (no condition on `c`, `d`). -/
@[tmio T, powerlib_foundation] theorem hopfForced_closed {w a c e s ν : ℝ} (hν : ν ≠ 0)
    (ha : w * a = (-s - e) * e - ν ^ 2) (V : ℝ) :
    hopfForced w a (-s - e) c e ν (V : ℂ) = ![((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-4*V*c/(3*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((-2*V*c*s/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I] := by
  have h4 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have hwa : (w : ℂ) * a = (((-s - e) * e - ν ^ 2 : ℝ) : ℂ) := by rw [← ha]; push_cast; ring
  simp only [hopfForced, hwa]
  funext k; fin_cases k <;> apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq, pow_two] <;> field_simp <;> ring

/-- **The Hopf-core eigen-data in real rectangular form.** At a Hopf point written as
`w a = (−s − e)e − ν²`, `w c d = −(e + s)(e² + ν²)` (`b = −s − e`, field pole `−s`,
`e + s ≠ 0`, `ν ≠ 0`), `c ≠ 0` and the vectors `hopfRight`, `hopfLeft`, `hopfFieldRight`,
`hopfFieldLeft` and the forced response `hopfForced` (input `V`, `hopfForced_closed`) have the
real and imaginary parts below, with `d` and `a` eliminated. -/
@[tmio T, powerlib_foundation] theorem hopf_closed {w a c d e s ν : ℝ} (hw : w ≠ 0)
    (hν : ν ≠ 0) (hes : e + s ≠ 0) (ha : w * a = (-s - e) * e - ν ^ 2)
    (hd : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (V : ℝ) :
    c ≠ 0 ∧
    hopfRight w d e ν = ![((-e*w : ℝ) : ℂ) + ((ν*w : ℝ) : ℂ) * I, ((-ν^2 : ℝ) : ℂ) + ((-e*ν : ℝ) :
      ℂ) * I, ((-(e + s)*(e^2 + ν^2)/c : ℝ) : ℂ)] ∧
    hopfLeft w (-s - e) c e ν = ![((-e/(2*w*(ν^2 + s^2)) : ℝ) : ℂ) + ((-(e*s + ν^2 +
      s^2)/(2*ν*w*(ν^2 + s^2)) : ℝ) : ℂ) * I, ((-1/(2*(ν^2 + s^2)) : ℝ) : ℂ) + ((-s/(2*ν*(ν^2 +
      s^2)) : ℝ) : ℂ) * I, ((-c*(-e + s)/(2*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) + ((c*(e*s +
      ν^2)/(2*ν*(e^2 + ν^2)*(ν^2 + s^2)) : ℝ) : ℂ) * I] ∧
    hopfFieldRight w (-s - e) d e = ![-w*(e + s), s*(e + s), -(e + s)*(e^2 + ν^2)/c] ∧
    hopfFieldLeft w (-s - e) c e ν = ![e/(w*(ν^2 + s^2)), 1/(ν^2 + s^2), -c/((e + s)*(ν^2 + s^2))] ∧
    hopfForced w a (-s - e) c e ν (V : ℂ) = ![((-V*c*s*w/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((2*V*c*w/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-4*V*c/(3*(4*ν^2 + s^2)) : ℝ) : ℂ) +
      ((-2*V*c*s/(3*ν*(4*ν^2 + s^2)) : ℝ) : ℂ) * I, ((-V*(e^2*s + 4*e*ν^2 + e*s^2 +
      ν^2*s)/(3*ν^2*(4*ν^2 + s^2)) : ℝ) : ℂ) + ((-2*V*(-e^2 + 3*ν^2 + s^2)/(3*ν*(4*ν^2 + s^2)) : ℝ)
      : ℂ) * I] := by
  have hν0 : ν ≠ 0 := hν
  have hF := hopfForced_closed (c := c) hν ha V
  have he2 : e ^ 2 + ν ^ 2 ≠ 0 := by positivity
  have hc : c ≠ 0 := by
    rintro rfl
    have : -(e + s) * (e ^ 2 + ν ^ 2) = 0 := by rw [← hd]; ring
    exact mul_ne_zero (neg_ne_zero.2 hes) he2 this
  have hd' : d = -(e + s) * (e ^ 2 + ν ^ 2) / (w * c) := by field_simp; linarith
  have ha' : a = ((-s - e) * e - ν ^ 2) / w := by field_simp; linarith
  subst hd' ha'
  have hn : ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have h4 : 4 * ν ^ 2 + s ^ 2 ≠ 0 := by positivity
  have hes' : -e - s ≠ 0 := by intro h; apply hes; linarith
  refine ⟨hc, ?_, ?_, ?_, ?_, hF⟩
  · funext k; fin_cases k
    · apply Complex.ext
      · simp [hopfRight]; ring
      · simp [hopfRight]; ring
    · apply Complex.ext
      · simp [hopfRight, pow_two]
      · simp [hopfRight, pow_two]; ring
    · simp only [hopfRight, Fin.reduceFinMk, Matrix.cons_val]
      rw [← Complex.ofReal_mul]; congr 1; field_simp
  · funext k; fin_cases k <;> apply Complex.ext <;>
      simp [hopfLeft, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq, pow_two] <;> field_simp <;> ring
  · funext k; fin_cases k <;> simp [hopfFieldRight] <;> field_simp <;> ring
  · have hb : -s - e ≠ 0 := by intro h; apply hes; linarith
    funext k; fin_cases k <;> simp [hopfFieldLeft] <;> field_simp <;> ring

/-- **The resolvent of the Hopf core in real rectangular form.** At the Hopf point of
`hopf_closed` (`c ≠ 0`) and for `v` with `v₀ = 0`, the components `0` and `2` of
`hopfRes w a (−s − e) c d e S v`, with `p(S) = (S² + ν²)(S + s)` and `d`, `a` eliminated. -/
@[tmio T, powerlib_foundation] theorem hopfRes_closed {w a c d e s ν : ℝ}
    (hc : c ≠ 0) (ha : w * a = (-s - e) * e - ν ^ 2)
    (hd : w * c * d = -(e + s) * (e ^ 2 + ν ^ 2)) (S : ℂ) (v : Fin 3 → ℂ) (hv : v 0 = 0) :
    hopfRes w a (-s - e) c d e S v 0 =
        ((S ^ 2 + (ν : ℂ) ^ 2) * (S + s))⁻¹ * ((w : ℂ) * (S - e) * v 1 + (w : ℂ) * c * v 2) ∧
      hopfRes w a (-s - e) c d e S v 2 = ((S ^ 2 + (ν : ℂ) ^ 2) * (S + s))⁻¹ *
        (((-(e + s) * (e ^ 2 + ν ^ 2) / c : ℝ) : ℂ) * v 1 +
          (S * (S + s + e) - (((-s - e) * e - ν ^ 2 : ℝ) : ℂ)) * v 2) := by
  have hp := hopfChar_closed ha hd S
  have hwd : ((w * d : ℝ) : ℂ) = ((-(e + s) * (e ^ 2 + ν ^ 2) / c : ℝ) : ℂ) := by
    congr 1; field_simp; linarith
  have hwa : ((w * a : ℝ) : ℂ) = (((-s - e) * e - ν ^ 2 : ℝ) : ℂ) := by rw [ha]
  push_cast at hwd hwa
  simp only [hopfRes, hp, Pi.smul_apply, smul_eq_mul, hv]
  constructor
  · simp
  · simp only [Fin.isValue, Matrix.cons_val, mul_zero, zero_add]
    rw [hwd, hwa]; push_cast; ring

end HopfThree
end powerlib.ParametricResonance
