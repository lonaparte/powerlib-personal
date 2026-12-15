import theorem.SpecialFunctions.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Phasor pairs and impedance pairs at a complexified angle (foundation)

The rotating phasor `a e^{jδ}` and its conjugate partner `a e^{−jδ}` as functions of a
complexified angle `δ ∈ ℂ` (independent coordinates, conjugate to each other on the real slice),
and the impedance `R + jX` with its conjugate `R − jX`: the objects shared by the series-link and
power-synchronization models of `theorem/GridTiedConverter/GFM/` (EMF factor `A e^{jδ}`, grid
voltage `V e^{−jδ}` in the converter frame, impedances `R + jX`), with their conjugation,
derivative and product laws.

Scope.
* Static complex analysis of `δ ↦ a e^{±jδ}` and of `R + jX`; nothing here describes a physical
  system and no model family is defined.

Source: elementary complex analysis (`Complex.exp`, `HasDerivAt.cexp`); used by
`theorem/GridTiedConverter/GFM/SeriesLink.lean`, `theorem/GridTiedConverter/GFM/PSCFull.lean`,
`theorem/GridTiedConverter/GFM/NetworkLag.lean`.

Results.
* `imp` (the impedance `R + jX`), `imp_ne_zero` (nonzero for `X ≠ 0`), `conj_imp`
  (`conj (R + jX) = R − jX`).
* `phasor` (`a e^{jδ}`), `phasorConj` (`a e^{−jδ}`); `conj_phasor`, `conj_phasorConj` (conjugate
  partners on the real slice); `hasDerivAt_phasor` (`d(a e^{jδ})/dδ = j a e^{jδ}`),
  `hasDerivAt_phasorConj` (`d(a e^{−jδ})/dδ = −j a e^{−jδ}`); `line_phasor`, `line_phasorConj` (the
  same along a line `δ + t z`); `phasor_mul_phasorConj` (`a e^{jδ} · a e^{−jδ} = a²`).
* `rot_mul_conj` (`e^{js} · conj e^{js} = 1`), `norm_rot` (a rotation `e^{js}` preserves the
  modulus), for real `s`.

Corrections.
None.

Family and connection conclusions.
None: static analysis.
-/

noncomputable section
namespace powerlib.SpecialFunctions
open Complex ComplexConjugate

/-! ## Impedance pair -/

/-- The impedance `R + jX`. -/
def imp (R X : ℝ) : ℂ := (R : ℂ) + (X : ℂ) * I

/-- `R + jX ≠ 0` for `X ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem imp_ne_zero {R X : ℝ} (hX : X ≠ 0) : imp R X ≠ 0 :=
  add_mul_I_ne_zero hX

/-- The conjugate impedance `conj (R + jX) = R − jX`. -/
@[tmio T, powerlib_foundation] theorem conj_imp (R X : ℝ) :
    conj (imp R X) = (R : ℂ) - (X : ℂ) * I := by
  simp [imp, map_add, map_mul, conj_ofReal, conj_I]
  ring

/-! ## Phasor pair -/

/-- The phasor `a e^{jδ}` at a complexified angle `δ`. -/
def phasor (a : ℝ) (δ : ℂ) : ℂ := a * exp (δ * I)

/-- Its conjugate partner `a e^{−jδ}` (the conjugate of `phasor a δ` for real `δ`). -/
def phasorConj (a : ℝ) (δ : ℂ) : ℂ := a * exp (-(δ * I))

/-- On the real slice the partner is the conjugate: `conj (a e^{jδ}) = a e^{−jδ}`. -/
@[tmio T, powerlib_foundation] theorem conj_phasor (a δ : ℝ) :
    conj (phasor a δ) = phasorConj a δ := by
  simp only [phasor, phasorConj, map_mul, conj_ofReal, ← Complex.exp_conj, conj_I]
  congr 2; ring

/-- On the real slice `conj (a e^{−jδ}) = a e^{jδ}`. -/
@[tmio T, powerlib_foundation] theorem conj_phasorConj (a δ : ℝ) :
    conj (phasorConj a δ) = phasor a δ := by
  rw [← conj_phasor, Complex.conj_conj]

/-- `d(a e^{jδ})/dδ = j a e^{jδ}`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_phasor (a : ℝ) (δ : ℂ) :
    HasDerivAt (phasor a) (I * phasor a δ) δ := by
  have h := (((hasDerivAt_id δ).mul_const I).cexp).const_mul (a : ℂ)
  convert h using 1
  · funext x; simp [phasor]
  · simp [phasor]; ring

/-- `d(a e^{−jδ})/dδ = −j a e^{−jδ}`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_phasorConj (a : ℝ) (δ : ℂ) :
    HasDerivAt (phasorConj a) (-I * phasorConj a δ) δ := by
  have h := (((hasDerivAt_id δ).mul_const I).neg.cexp).const_mul (a : ℂ)
  convert h using 1
  · funext x; simp [phasorConj]
  · simp [phasorConj]; ring

/-- Along a line `δ + t z`: `d(a e^{j(δ + t z)})/dt = j a e^{j(δ + t z)} z`. -/
@[tmio T, powerlib_foundation] theorem line_phasor (a : ℝ) (δ z t : ℂ) :
    HasDerivAt (fun t => phasor a (δ + t * z)) (I * phasor a (δ + t * z) * z) t := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * z) z t := by
    simpa using ((hasDerivAt_id t).mul_const z).const_add δ
  simpa [Function.comp_def] using (hasDerivAt_phasor a (δ + t * z)).comp t hL

/-- Along a line `δ + t z`: `d(a e^{−j(δ + t z)})/dt = −j a e^{−j(δ + t z)} z`. -/
@[tmio T, powerlib_foundation] theorem line_phasorConj (a : ℝ) (δ z t : ℂ) :
    HasDerivAt (fun t => phasorConj a (δ + t * z)) (-I * phasorConj a (δ + t * z) * z) t := by
  have hL : HasDerivAt (fun t : ℂ => δ + t * z) z t := by
    simpa using ((hasDerivAt_id t).mul_const z).const_add δ
  simpa [Function.comp_def] using (hasDerivAt_phasorConj a (δ + t * z)).comp t hL

/-- `a e^{jδ} · a e^{−jδ} = a²` for every complexified angle. -/
@[tmio T, powerlib_foundation] theorem phasor_mul_phasorConj (a : ℝ) (δ : ℂ) :
    phasor a δ * phasorConj a δ = (a : ℂ) ^ 2 := by
  simp only [phasor, phasorConj]
  rw [show (a : ℂ) * exp (δ * I) * (a * exp (-(δ * I))) =
    (a : ℂ) ^ 2 * (exp (δ * I) * exp (-(δ * I))) by ring, ← Complex.exp_add]
  simp

/-! ## Rotations -/

/-- `e^{js} \overline{e^{js}} = 1`. -/
@[tmio T, powerlib_foundation] theorem rot_mul_conj (s : ℝ) :
    cexp (s * I) * conj (cexp (s * I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  exact Complex.exp_zero

/-- A rotation preserves the modulus. -/
@[tmio T, powerlib_foundation] theorem norm_rot (z : ℂ) (s : ℝ) : ‖cexp (s * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end powerlib.SpecialFunctions
