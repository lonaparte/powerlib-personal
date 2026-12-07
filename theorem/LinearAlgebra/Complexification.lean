import theorem.Attributes
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-! # The complexification of a real vector space, as pairs of real and imaginary parts

The eigenvectors of a real linear map at a nonreal eigenvalue, and the normal-form coefficients
built from them (Kuznetsov's formulas for the Neimark–Sacker coefficient), live in the
complexification `E_ℂ = E ⊕ i E` of the real space `E`. This module represents a vector of
`E_ℂ` as the pair `u = (Re u, Im u)` (`Cx E`), with the complex scalar multiplication
`(a + i b)(x + i y) = (a x − b y) + i (a y + b x)` (a `ℂ`-module, `Cx.instModule`), the real
vectors `Cx.ofReal e = (e, 0)`, the conjugation `star (x + i y) = x − i y` (Mathlib's `Star`,
with the instances `StarAddMonoid` and `StarModule ℂ`, so that `star_star`, `star_add`, `star_sub`
and `star_smul` apply), and the complex extensions of real maps:

* a real linear map `M : E → F` acts by `M (x + i y) = M x + i M y` (`Cx.cxLin`);
* a real functional `ℓ : E → ℂ` extends to `ℓ (x + i y) = ℓ x + i ℓ y` (`Cx.cxFun`, `ℂ`-linear;
  `ℓ` itself may take nonreal values, as `e ↦ ⟨p, e⟩` for a complex vector `p` does);
* a real bilinear map `B : E × F → G` extends to the `ℂ`-bilinear map
  `B(x + i y, x' + i y') = B(x, x') − B(y, y') + i (B(x, y') + B(y, x'))` (`Cx.cxBil`), and a real
  trilinear map to the `ℂ`-trilinear map (`Cx.cxTri`, the bilinear extension applied twice).

The extensions agree with the real maps on real vectors (`cxLin_ofReal`, `cxFun_ofReal`,
`cxBil_ofReal`, `cxTri_ofReal`) and the extensions of real-valued maps commute with the
conjugation (`cxLin_star`, `cxBil_star`, `cxTri_star`).

Scope.
* Real vector spaces (`AddCommGroup`, `Module ℝ`), linear maps of Mathlib (`→ₗ[ℝ]`); no norm or
  topology on `Cx E` is introduced (the estimates are made on the real side). Mathlib's base
  change `ℂ ⊗[ℝ] E` is not used: the pairs compute componentwise.
* Generic mathematics; no model family.

Source: the complexification of a real vector space and of real multilinear maps (e.g. Halmos,
*Finite-Dimensional Vector Spaces*, §77; Kuznetsov, *Elements of Applied Bifurcation Theory*
(3rd ed.), §3.5 and §5.4, where the multilinear terms `B`, `C` of a real map are evaluated at
complex eigenvectors).

Results.
* The space: `Cx`, `Cx.toProd`, `Cx.toProd_injective`, the instances, the component lemmas
  `zero_re`, `zero_im`, `add_re`, `add_im`, `neg_re`, `neg_im`, `sub_re`, `sub_im`, `smul_re`,
  `smul_im`.
* Real vectors and conjugation: `ofReal`, `ofReal_re`, `ofReal_im`, `ofReal_add`, `ofReal_sub`,
  `ofReal_smul`, `ofReal_injective`; the instances `StarAddMonoid (Cx E)`, `StarModule ℂ (Cx E)`
  (`star (x + i y) = x − i y`), `star_re`, `star_im`, `star_ofReal`, `add_star`,
  `smul_add_star`.
* Extensions: `cxLin`, `cxLin_re`, `cxLin_im`, `cxLin_ofReal`, `cxLin_star`; `cxFun`,
  `cxFun_apply`, `cxFun_ofReal`; `cxBil`, `cxBil_re`, `cxBil_im`, `cxBil_ofReal`, `cxBil_star`;
  `cxTri`, `cxTri_apply`, `cxTri_ofReal`, `cxTri_star`.

Corrections.
None: infrastructure.
-/

noncomputable section

namespace powerlib.LinearAlgebra

/-- **The complexification** `E ⊕ i E` of a real vector space `E`: a vector `u = Re u + i Im u` is
the pair of its real part `u.re` and its imaginary part `u.im`. -/
@[ext] structure Cx (E : Type*) where
  /-- The real part. -/
  re : E
  /-- The imaginary part. -/
  im : E

namespace Cx


section Space

variable {E : Type*} [AddCommGroup E]

instance : Zero (Cx E) := ⟨⟨0, 0⟩⟩
instance : Add (Cx E) := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg (Cx E) := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub (Cx E) := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : SMul ℕ (Cx E) := ⟨fun k u => ⟨k • u.re, k • u.im⟩⟩
instance : SMul ℤ (Cx E) := ⟨fun k u => ⟨k • u.re, k • u.im⟩⟩

/-- The pair `(Re u, Im u)`. -/
def toProd (u : Cx E) : E × E := (u.re, u.im)

omit [AddCommGroup E] in
@[tmio T, powerlib_foundation] theorem toProd_injective :
    Function.Injective (toProd : Cx E → E × E) := fun u v h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  exact Cx.ext h1 h2

instance : AddCommGroup (Cx E) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp, tmio T, powerlib_foundation] theorem zero_re : (0 : Cx E).re = 0 := rfl
@[simp, tmio T, powerlib_foundation] theorem zero_im : (0 : Cx E).im = 0 := rfl
@[simp, tmio T, powerlib_foundation] theorem add_re (u v : Cx E) : (u + v).re = u.re + v.re := rfl
@[simp, tmio T, powerlib_foundation] theorem add_im (u v : Cx E) : (u + v).im = u.im + v.im := rfl
@[simp, tmio T, powerlib_foundation] theorem neg_re (u : Cx E) : (-u).re = -u.re := rfl
@[simp, tmio T, powerlib_foundation] theorem neg_im (u : Cx E) : (-u).im = -u.im := rfl
@[simp, tmio T, powerlib_foundation] theorem sub_re (u v : Cx E) : (u - v).re = u.re - v.re := rfl
@[simp, tmio T, powerlib_foundation] theorem sub_im (u v : Cx E) : (u - v).im = u.im - v.im := rfl

/-- The real vector `e` in the complexification, `e + i 0`. -/
def ofReal (e : E) : Cx E := ⟨e, 0⟩

@[simp, tmio T, powerlib_foundation] theorem ofReal_re (e : E) : (ofReal e).re = e := rfl
@[simp, tmio T, powerlib_foundation] theorem ofReal_im (e : E) : (ofReal e).im = 0 := rfl

@[tmio T, powerlib_foundation] theorem ofReal_add (e e' : E) :
    ofReal (e + e') = ofReal e + ofReal e' := by ext <;> simp

@[tmio T, powerlib_foundation] theorem ofReal_sub (e e' : E) :
    ofReal (e - e') = ofReal e - ofReal e' := by ext <;> simp

@[tmio T, powerlib_foundation] theorem ofReal_injective :
    Function.Injective (ofReal : E → Cx E) := fun _ _ h => congrArg re h

/-- The conjugation `x + i y ↦ x − i y`. -/
instance : Star (Cx E) := ⟨fun u => ⟨u.re, -u.im⟩⟩

@[simp, tmio T, powerlib_foundation] theorem star_re (u : Cx E) : (star u).re = u.re := rfl
@[simp, tmio T, powerlib_foundation] theorem star_im (u : Cx E) : (star u).im = -u.im := rfl

/-- The conjugation is an involutive additive map (Mathlib's `star_star`, `star_add`,
`star_sub`). -/
instance : StarAddMonoid (Cx E) where
  star_involutive u := by ext <;> simp
  star_add u v := by ext <;> simp [add_comm]

@[simp, tmio T, powerlib_foundation] theorem star_ofReal (e : E) : star (ofReal e) = ofReal e := by
  ext <;> simp

variable [Module ℝ E]

/-- The complex scalar multiplication `(a + i b)(x + i y) = (a x − b y) + i (a y + b x)`. -/
instance : SMul ℂ (Cx E) := ⟨fun z u => ⟨z.re • u.re - z.im • u.im, z.re • u.im + z.im • u.re⟩⟩

@[simp, tmio T, powerlib_foundation] theorem smul_re (z : ℂ) (u : Cx E) :
    (z • u).re = z.re • u.re - z.im • u.im := rfl
@[simp, tmio T, powerlib_foundation] theorem smul_im (z : ℂ) (u : Cx E) :
    (z • u).im = z.re • u.im + z.im • u.re := rfl

/-- The complexification is a complex vector space. -/
instance instModule : Module ℂ (Cx E) where
  one_smul u := by ext <;> simp
  mul_smul z w u := by
    ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im] <;> module
  smul_zero z := by ext <;> simp
  smul_add z u v := by ext <;> simp only [smul_re, smul_im, add_re, add_im] <;> module
  add_smul z w u := by
    ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im] <;>
      module
  zero_smul u := by ext <;> simp

@[tmio T, powerlib_foundation] theorem ofReal_smul (a : ℝ) (e : E) :
    ofReal (a • e) = (a : ℂ) • ofReal e := by
  ext <;> simp only [smul_re, smul_im, ofReal_re, ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_smul, smul_zero, sub_zero, add_zero]

/-- The conjugation is conjugate-linear: `star (z u) = z̄ star u` (Mathlib's `star_smul`). -/
instance : StarModule ℂ (Cx E) where
  star_smul z u := by
    ext
    · simp [Complex.conj_re, Complex.conj_im]
    · simp only [star_im, smul_im, star_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      module

/-- `u + ū = 2 Re u` is real. -/
@[tmio T, powerlib_foundation] theorem add_star (u : Cx E) :
    u + star u = ofReal ((2 : ℝ) • u.re) := by
  ext <;> simp [two_smul]

/-- `z u + z̄ ū = 2 Re(z u)`. -/
@[tmio T, powerlib_foundation] theorem smul_add_star (z : ℂ) (u : Cx E) :
    z • u + starRingEnd ℂ z • star u = ofReal ((2 : ℝ) • (z • u).re) := by
  rw [← Complex.star_def, ← star_smul, add_star]

end Space

/-! ## Complex extensions of real maps -/

section Maps

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- The complex extension `M (x + i y) = M x + i M y` of a real linear map. -/
def cxLin (M : E →ₗ[ℝ] F) : Cx E →ₗ[ℂ] Cx F where
  toFun u := ⟨M u.re, M u.im⟩
  map_add' u v := by ext <;> simp
  map_smul' z u := by ext <;> simp

@[simp, tmio T, powerlib_foundation] theorem cxLin_re (M : E →ₗ[ℝ] F) (u : Cx E) :
    (cxLin M u).re = M u.re := rfl
@[simp, tmio T, powerlib_foundation] theorem cxLin_im (M : E →ₗ[ℝ] F) (u : Cx E) :
    (cxLin M u).im = M u.im := rfl

@[simp, tmio T, powerlib_foundation] theorem cxLin_ofReal (M : E →ₗ[ℝ] F) (e : E) :
    cxLin M (ofReal e) = ofReal (M e) := by ext <;> simp

@[tmio T, powerlib_foundation] theorem cxLin_star (M : E →ₗ[ℝ] F) (u : Cx E) :
    cxLin M (star u) = star (cxLin M u) := by ext <;> simp

/-- The complex extension `ℓ (x + i y) = ℓ x + i ℓ y` of a real functional with complex values
(`ℂ`-linear). -/
def cxFun (ℓ : E →ₗ[ℝ] ℂ) : Cx E →ₗ[ℂ] ℂ where
  toFun u := ℓ u.re + Complex.I * ℓ u.im
  map_add' u v := by simp only [add_re, add_im, map_add]; ring
  map_smul' z u := by
    simp only [smul_re, smul_im, map_sub, map_add, map_smul, Complex.real_smul,
      RingHom.id_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring_nf
    rw [Complex.I_sq]
    ring

@[tmio T, powerlib_foundation] theorem cxFun_apply (ℓ : E →ₗ[ℝ] ℂ) (u : Cx E) :
    cxFun ℓ u = ℓ u.re + Complex.I * ℓ u.im := rfl

@[simp, tmio T, powerlib_foundation] theorem cxFun_ofReal (ℓ : E →ₗ[ℝ] ℂ) (e : E) :
    cxFun ℓ (ofReal e) = ℓ e := by simp [cxFun_apply]

/-- The complex extension of a real bilinear map,
`B(x + i y, x' + i y') = B(x, x') − B(y, y') + i (B(x, y') + B(y, x'))` (`ℂ`-bilinear). -/
def cxBil (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : Cx E →ₗ[ℂ] Cx F →ₗ[ℂ] Cx G :=
  LinearMap.mk₂ ℂ (fun u v => ⟨B u.re v.re - B u.im v.im, B u.re v.im + B u.im v.re⟩)
    (fun u u' v => by ext <;> simp <;> abel)
    (fun z u v => by ext <;> simp <;> module)
    (fun u v v' => by ext <;> simp <;> abel)
    (fun z u v => by ext <;> simp <;> module)

@[simp, tmio T, powerlib_foundation] theorem cxBil_re (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (u : Cx E)
    (v : Cx F) : (cxBil B u v).re = B u.re v.re - B u.im v.im := rfl
@[simp, tmio T, powerlib_foundation] theorem cxBil_im (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (u : Cx E)
    (v : Cx F) : (cxBil B u v).im = B u.re v.im + B u.im v.re := rfl

@[simp, tmio T, powerlib_foundation] theorem cxBil_ofReal (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (e : E)
    (e' : F) : cxBil B (ofReal e) (ofReal e') = ofReal (B e e') := by ext <;> simp

@[tmio T, powerlib_foundation] theorem cxBil_star (B : E →ₗ[ℝ] F →ₗ[ℝ] G) (u : Cx E) (v : Cx F) :
    cxBil B (star u) (star v) = star (cxBil B u v) := by ext <;> simp; abel

/-- The complex extension of a real trilinear map: the bilinear extension of `(x, y) ↦ C(x, y, ·)`
followed by the bilinear extension of the evaluation (`ℂ`-trilinear). -/
def cxTri (C : E →ₗ[ℝ] F →ₗ[ℝ] G →ₗ[ℝ] H) : Cx E →ₗ[ℂ] Cx F →ₗ[ℂ] Cx G →ₗ[ℂ] Cx H :=
  LinearMap.mk₂ ℂ (fun u v => cxBil LinearMap.id (cxBil C u v))
    (fun u u' v => by rw [map_add, LinearMap.add_apply, map_add])
    (fun z u v => by rw [map_smul, LinearMap.smul_apply, map_smul])
    (fun u v v' => by rw [map_add, map_add])
    (fun z u v => by rw [map_smul, map_smul])

@[tmio T, powerlib_foundation] theorem cxTri_apply (C : E →ₗ[ℝ] F →ₗ[ℝ] G →ₗ[ℝ] H) (u : Cx E)
    (v : Cx F) (w : Cx G) : cxTri C u v w = cxBil LinearMap.id (cxBil C u v) w := rfl

@[simp, tmio T, powerlib_foundation] theorem cxTri_ofReal (C : E →ₗ[ℝ] F →ₗ[ℝ] G →ₗ[ℝ] H)
    (e : E) (e' : F) (e'' : G) :
    cxTri C (ofReal e) (ofReal e') (ofReal e'') = ofReal (C e e' e'') := by
  rw [cxTri_apply, cxBil_ofReal, cxBil_ofReal, LinearMap.id_apply]

@[tmio T, powerlib_foundation] theorem cxTri_star (C : E →ₗ[ℝ] F →ₗ[ℝ] G →ₗ[ℝ] H) (u : Cx E)
    (v : Cx F) (w : Cx G) : cxTri C (star u) (star v) (star w) = star (cxTri C u v w) := by
  rw [cxTri_apply, cxBil_star, cxBil_star, cxTri_apply]

end Maps

end Cx

end powerlib.LinearAlgebra
