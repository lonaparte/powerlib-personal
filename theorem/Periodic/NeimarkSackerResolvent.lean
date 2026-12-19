import theorem.Periodic.AndronovWittDegenerateField
import theorem.LinearAlgebra.Complexification

/-! # Kuznetsov's coefficient of a pair of critical multipliers, with the resolvents

At a fixed point `p` of a map `P` with a pair of multipliers `μ, μ̄` on the unit circle
(`|μ| = 1`, `μᵏ ≠ 1` for `k ≤ 4`) and the rest of the spectrum inside,
`theorem/Periodic/NeimarkSackerReduction.lean` decides stability by the first Lyapunov
coefficient `Re(μ̄ c₁)` of the planar map on a centre manifold, `c₁ = Map.nsCoeff μ g`, `g` the
third-order complex Taylor coefficients of a planar polynomial built from a solution `H` of a
homological equation. This module computes `H`, `g` and `c₁` explicitly from the eigenvectors and
the multilinear terms of `P` on the complexification (`theorem/LinearAlgebra/Complexification.lean`)
and proves that `c₁` is Kuznetsov's coefficient

  `c₁ = ½ ⟨p, C(q, q, q̄) + 2 B(q, (I − M)⁻¹ B(q, q̄)) + B(q̄, (μ² I − M)⁻¹ B(q, q))⟩` (`kzCoeff`)

for `M q = μ q`, `Mᵀ p = μ̄ p`, `⟨p, q⟩ = 1` (`⟨p, ·⟩ = ℓ`, a real-linear functional with complex
values, `ℓ(M e) = μ ℓ(e)`, `ℓ(q) = 1`), `B(u, v) = P₂(u, v) + P₂(v, u)` and `C` the sum of `P₃`
over the six orders of its arguments: the second and third differentials of
`P(p + e) = p + M e + P₂(e, e) + P₃(e, e, e) + O(‖e‖⁴)` (`Pⱼ` need not be symmetric).

* **The centre plane**: `V x = z q + z̄ q̄` (`kzV`, `z = cplx x`) and `W` with `cplx (W e) = ℓ(e)`
  (`kzW`) give `M V = V A`, `W M = A W`, `W V = I`, `A = Map.rotCLM μ`, and `ℓ(q̄) = 0`
  (`kz_split`).
* **The candidate**: `H(x, x) = ½ h₂₀ z² + h₁₁ z z̄ + ½ h̄₂₀ z̄²` (`kzH`) with
  `h₂₀ = r₂₀ − (g₂₀'/(μ² − μ)) q − (ḡ₀₂'/(μ² − μ̄)) q̄`, `h₁₁ = r₁₁ − 2 Re((g₁₁'/(1 − μ)) q)`
  (`kzH20`, `kzH11`; `g₂₀' = ⟨p, B(q, q)⟩`, `g₁₁' = ⟨p, B(q, q̄)⟩`, `g₀₂' = ⟨p, B(q̄, q̄)⟩`) solves
  `H(A x, A x) − M H(x, x) = Q P₂(V x, V x)`, `W H = 0`, `Q = I − V W`, when `r₁₁`, `r₂₀` solve
  the resolvent equations `(I − M) r₁₁ = B(q, q̄)`, `(μ² I − M) r₂₀ = B(q, q)` (`kz_homological`).
* **The planar coefficients**: `cplx (A x + W(P₂(γ, γ) + P₃(γ, γ, γ))) = nsJet μ g (cplx x) +
  O(‖x‖⁴)`, `γ = V x + H(x, x)`, with the explicit `g = kzG`: `g₂₀ = ⟨p, P₂(q, q)⟩`,
  `g₁₁ = ⟨p, P₂(q, q̄) + P₂(q̄, q)⟩`, `g₀₂ = ⟨p, P₂(q̄, q̄)⟩`,
  `g₂₁ = ⟨p, P₃(q, q, q̄) + P₃(q, q̄, q) + P₃(q̄, q, q) + P₂(q, h₁₁) + P₂(h₁₁, q) +
  ½ (P₂(q̄, h₂₀) + P₂(h₂₀, q̄))⟩`, and `g₃₀`, `g₁₂`, `g₀₃` likewise (`kz_jet_identity`, `kz_jet`).
* **The identity** `nsCoeff μ g = c₁` (`kz_nsCoeff`): with `|μ| = 1` the terms in `g₂₀ g₁₁`,
  `|g₁₁|²`, `|g₀₂|²` of `nsCoeff` cancel against those that the candidate contributes to `g₂₁`.
* **The verdicts**, read directly from `P₂`, `P₃`, `M`, `q`, `ℓ`: `Re(μ̄ c₁) < 0` ⇒ locally
  asymptotically stable, `> 0` ⇒ unstable, for the map (`neimarkSacker_resolvent`), for a
  periodic orbit from its Poincaré map (`orbit_of_neimarkSacker_resolvent`: the verdict on `Π`
  and orbital stability / instability), and from a field of class `C⁴` with
  `Πⱼ = PoincareMapJet.poincareJet` and the resolvents constructed
  (`orbit_of_neimarkSacker_resolvent_field`, with the return time `τ` and `Π` exposed;
  `resolvent_injective`, `exists_resolvent`).

Scope.
* Real normed spaces for the algebra; the map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)`;
  periodic orbits of `ẋ = f(x)` on `Fin n → ℝ` under the hypotheses of
  `theorem/Periodic/AndronovWittDegenerate.lean` (a global Lipschitz bound, a return time, the
  section). The expansion of order three is a **hypothesis** for the map and the Poincaré map,
  and is derived from the field (`C⁴`) in `orbit_of_neimarkSacker_resolvent_field`.
* The complexification is represented by pairs (`LinearAlgebra.Cx`). The eigenvector `q`, the
  adjoint functional `ℓ` and the spectral hypothesis (a power of the deflated map `M − V A W` of
  norm below one, resp. `Lm e = Mm e − 2 Re(μ ℓ(e) q)` Schur stable) are hypotheses. The
  resolvent vectors are any solutions of the resolvent equations; for a Schur stable `Lm` they
  exist and are unique (`resolvent_injective`, `exists_resolvent`), i.e.
  `r₁₁ = (I − M)⁻¹ B(q, q̄)` (real) and `r₂₀ = (μ² I − M)⁻¹ B(q, q)`.
* `Re(μ̄ c₁) = 0` is not decided by `c₁` (`Map.ns_coeff_zero_undecided`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the
Neimark–Sacker normal form, `c₁` in the Taylor coefficients) and §5.4 (the projection method on
the complexification: `c₁` with the resolvents `(I − A)⁻¹`, `(e^{2iθ} I − A)⁻¹`); Kuznetsov and
Meijer, SIAM J. Sci. Comput. 26 (2005) (the invariant coefficients of critical maps); the open
item of `theorem/Periodic/NeimarkSackerReduction.lean` (Scope: "Kuznetsov's formula with the
resolvents `(I − M)⁻¹`, `(μ² I − M)⁻¹` on the complexification is not stated").

Results.
* Multilinear terms: `lin₂`, `lin₂_apply`, `lin₃`, `lin₃_apply`, `lin₃_diag`.
* Kuznetsov's objects: `kzB`, `kzC`, `kzCoeff`, `kzV`, `kzW`, `kzH`, `kzH20`, `kzH11`, `kzG`;
  `cplx_re`, `cplx_im`, `cplx_injective`, `cplx_rotCLM`, `kzV_apply`, `ofReal_kzV`, `cplx_kzW`,
  `ofReal_kzH`, `ofReal_apply`, `apply_eq_cxFun`, `cxFun_cxLin`, `kzB_conj`, `kzB_conj_im`.
* The steps: `kz_split`, `kz_jet_identity`, `kz_jet`, **`kz_nsCoeff`**, `kz_homological`,
  `exists_resolvent`, `map_mulVec_cx`, `resolvent_injective`.
* **The verdicts**: `neimarkSacker_resolvent` (map), `orbit_of_neimarkSacker_resolvent`
  (Poincaré map), `orbit_of_neimarkSacker_resolvent_field` (field).

Corrections.
None: an extension (Kuznetsov's resolvent formula, which `NeimarkSackerReduction` left
unstated). The normalization of the brief is confirmed exactly: with `V x = z q + z̄ q̄` and
`⟨p, q⟩ = 1`, `nsCoeff μ g = ½ ⟨p, C(q, q, q̄) + 2 B(q, r₁₁) + B(q̄, r₂₀)⟩`, no extra factor.

Family and connection conclusions.
None: static evidence on maps and autonomous ODEs.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.NeimarkSackerResolvent

open LinearAlgebra

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Multilinear terms as linear maps -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bilinear map `(a, b) ↦ f(a, b)` of a multilinear map on `Fin 2`. -/
def lin₂ (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  ContinuousLinearMap.toLinearMap₁₂ (DegenerateFlipOrbit.bilin f)

@[simp, tmio T, powerlib_foundation] theorem lin₂_apply
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (a b : E) :
    lin₂ f a b = DegenerateFlipOrbit.bilin f a b := rfl

/-- The trilinear map `(a, b, c) ↦ f(a, b, c)` of a multilinear map on `Fin 3`. -/
def lin₃ (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun a := lin₂ (f.curryLeft a)
  map_add' a a' := by
    ext b c
    simp only [lin₂_apply, DegenerateFlipOrbit.bilin_apply, map_add, LinearMap.add_apply]
    rfl
  map_smul' t a := by
    ext b c
    simp only [lin₂_apply, DegenerateFlipOrbit.bilin_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]
    rfl

@[tmio T, powerlib_foundation] theorem lin₃_apply
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (a b c : E) :
    lin₃ f a b c = f ![a, b, c] := by
  show lin₂ (f.curryLeft a) b c = _
  rw [lin₂_apply, DegenerateFlipOrbit.bilin_apply]
  rfl

@[tmio T, powerlib_foundation] theorem lin₃_diag
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (e : E) :
    lin₃ f e e e = f (fun _ => e) := by
  rw [lin₃_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end Forms

/-! ## The centre plane, the candidate and the coefficients -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Kuznetsov's `B(u, v)`** on the complexification: the second differential
`B(u, v) = P₂(u, v) + P₂(v, u)` of a map with the quadratic term `P₂(e, e)` (`P₂ = f`, not assumed
symmetric), extended complex-bilinearly. -/
def kzB (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (u v : Cx E) : Cx E :=
  Cx.cxBil (lin₂ f) u v + Cx.cxBil (lin₂ f) v u

/-- **Kuznetsov's `C(u, v, w)`** on the complexification: the third differential, the sum of the
cubic term `P₃ = f` over the six orders of its arguments, extended complex-trilinearly. -/
def kzC (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (u v w : Cx E) : Cx E :=
  Cx.cxTri (lin₃ f) u v w + Cx.cxTri (lin₃ f) u w v + Cx.cxTri (lin₃ f) v u w +
    Cx.cxTri (lin₃ f) v w u + Cx.cxTri (lin₃ f) w u v + Cx.cxTri (lin₃ f) w v u

/-- **Kuznetsov's coefficient**
`c₁ = ½ ⟨p, C(q, q, q̄) + 2 B(q, r₁₁) + B(q̄, r₂₀)⟩` with `⟨p, ·⟩ = ℓ` (extended complex-linearly)
and the resolvent vectors `r₁₁ = (I − M)⁻¹ B(q, q̄)`, `r₂₀ = (μ² I − M)⁻¹ B(q, q)`. -/
def kzCoeff (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    (f₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (ℓ : E →L[ℝ] ℂ) (q : Cx E)
    (r₁₁ : E) (r₂₀ : Cx E) : ℂ :=
  Cx.cxFun ℓ.toLinearMap (kzC f₃ q q (star q) + (2 : ℂ) • kzB f₂ q (Cx.ofReal r₁₁) +
    kzB f₂ (star q) r₂₀) / 2

/-- The real embedding of the centre plane, `V x = z q + z̄ q̄ = 2 Re(z q)`, `z = cplx x`. -/
def kzV (q : Cx E) : ℝ² →L[ℝ] E :=
  (2 : ℝ) • ((EuclideanSpace.proj (0 : Fin 2)).smulRight q.re -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight q.im)

/-- The coordinate of the centre plane read by `ℓ`: `cplx (W e) = ℓ e`. -/
def kzW (ℓ : E →L[ℝ] ℂ) : E →L[ℝ] ℝ² :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] ℝ²).comp ℓ

/-- The bilinear map `H(x, y) = Re(z z' h₂₀) + Re(z z̄') h₁₁` (`z = cplx x`, `z' = cplx y`), so
that `H(x, x) = ½ h₂₀ z² + h₁₁ z z̄ + ½ h̄₂₀ z̄²` (Kuznetsov's quadratic centre-manifold term). -/
def kzH (h₂₀ : Cx E) (h₁₁ : E) : ℝ² →L[ℝ] ℝ² →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (h₂₀.re + h₁₁) -
        (EuclideanSpace.proj (1 : Fin 2)).smulRight h₂₀.im) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight
      ((EuclideanSpace.proj (1 : Fin 2)).smulRight (h₁₁ - h₂₀.re) -
        (EuclideanSpace.proj (0 : Fin 2)).smulRight h₂₀.im)

/-- The coefficient `h₂₀ = r₂₀ − (g₂₀'/(μ² − μ)) q − (ḡ₀₂'/(μ² − μ̄)) q̄` of the candidate, with
`g₂₀' = ⟨p, B(q, q)⟩`, `g₀₂' = ⟨p, B(q̄, q̄)⟩`. -/
def kzH20 (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (ℓ : E →L[ℝ] ℂ) (μ : ℂ)
    (q r₂₀ : Cx E) : Cx E :=
  r₂₀ - (Cx.cxFun ℓ.toLinearMap (kzB f₂ q q) / (μ ^ 2 - μ)) • q -
    (conj (Cx.cxFun ℓ.toLinearMap (kzB f₂ (star q) (star q))) / (μ ^ 2 - conj μ)) •
      star q

/-- The (real) coefficient `h₁₁ = r₁₁ − 2 Re((g₁₁'/(1 − μ)) q)` of the candidate,
`g₁₁' = ⟨p, B(q, q̄)⟩`. -/
def kzH11 (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (ℓ : E →L[ℝ] ℂ) (μ : ℂ)
    (q : Cx E) (r₁₁ : E) : E :=
  r₁₁ - (2 : ℝ) • ((Cx.cxFun ℓ.toLinearMap (kzB f₂ q (star q)) / (1 - μ)) • q).re

/-- **The complex Taylor coefficients of the planar map**, to third order, of
`x ↦ A x + W(P₂(γ, γ) + P₃(γ, γ, γ))`, `γ = V x + H(x, x)`: with `P = P₂`, `T = P₃` extended to
the complexification and `h = h₁₁`,
`g₂₀ = ⟨p, P(q, q)⟩`, `g₁₁ = ⟨p, P(q, q̄) + P(q̄, q)⟩`, `g₀₂ = ⟨p, P(q̄, q̄)⟩`,
`g₂₁ = ⟨p, T(q, q, q̄) + T(q, q̄, q) + T(q̄, q, q) + P(q, h) + P(h, q) +
½ (P(q̄, h₂₀) + P(h₂₀, q̄))⟩`, and `g₃₀`, `g₁₂`, `g₀₃` likewise. -/
def kzG (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    (f₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (ℓ : E →L[ℝ] ℂ)
    (q h₂₀ : Cx E) (h₁₁ : E) : ℕ → ℕ → ℂ
  | 2, 0 => Cx.cxFun ℓ.toLinearMap (Cx.cxBil (lin₂ f₂) q q)
  | 1, 1 => Cx.cxFun ℓ.toLinearMap (Cx.cxBil (lin₂ f₂) q (star q) +
      Cx.cxBil (lin₂ f₂) (star q) q)
  | 0, 2 => Cx.cxFun ℓ.toLinearMap (Cx.cxBil (lin₂ f₂) (star q) (star q))
  | 3, 0 => Cx.cxFun ℓ.toLinearMap (Cx.cxTri (lin₃ f₃) q q q +
      (1 / 2 : ℂ) • (Cx.cxBil (lin₂ f₂) q h₂₀ + Cx.cxBil (lin₂ f₂) h₂₀ q))
  | 2, 1 => Cx.cxFun ℓ.toLinearMap (Cx.cxTri (lin₃ f₃) q q (star q) +
      Cx.cxTri (lin₃ f₃) q (star q) q + Cx.cxTri (lin₃ f₃) (star q) q q +
      Cx.cxBil (lin₂ f₂) q (Cx.ofReal h₁₁) + Cx.cxBil (lin₂ f₂) (Cx.ofReal h₁₁) q +
      (1 / 2 : ℂ) • (Cx.cxBil (lin₂ f₂) (star q) h₂₀ + Cx.cxBil (lin₂ f₂) h₂₀ (star q)))
  | 1, 2 => Cx.cxFun ℓ.toLinearMap (Cx.cxTri (lin₃ f₃) q (star q) (star q) +
      Cx.cxTri (lin₃ f₃) (star q) q (star q) +
      Cx.cxTri (lin₃ f₃) (star q) (star q) q +
      Cx.cxBil (lin₂ f₂) (star q) (Cx.ofReal h₁₁) +
      Cx.cxBil (lin₂ f₂) (Cx.ofReal h₁₁) (star q) +
      (1 / 2 : ℂ) • (Cx.cxBil (lin₂ f₂) q (star h₂₀) + Cx.cxBil (lin₂ f₂) (star h₂₀) q))
  | 0, 3 => Cx.cxFun ℓ.toLinearMap (Cx.cxTri (lin₃ f₃) (star q) (star q) (star q) +
      (1 / 2 : ℂ) • (Cx.cxBil (lin₂ f₂) (star q) (star h₂₀) +
        Cx.cxBil (lin₂ f₂) (star h₂₀) (star q)))
  | _, _ => 0

@[tmio T, powerlib_foundation] theorem cplx_re (x : ℝ²) : (Map.cplx x).re = x 0 := by
  simp [Map.cplx]

@[tmio T, powerlib_foundation] theorem cplx_im (x : ℝ²) : (Map.cplx x).im = x 1 := by
  simp [Map.cplx]

@[tmio T, powerlib_foundation] theorem cplx_injective : Function.Injective Map.cplx :=
  fun _ _ h => Complex.orthonormalBasisOneI.repr.symm.injective h

@[tmio T, powerlib_foundation] theorem cplx_rotCLM (μ : ℂ) (x : ℝ²) :
    Map.cplx (Map.rotCLM μ x) = μ * Map.cplx x := by
  rw [Map.rotCLM_apply, Map.cplx_ofCplx]

@[tmio T, powerlib_foundation] theorem kzV_apply (q : Cx E) (x : ℝ²) :
    kzV q x = (2 : ℝ) • (Map.cplx x • q).re := by
  simp [kzV, cplx_re, cplx_im]

/-- `V x = z q + z̄ q̄` in the complexification. -/
@[tmio T, powerlib_foundation] theorem ofReal_kzV (q : Cx E) (x : ℝ²) :
    Cx.ofReal (kzV q x) = Map.cplx x • q + conj (Map.cplx x) • star q := by
  rw [Cx.smul_add_star, kzV_apply]

@[tmio T, powerlib_foundation] theorem cplx_kzW (ℓ : E →L[ℝ] ℂ) (e : E) :
    Map.cplx (kzW ℓ e) = ℓ e :=
  Map.cplx_ofCplx (ℓ e)

/-- `H(x, x) = ½ h₂₀ z² + ½ h̄₂₀ z̄² + h₁₁ z z̄` in the complexification. -/
@[tmio T, powerlib_foundation] theorem ofReal_kzH (h₂₀ : Cx E) (h₁₁ : E) (x : ℝ²) :
    Cx.ofReal (kzH h₂₀ h₁₁ x x) = (Map.cplx x ^ 2 / 2) • h₂₀ +
      (conj (Map.cplx x) ^ 2 / 2) • star h₂₀ +
        (Map.cplx x * conj (Map.cplx x)) • Cx.ofReal h₁₁ := by
  ext
  · simp [kzH, Map.cplx, pow_two]
    module
  · simp [kzH, Map.cplx, pow_two]
    module

/-! ## The splitting, the candidate and the planar jet -/

/-- A real vector `M e` in the complexification is the extension of `M` at `e`. -/
@[tmio T, powerlib_foundation] theorem ofReal_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : E →L[ℝ] F) (e : E) :
    Cx.ofReal (M e) = Cx.cxLin M.toLinearMap (Cx.ofReal e) := by
  rw [Cx.cxLin_ofReal]; rfl

/-- A functional `ℓ e` at a real vector is its extension at `e`. -/
@[tmio T, powerlib_foundation] theorem apply_eq_cxFun (ℓ : E →L[ℝ] ℂ) (e : E) :
    ℓ e = Cx.cxFun ℓ.toLinearMap (Cx.ofReal e) := by
  rw [Cx.cxFun_ofReal]; rfl

/-- On the complexification `ℓ M = μ ℓ` reads `⟨p, M u⟩ = μ ⟨p, u⟩`. -/
@[tmio T, powerlib_foundation] theorem cxFun_cxLin {M : E →L[ℝ] E} {ℓ : E →L[ℝ] ℂ} {μ : ℂ}
    (hℓ : ∀ e, ℓ (M e) = μ * ℓ e) (u : Cx E) :
    Cx.cxFun ℓ.toLinearMap (Cx.cxLin M.toLinearMap u) = μ * Cx.cxFun ℓ.toLinearMap u := by
  simp only [Cx.cxFun_apply, Cx.cxLin_re, Cx.cxLin_im, ContinuousLinearMap.coe_coe, hℓ]
  ring

/-- **The splitting by the eigenvectors.** Let `M q = μ q` on the complexification, `ℓ M = μ ℓ`
(`ℓ = ⟨p, ·⟩`, `p` the adjoint eigenvector), `ℓ(q) = 1`, `μ μ̄ = 1`, `μ² ≠ 1`. Then `ℓ(q̄) = 0`,
and `V x = z q + z̄ q̄`, `W` with `cplx (W e) = ℓ e` split off the centre plane with the rotation
`A = rotCLM μ`: `M V = V A`, `W M = A W`, `W V = I`. -/
@[tmio T, powerlib_foundation] theorem kz_split {M : E →L[ℝ] E} {ℓ : E →L[ℝ] ℂ} {q : Cx E}
    {μ : ℂ} (hμ : μ * conj μ = 1) (hμ2 : μ ^ 2 ≠ 1) (hq : Cx.cxLin M.toLinearMap q = μ • q)
    (hℓ : ∀ e, ℓ (M e) = μ * ℓ e) (hℓq : Cx.cxFun ℓ.toLinearMap q = 1) :
    Cx.cxFun ℓ.toLinearMap (star q) = 0 ∧ (∀ x, M (kzV q x) = kzV q (Map.rotCLM μ x)) ∧
      (∀ e, kzW ℓ (M e) = Map.rotCLM μ (kzW ℓ e)) ∧ ∀ x, kzW ℓ (kzV q x) = x := by
  have hMqb : Cx.cxLin M.toLinearMap (star q) = conj μ • star q := by
    rw [Cx.cxLin_star, hq, star_smul, Complex.star_def]
  have hqb : Cx.cxFun ℓ.toLinearMap (star q) = 0 := by
    have h := cxFun_cxLin hℓ (star q)
    rw [hMqb, map_smul, smul_eq_mul] at h
    have hne : conj μ - μ ≠ 0 := by
      intro h0
      apply hμ2
      rw [sq]
      nth_rewrite 2 [← sub_eq_zero.mp h0]
      exact hμ
    have : (conj μ - μ) * Cx.cxFun ℓ.toLinearMap (star q) = 0 := by rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp this).resolve_left hne
  refine ⟨hqb, fun x => ?_, fun e => ?_, fun x => ?_⟩
  · apply Cx.ofReal_injective
    rw [ofReal_apply, ofReal_kzV, ofReal_kzV, map_add,
      map_smul, map_smul, hq, hMqb, cplx_rotCLM, smul_smul, smul_smul, map_mul,
      mul_comm (Map.cplx x), mul_comm (conj (Map.cplx x))]
  · apply cplx_injective
    rw [cplx_kzW, cplx_rotCLM, cplx_kzW, hℓ]
  · apply cplx_injective
    rw [cplx_kzW, apply_eq_cxFun, ofReal_kzV, map_add, map_smul,
      map_smul, hℓq, hqb, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- **The cubic Taylor polynomial of the planar map, exactly.** For every `h₂₀`, `h₁₁`, with
`V = kzV q`, `W = kzW ℓ`, `H = kzH h₂₀ h₁₁`: the terms of degree at most three of
`cplx (A x + W(P₂(γ, γ) + P₃(γ, γ, γ)))`, `γ = V x + H(x, x)`, are `nsJet μ g (cplx x)` with
`g = kzG`. -/
@[tmio T, powerlib_foundation] theorem kz_jet_identity
    (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    (f₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (ℓ : E →L[ℝ] ℂ) (q h₂₀ : Cx E)
    (h₁₁ : E) (μ : ℂ) (x : ℝ²) :
    Map.cplx (Map.rotCLM μ x) + ℓ (lin₂ f₂ (kzV q x) (kzV q x) +
      lin₂ f₂ (kzV q x) (kzH h₂₀ h₁₁ x x) + lin₂ f₂ (kzH h₂₀ h₁₁ x x) (kzV q x) +
        lin₃ f₃ (kzV q x) (kzV q x) (kzV q x)) =
      Map.nsJet μ (kzG f₂ f₃ ℓ q h₂₀ h₁₁) (Map.cplx x) := by
  rw [cplx_rotCLM, apply_eq_cxFun, Cx.ofReal_add, Cx.ofReal_add,
    Cx.ofReal_add, ← Cx.cxBil_ofReal (lin₂ f₂) (kzV q x) (kzV q x),
    ← Cx.cxBil_ofReal (lin₂ f₂) (kzV q x) (kzH h₂₀ h₁₁ x x),
    ← Cx.cxBil_ofReal (lin₂ f₂) (kzH h₂₀ h₁₁ x x) (kzV q x),
    ← Cx.cxTri_ofReal (lin₃ f₃) (kzV q x) (kzV q x) (kzV q x), ofReal_kzV, ofReal_kzH]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Map.nsJet, kzG]
  ring

/-- **The planar map along the candidate, to third order.** For every `h₂₀`, `h₁₁`, with
`V = kzV q`, `W = kzW ℓ`, `H = kzH h₂₀ h₁₁`, `A = rotCLM μ`:
`cplx (A x + W(P₂(γ, γ) + P₃(γ, γ, γ))) = nsJet μ g (cplx x) + O(‖x‖⁴)`, `γ = V x + H(x, x)`,
`g = kzG` (`kz_jet_identity`; the rest, `P₂(H, H)` and `P₃(γ) − P₃(V x)`, is `O(‖x‖⁴)`). -/
@[tmio T, powerlib_foundation] theorem kz_jet
    (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    (f₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (ℓ : E →L[ℝ] ℂ) (q h₂₀ : Cx E)
    (h₁₁ : E) (μ : ℂ) :
    (fun x : ℝ² => Map.cplx (Map.rotCLM μ x + kzW ℓ (f₂ (fun _ => kzV q x + kzH h₂₀ h₁₁ x x) +
      f₃ (fun _ => kzV q x + kzH h₂₀ h₁₁ x x))) -
        Map.nsJet μ (kzG f₂ f₃ ℓ q h₂₀ h₁₁) (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 4 := by
  set V := kzV q with hV
  set H := kzH h₂₀ h₁₁ with hH
  set G : ℝ² → ℝ := fun x => ‖x‖ with hG
  have hG0 : Tendsto G (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hx : (fun x : ℝ² => x) =O[𝓝 0] G := (isBigO_refl _ _).norm_right
  have hVO : (fun x : ℝ² => V x) =O[𝓝 0] G := (V.isBigO_comp _ _).trans hx
  have hHO2 : (fun x : ℝ² => H x x) =O[𝓝 0] fun x => G x * G x :=
    FlipReduction.isBigO_bilin H hx hx
  have hHO : (fun x : ℝ² => H x x) =O[𝓝 0] G :=
    (hHO2.congr_right fun x => (sq _).symm).trans
      ((Dynamics.isBigO_pow_of_tendsto hG0 (by norm_num : 1 ≤ 2)).congr_right fun x => pow_one _)
  have hγ : (fun x : ℝ² => V x + H x x) =O[𝓝 0] G := hVO.add hHO
  have r1 : (fun x : ℝ² => DegenerateFlipOrbit.bilin f₂ (H x x) (H x x)) =O[𝓝 0]
      fun x => G x ^ 4 :=
    (FlipReduction.isBigO_bilin (DegenerateFlipOrbit.bilin f₂) hHO2 hHO2).congr_right
      fun x => by ring
  have r2 : (fun x : ℝ² => f₃ (fun _ => V x + H x x) - f₃ (fun _ => V x)) =O[𝓝 0]
      fun x => G x ^ 4 := by
    have hαβ : (fun x : ℝ² => (fun _ : Fin 3 => V x + H x x) - fun _ => V x) =O[𝓝 0]
        fun x => G x * G x :=
      (FlipReduction.isBigO_diag hHO2).congr_left fun x => by funext i; simp
    have h := FlipReduction.isBigO_multilin_sub f₃ (FlipReduction.isBigO_diag (ι := Fin 3) hγ)
      (FlipReduction.isBigO_diag (ι := Fin 3) hVO) hαβ
    rw [Fintype.card_fin] at h
    exact h.congr_right fun x => by ring
  have hvec : ∀ x : ℝ², f₂ (fun _ => V x + H x x) + f₃ (fun _ => V x + H x x) =
      (lin₂ f₂ (V x) (V x) + lin₂ f₂ (V x) (H x x) + lin₂ f₂ (H x x) (V x) +
        lin₃ f₃ (V x) (V x) (V x)) +
      (DegenerateFlipOrbit.bilin f₂ (H x x) (H x x) +
        (f₃ (fun _ => V x + H x x) - f₃ (fun _ => V x))) := by
    intro x
    rw [← DegenerateFlipOrbit.bilin_diag f₂, lin₃_diag]
    simp only [lin₂_apply, map_add, add_apply]
    abel
  have key : ∀ x : ℝ², Map.cplx (Map.rotCLM μ x + kzW ℓ (f₂ (fun _ => V x + H x x) +
      f₃ (fun _ => V x + H x x))) - Map.nsJet μ (kzG f₂ f₃ ℓ q h₂₀ h₁₁) (Map.cplx x) =
      ℓ (DegenerateFlipOrbit.bilin f₂ (H x x) (H x x) +
        (f₃ (fun _ => V x + H x x) - f₃ (fun _ => V x))) := by
    intro x
    rw [hvec, ← kz_jet_identity f₂ f₃ ℓ q h₂₀ h₁₁ μ x, Map.cplx_add, cplx_kzW, map_add]
    ring
  simp_rw [key]
  exact (ℓ.isBigO_comp _ _).trans (r1.add r2)

/-- **The coefficient `c₁` of the planar map is Kuznetsov's.** With the candidate coefficients
`h₂₀ = kzH20`, `h₁₁ = kzH11` built from any vectors `r₂₀`, `r₁₁`, `|μ| = 1`, `μ ≠ 1`, `μ³ ≠ 1`:
`nsCoeff μ g = ½ ⟨p, C(q, q, q̄) + 2 B(q, r₁₁) + B(q̄, r₂₀)⟩` for `g = kzG` (the terms in `g₂₀ g₁₁`,
`|g₁₁|²`, `|g₀₂|²` of `nsCoeff` cancel against those of the candidate when `|μ| = 1`). -/
@[tmio T, powerlib_foundation] theorem kz_nsCoeff {μ : ℂ} (hμ : ‖μ‖ = 1) (h1 : μ ≠ 1)
    (h3 : μ ^ 3 ≠ 1) (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    (f₃ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) E) (ℓ : E →L[ℝ] ℂ) (q : Cx E)
    (r₁₁ : E) (r₂₀ : Cx E) :
    Map.nsCoeff μ (kzG f₂ f₃ ℓ q (kzH20 f₂ ℓ μ q r₂₀) (kzH11 f₂ ℓ μ q r₁₁)) =
      kzCoeff f₂ f₃ ℓ q r₁₁ r₂₀ := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hc : conj μ = μ⁻¹ := eq_inv_of_mul_eq_one_right hμc
  have h11 : Cx.ofReal (kzH11 f₂ ℓ μ q r₁₁) = Cx.ofReal r₁₁ -
      (Cx.cxFun ℓ.toLinearMap (kzB f₂ q (star q)) / (1 - μ)) • q -
      (conj (Cx.cxFun ℓ.toLinearMap (kzB f₂ q (star q))) / (1 - conj μ)) • star q := by
    rw [kzH11, Cx.ofReal_sub, ← Cx.smul_add_star, map_div₀, map_sub, map_one]
    abel
  have d1 : μ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have d1' : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have d2 : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 d1
  have d3 : μ ^ 2 - μ⁻¹ ≠ 0 := by
    intro h
    apply h3
    have : μ * (μ ^ 2 - μ⁻¹) = μ ^ 3 - 1 := by field_simp
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have d4 : μ - μ⁻¹ ^ 2 ≠ 0 := by
    intro h
    apply h3
    have : μ ^ 2 * (μ - μ⁻¹ ^ 2) = μ ^ 3 - 1 := by field_simp
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have d5 : 1 - μ⁻¹ ≠ 0 := by
    intro h
    apply h1
    have : μ * (1 - μ⁻¹) = μ - 1 := by field_simp
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  simp only [Map.nsCoeff, kzG, kzCoeff, kzC, kzB, kzH20, h11, map_add, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hc]
  field_simp
  ring

/-- `kzB` commutes with the conjugation (the map is real). -/
@[tmio T, powerlib_foundation] theorem kzB_conj
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (u v : Cx E) :
    kzB f (star u) (star v) = star (kzB f u v) := by
  rw [kzB, kzB, Cx.cxBil_star, Cx.cxBil_star, star_add]

/-- **The candidate solves the homological equation.** Let `M q = μ q`, `ℓ M = μ ℓ`, `ℓ(q) = 1`,
`|μ| = 1`, `μᵏ ≠ 1` (`k ≤ 3`), and let `r₁₁`, `r₂₀` solve the resolvent equations
`(I − M) r₁₁ = B(q, q̄)`, `(μ² I − M) r₂₀ = B(q, q)` on the complexification. Then
`H = kzH h₂₀ h₁₁` (`h₂₀ = kzH20`, `h₁₁ = kzH11`) satisfies `W H(x, x) = 0` and
`H(A x, A x) − M H(x, x) = Q P₂(V x, V x)`, `Q e = e − V W e`. -/
@[tmio T, powerlib_foundation] theorem kz_homological {M : E →L[ℝ] E} {ℓ : E →L[ℝ] ℂ}
    {q : Cx E} {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → μ ^ k ≠ 1)
    (hq : Cx.cxLin M.toLinearMap q = μ • q) (hℓ : ∀ e, ℓ (M e) = μ * ℓ e)
    (hℓq : Cx.cxFun ℓ.toLinearMap q = 1) (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E)
    {r₁₁ : E} {r₂₀ : Cx E}
    (hr₁₁ : Cx.ofReal r₁₁ - Cx.cxLin M.toLinearMap (Cx.ofReal r₁₁) = kzB f₂ q (star q))
    (hr₂₀ : μ ^ 2 • r₂₀ - Cx.cxLin M.toLinearMap r₂₀ = kzB f₂ q q) :
    (∀ x, kzW ℓ (kzH (kzH20 f₂ ℓ μ q r₂₀) (kzH11 f₂ ℓ μ q r₁₁) x x) = 0) ∧
      ∀ x, kzH (kzH20 f₂ ℓ μ q r₂₀) (kzH11 f₂ ℓ μ q r₁₁) (Map.rotCLM μ x) (Map.rotCLM μ x) -
        M (kzH (kzH20 f₂ ℓ μ q r₂₀) (kzH11 f₂ ℓ μ q r₁₁) x x) =
          f₂ (fun _ => kzV q x) - kzV q (kzW ℓ (f₂ (fun _ => kzV q x))) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have h1 : μ ≠ 1 := hres 1 le_rfl (by norm_num) ∘ (by rw [pow_one]; exact id)
  have h2 : μ ^ 2 ≠ 1 := hres 2 (by norm_num) (by norm_num)
  have h3 : μ ^ 3 ≠ 1 := hres 3 (by norm_num) le_rfl
  obtain ⟨hqb, -, -, -⟩ := kz_split hμc h2 hq hℓ hℓq
  have key : ∀ u, Cx.cxFun ℓ.toLinearMap (Cx.cxLin M.toLinearMap u) =
      μ * Cx.cxFun ℓ.toLinearMap u := cxFun_cxLin hℓ
  have hMqb : Cx.cxLin M.toLinearMap (star q) = conj μ • star q := by
    rw [Cx.cxLin_star, hq, star_smul, Complex.star_def]
  set a := Cx.cxFun ℓ.toLinearMap (kzB f₂ q q) with ha
  set b := Cx.cxFun ℓ.toLinearMap (kzB f₂ (star q) (star q)) with hb
  set c := Cx.cxFun ℓ.toLinearMap (kzB f₂ q (star q)) with hcdef
  -- nonvanishing denominators
  have d1 : 1 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have d2 : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 (sub_ne_zero.mpr h1)
  have d3 : μ ^ 2 - conj μ ≠ 0 := by
    intro h
    apply h3
    have : μ * (μ ^ 2 - conj μ) = μ ^ 3 - 1 := by linear_combination -hμc
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have d4 : conj μ ^ 2 - μ ≠ 0 := by
    intro h
    apply h3
    have : μ ^ 2 * (conj μ ^ 2 - μ) = 1 - μ ^ 3 := by linear_combination (μ * conj μ + 1) * hμc
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm).symm
  -- the resolvent equations read by `ℓ`
  have hLr20 : Cx.cxFun ℓ.toLinearMap r₂₀ * (μ ^ 2 - μ) = a := by
    have := congrArg (Cx.cxFun ℓ.toLinearMap) hr₂₀
    rw [map_sub, map_smul, key, smul_eq_mul] at this
    rw [ha, ← this]; ring
  have hr₂₀' : conj μ ^ 2 • star r₂₀ - Cx.cxLin M.toLinearMap (star r₂₀) =
      kzB f₂ (star q) (star q) := by
    have := congrArg star hr₂₀
    rwa [star_sub, star_smul, Complex.star_def, map_pow, ← Cx.cxLin_star, ← kzB_conj] at this
  have hLr20b : Cx.cxFun ℓ.toLinearMap (star r₂₀) * (conj μ ^ 2 - μ) = b := by
    have := congrArg (Cx.cxFun ℓ.toLinearMap) hr₂₀'
    rw [map_sub, map_smul, key, smul_eq_mul] at this
    rw [hb, ← this]; ring
  have hLr11 : Cx.cxFun ℓ.toLinearMap (Cx.ofReal r₁₁) * (1 - μ) = c := by
    have := congrArg (Cx.cxFun ℓ.toLinearMap) hr₁₁
    rw [map_sub, key] at this
    rw [hcdef, ← this]; ring
  -- the candidate coefficients
  set h20 := kzH20 f₂ ℓ μ q r₂₀ with h20def
  set h11 := kzH11 f₂ ℓ μ q r₁₁ with h11def
  have hh20 : h20 = r₂₀ - (a / (μ ^ 2 - μ)) • q - (conj b / (μ ^ 2 - conj μ)) • star q := rfl
  have hh20b : star h20 = star r₂₀ - (conj a / (conj μ ^ 2 - conj μ)) • star q -
      (b / (conj μ ^ 2 - μ)) • q := by
    rw [hh20, star_sub, star_sub, star_smul, Complex.star_def, star_smul, Complex.star_def,
      star_star, map_div₀, map_div₀, map_sub, map_sub, map_pow, Complex.conj_conj,
      Complex.conj_conj]
  have hh11 : Cx.ofReal h11 = Cx.ofReal r₁₁ - (c / (1 - μ)) • q -
      (conj c / (1 - conj μ)) • star q := by
    rw [h11def, kzH11, Cx.ofReal_sub, ← Cx.smul_add_star, map_div₀, map_sub, map_one]
    abel
  have F1 : Cx.cxFun ℓ.toLinearMap h20 = 0 := by
    rw [hh20, map_sub, map_sub, map_smul, map_smul, hℓq, hqb, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, sub_zero, ← hLr20]
    field_simp
    ring
  have F2 : Cx.cxFun ℓ.toLinearMap (star h20) = 0 := by
    rw [hh20b, map_sub, map_sub, map_smul, map_smul, hℓq, hqb, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, sub_zero, ← hLr20b]
    field_simp
    ring
  have F3 : Cx.cxFun ℓ.toLinearMap (Cx.ofReal h11) = 0 := by
    rw [hh11, map_sub, map_sub, map_smul, map_smul, hℓq, hqb, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, sub_zero, ← hLr11]
    field_simp
    ring
  -- the action of `M` on the candidate coefficients
  have F4 : Cx.cxLin M.toLinearMap h20 = μ ^ 2 • h20 - (kzB f₂ q q - a • q -
      conj b • star q) := by
    have e1 : Cx.cxLin M.toLinearMap r₂₀ = μ ^ 2 • r₂₀ - kzB f₂ q q := by
      rw [← hr₂₀]; abel
    set α := a / (μ ^ 2 - μ) with hα
    set β := conj b / (μ ^ 2 - conj μ) with hβ
    have ea : a = α * (μ ^ 2 - μ) := by rw [hα]; field_simp
    have eb : conj b = β * (μ ^ 2 - conj μ) := by rw [hβ]; field_simp
    rw [hh20, map_sub, map_sub, map_smul, map_smul, hq, hMqb, e1, ea, eb]
    module
  have F4b : Cx.cxLin M.toLinearMap (star h20) = conj μ ^ 2 • star h20 -
      (kzB f₂ (star q) (star q) - conj a • star q - b • q) := by
    rw [Cx.cxLin_star, F4, star_sub, star_smul, Complex.star_def, map_pow, star_sub, star_sub,
      star_smul, Complex.star_def, star_smul, Complex.star_def, star_star, kzB_conj,
      Complex.conj_conj]
  have F5 : Cx.cxLin M.toLinearMap (Cx.ofReal h11) = Cx.ofReal h11 - (kzB f₂ q (star q) -
      c • q - conj c • star q) := by
    have e1 : Cx.cxLin M.toLinearMap (Cx.ofReal r₁₁) = Cx.ofReal r₁₁ - kzB f₂ q (star q) := by
      rw [← hr₁₁]; abel
    set α := c / (1 - μ) with hα
    have d5 : 1 - conj μ ≠ 0 := by
      intro h
      apply h1
      have : μ * (1 - conj μ) = μ - 1 := by linear_combination -hμc
      rw [h, mul_zero] at this
      exact (sub_eq_zero.mp this.symm)
    set β := conj c / (1 - conj μ) with hβ
    have ec : c = α * (1 - μ) := by rw [hα]; field_simp
    have ec' : conj c = β * (1 - conj μ) := by rw [hβ]; field_simp
    rw [hh11, map_sub, map_sub, map_smul, map_smul, hq, hMqb, e1, ec', ec]
    module
  refine ⟨fun x => ?_, fun x => ?_⟩
  · apply cplx_injective
    rw [cplx_kzW, apply_eq_cxFun, ofReal_kzH, map_add, map_add, map_smul, map_smul, map_smul,
      F1, F2, F3]
    simp [Map.cplx]
  · apply Cx.ofReal_injective
    have hP : Cx.ofReal (f₂ (fun _ => kzV q x)) = Cx.cxBil (lin₂ f₂) (Cx.ofReal (kzV q x))
        (Cx.ofReal (kzV q x)) := by
      rw [Cx.cxBil_ofReal, lin₂_apply, DegenerateFlipOrbit.bilin_diag]
    rw [Cx.ofReal_sub, Cx.ofReal_sub, ofReal_apply M, ofReal_kzH, ofReal_kzH, ofReal_kzV q
      (kzW ℓ _), cplx_kzW, apply_eq_cxFun ℓ, hP, ofReal_kzV, cplx_rotCLM]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, F4,
      F4b, F5]
    have hz : μ * Map.cplx x * conj (μ * Map.cplx x) = Map.cplx x * conj (Map.cplx x) := by
      rw [map_mul]; linear_combination (Map.cplx x * conj (Map.cplx x)) * hμc
    rw [hz, map_mul, mul_pow, mul_pow, ha, hb, hcdef, kzB, kzB, kzB]
    simp only [map_add, map_mul, Complex.conj_conj]
    module

/-- `B(q, q̄)` is real. -/
@[tmio T, powerlib_foundation] theorem kzB_conj_im
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (q : Cx E) :
    (kzB f q (star q)).im = 0 := by
  have h : star (kzB f q (star q)) = kzB f q (star q) := by
    rw [← kzB_conj, star_star, kzB, kzB, add_comm]
  have := congrArg Cx.im h
  rw [Cx.star_im] at this
  have h2 : (2 : ℝ) • (kzB f q (star q)).im = 0 := by
    rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The resolvent equations are solvable.** In finite dimension, if `I − M` is injective on `E`
and `μ² I − M` on the complexification (`1` and `μ²` are not multipliers), there are `r₁₁ ∈ E`
and `r₂₀ ∈ E_ℂ` with `(I − M) r₁₁ = B(q, q̄)` and `(μ² I − M) r₂₀ = B(q, q)` (injective ⇒ onto;
`B(q, q̄)` is real, `kzB_conj_im`); they are unique by the injectivity. -/
@[tmio T, powerlib_foundation] theorem exists_resolvent [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    {μ : ℂ} (f₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) E) (q : Cx E)
    (hinj₁ : ∀ e, e - M e = 0 → e = 0)
    (hinj₂ : ∀ u : Cx E, μ ^ 2 • u - Cx.cxLin M.toLinearMap u = 0 → u = 0) :
    ∃ r₁₁ : E, ∃ r₂₀ : Cx E,
      Cx.ofReal r₁₁ - Cx.cxLin M.toLinearMap (Cx.ofReal r₁₁) = kzB f₂ q (star q) ∧
        μ ^ 2 • r₂₀ - Cx.cxLin M.toLinearMap r₂₀ = kzB f₂ q q := by
  set T₁ : E →ₗ[ℝ] E := LinearMap.id - M.toLinearMap with hT₁
  have hT₁i : Function.Injective T₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    exact hinj₁ e (by simpa [hT₁] using he)
  obtain ⟨r₁₁, hr₁₁⟩ := (LinearMap.injective_iff_surjective.mp hT₁i) (kzB f₂ q (star q)).re
  set c := (μ ^ 2).re with hc
  set d := (μ ^ 2).im with hd
  set T₂ : E × E →ₗ[ℝ] E × E :=
    (c • LinearMap.fst ℝ E E - d • LinearMap.snd ℝ E E -
      M.toLinearMap.comp (LinearMap.fst ℝ E E)).prod
      (c • LinearMap.snd ℝ E E + d • LinearMap.fst ℝ E E -
        M.toLinearMap.comp (LinearMap.snd ℝ E E))
    with hT₂
  have hT₂a : ∀ a b : E, T₂ (a, b) = ((μ ^ 2 • (⟨a, b⟩ : Cx E) - Cx.cxLin M.toLinearMap ⟨a, b⟩).re,
      (μ ^ 2 • (⟨a, b⟩ : Cx E) - Cx.cxLin M.toLinearMap ⟨a, b⟩).im) := fun a b => by
    simp [hT₂, hc, hd]
  have hT₂i : Function.Injective T₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    rw [hT₂a] at hab
    have hu := hinj₂ ⟨a, b⟩ (Cx.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    exact Prod.ext (congrArg Cx.re hu) (congrArg Cx.im hu)
  obtain ⟨⟨a, b⟩, hab⟩ := (LinearMap.injective_iff_surjective.mp hT₂i)
    ((kzB f₂ q q).re, (kzB f₂ q q).im)
  rw [hT₂a] at hab
  refine ⟨r₁₁, ⟨a, b⟩, ?_, Cx.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)⟩
  ext
  · simpa [hT₁] using hr₁₁
  · simp [kzB_conj_im]

end Core


/-! ## The verdict of a fixed point of a map on `ℝⁿ` -/

section MapLevel

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Kuznetsov's coefficient decides a pair of critical multipliers.** Let `P : ℝⁿ → ℝⁿ` fix
`p` with strict derivative `M`, `|μ| = 1`, `μᵏ ≠ 1` for `k = 1, …, 4`, `q` a complex eigenvector
(`M q = μ q` on the complexification `Cx ℝⁿ`), `ℓ = ⟨p, ·⟩` an adjoint eigenvector
(`ℓ(M e) = μ ℓ(e)`) normalized by `ℓ(q) = 1`, the rest of the spectrum inside the unit circle (a
power of the deflated map `M − V A W`, `V = kzV q`, `W = kzW ℓ`, `A = rotCLM μ`, of norm below
one), and the expansion `‖P(p + e) − p − M e − P₂(e, e) − P₃(e, e, e)‖ ≤ K ‖e‖⁴`
(`Pⱼ = Pj j`). Let `r₁₁`, `r₂₀` solve the resolvent equations `(I − M) r₁₁ = B(q, q̄)`,
`(μ² I − M) r₂₀ = B(q, q)`, `B(u, v) = P₂(u, v) + P₂(v, u)`. With Kuznetsov's coefficient
`c₁ = ½ ⟨p, C(q, q, q̄) + 2 B(q, r₁₁) + B(q̄, r₂₀)⟩` (`kzCoeff`, `C` the third differential):
`Re(μ̄ c₁) < 0` ⇒ `p` is locally asymptotically stable; `> 0` ⇒ unstable. -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_resolvent {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {M : ℝⁿ →L[ℝ] ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) {q : Cx ℝⁿ} {ℓ : ℝⁿ →L[ℝ] ℂ}
    (hq : Cx.cxLin M.toLinearMap q = μ • q) (hℓ : ∀ e, ℓ (M e) = μ * ℓ e)
    (hℓq : Cx.cxFun ℓ.toLinearMap q = 1) {m : ℕ} (hm : 0 < m)
    (hLm : ‖NeimarkSackerReduction.pairDeflate M (kzV q) (kzW ℓ) (Map.rotCLM μ) ^ m‖ < 1)
    {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ} {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ 4) {r₁₁ : ℝⁿ} {r₂₀ : Cx ℝⁿ}
    (hr₁₁ : Cx.ofReal r₁₁ - Cx.cxLin M.toLinearMap (Cx.ofReal r₁₁) = kzB (Pj 2) q (star q))
    (hr₂₀ : μ ^ 2 • r₂₀ - Cx.cxLin M.toLinearMap r₂₀ = kzB (Pj 2) q q) :
    ((conj μ * kzCoeff (Pj 2) (Pj 3) ℓ q r₁₁ r₂₀).re < 0 → Map.LocalAsymptoticStable P p) ∧
      (0 < (conj μ * kzCoeff (Pj 2) (Pj 3) ℓ q r₁₁ r₂₀).re → Map.Unstable P p) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h1 : μ ≠ 1 := fun h => hres 1 le_rfl (by norm_num) (by rw [pow_one, h])
  have h2 : μ ^ 2 ≠ 1 := hres 2 (by norm_num) (by norm_num)
  have h3 : μ ^ 3 ≠ 1 := hres 3 (by norm_num) (by norm_num)
  obtain ⟨-, hMV, hWM, hWV⟩ := kz_split hμc h2 hq hℓ hℓq
  obtain ⟨hWH, hH⟩ := kz_homological hμ (fun k hk hk3 => hres k hk (by omega)) hq hℓ hℓq (Pj 2)
    hr₁₁ hr₂₀
  have hH' : ∀ x, kzH (kzH20 (Pj 2) ℓ μ q r₂₀) (kzH11 (Pj 2) ℓ μ q r₁₁) (Map.rotCLM μ x)
      (Map.rotCLM μ x) - NeimarkSackerReduction.pairDeflate M (kzV q) (kzW ℓ) (Map.rotCLM μ)
        (kzH (kzH20 (Pj 2) ℓ μ q r₂₀) (kzH11 (Pj 2) ℓ μ q r₁₁) x x) =
      NeimarkSackerReduction.pairProj (kzV q) (kzW ℓ) (Pj 2 (fun _ => kzV q x)) := fun x => by
    rw [NeimarkSackerReduction.pairDeflate_apply, NeimarkSackerReduction.pairProj_apply, hWH,
      map_zero, map_zero, sub_zero, hH]
  have hv := NeimarkSackerReduction.neimarkSacker_of_jet hμ hres hP hPp hMV hWM hWV hm hLm hρ₀
    hTay hWH hH' (kz_jet (Pj 2) (Pj 3) ℓ q _ _ μ)
  rwa [kz_nsCoeff hμ h1 h3] at hv

end MapLevel


/-! ## The verdict of a periodic orbit -/

section OrbitLevel

open Set Matrix Function PoincareSection AndronovWittCritical PoincareMapJet FlowDerivative
  FlipOrbit
open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal}

/-- **A complex pair of critical multipliers of a periodic orbit, decided by Kuznetsov's
coefficient.** Let `x_*`, `τ` and the Poincaré map `Π` be as in
`AndronovWittDegenerate.orbit_of_neimarkSacker` (`Π` on the section, `f(p) ≠ 0`, `p = x_*(0)`),
with `DΠ(p) = Mm`, `|μ| = 1`, `μᵏ ≠ 1` (`k = 1, …, 4`), `q` a complex eigenvector of `Mm`
(`Mm q = μ q` on `Cx (Fin n → ℝ)`), `ℓ` an adjoint eigenvector (`ℓ(Mm e) = μ ℓ(e)`, `ℓ(q) = 1`),
the deflated matrix `Lm = Mm − V A W` (`V = kzV q`, `W = kzW ℓ`, `A = rotCLM μ`, i.e.
`Lm e = Mm e − 2 Re(μ ℓ(e) q)`) Schur stable, and the expansion of order three of `Π` (a
**hypothesis**). For solutions `r₁₁`, `r₂₀` of the resolvent equations `(I − Mm) r₁₁ = B(q, q̄)`,
`(μ² I − Mm) r₂₀ = B(q, q)`, Kuznetsov's coefficient `c₁ = kzCoeff Π₂ Π₃ ℓ q r₁₁ r₂₀` decides:
`Re(μ̄ c₁) < 0` ⇒ `Π` locally asymptotically stable at `p` and the orbit orbitally stable and
attracting; `> 0` ⇒ `Π` unstable at `p` and the orbit orbitally unstable (`Π` read on `ℝⁿ` by
`euclidMap`). -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_resolvent
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {τ : (Fin n → ℝ) → ℝ}
    {r s : ℝ} (hr : 0 < r) (hsT : s ≤ T / 2)
    (hsec : ∀ ξ, ‖ξ - xs 0‖ < r →
      |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0)
    (hPp : poincareMap hfK τ (xs 0) = xs 0) {Mm : Matrix (Fin n) (Fin n) ℝ}
    (hPD : HasStrictFDerivAt (poincareMap hfK τ) (Matrix.toLin' Mm).toContinuousLinearMap (xs 0))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    {q : Cx (Fin n → ℝ)} {ℓ : (Fin n → ℝ) →L[ℝ] ℂ} (hq : Cx.cxLin (Matrix.toLin' Mm) q = μ • q)
    (hℓ : ∀ e, ℓ (Mm *ᵥ e) = μ * ℓ e) (hℓq : Cx.cxFun ℓ.toLinearMap q = 1)
    {Lm : Matrix (Fin n) (Fin n) ℝ} (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - kzV q (Map.rotCLM μ (kzW ℓ e)))
    (hS : LTI.SchurStable Lm) {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)}
    {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖poincareMap hfK τ (xs 0 + e) - xs 0 - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (3 + 1))
    {r₁₁ : Fin n → ℝ} {r₂₀ : Cx (Fin n → ℝ)}
    (hr₁₁ : Cx.ofReal r₁₁ - Cx.cxLin (Matrix.toLin' Mm) (Cx.ofReal r₁₁) =
      kzB (Pj 2) q (star q))
    (hr₂₀ : μ ^ 2 • r₂₀ - Cx.cxLin (Matrix.toLin' Mm) r₂₀ = kzB (Pj 2) q q) :
    ((conj μ * kzCoeff (Pj 2) (Pj 3) ℓ q r₁₁ r₂₀).re < 0 →
      Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) < ε) ∧
      ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < c →
          Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
    (0 < (conj μ * kzCoeff (Pj 2) (Pj 3) ℓ q r₁₁ r₂₀).re →
      Map.Unstable (euclidMap (poincareMap hfK τ))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
        ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  set M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' Mm).toContinuousLinearMap with hMdef
  have hMa : ∀ e, M e = Mm *ᵥ e := fun e => rfl
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h1 : μ ≠ 1 := fun h => hres 1 le_rfl (by norm_num) (by rw [pow_one, h])
  have h2 : μ ^ 2 ≠ 1 := hres 2 (by norm_num) (by norm_num)
  have h3 : μ ^ 3 ≠ 1 := hres 3 (by norm_num) (by norm_num)
  have hℓ' : ∀ e, ℓ (M e) = μ * ℓ e := fun e => by rw [hMa, hℓ]
  obtain ⟨-, hMV, hWM, hWV⟩ := kz_split (M := M) hμc h2 hq hℓ' hℓq
  obtain ⟨hWH, hH⟩ := kz_homological (M := M) hμ (fun k hk hk3 => hres k hk (by omega)) hq hℓ'
    hℓq (Pj 2) hr₁₁ hr₂₀
  have hH' : ∀ x, kzH (kzH20 (Pj 2) ℓ μ q r₂₀) (kzH11 (Pj 2) ℓ μ q r₁₁) (Map.rotCLM μ x)
      (Map.rotCLM μ x) - Lm *ᵥ kzH (kzH20 (Pj 2) ℓ μ q r₂₀) (kzH11 (Pj 2) ℓ μ q r₁₁) x x =
      Pj 2 (fun _ => kzV q x) - kzV q (kzW ℓ (Pj 2 (fun _ => kzV q x))) := fun x => by
    rw [hL, hWH, map_zero, map_zero, sub_zero, ← hMa, hH]
  have hσ := kz_jet (Pj 2) (Pj 3) ℓ q (kzH20 (Pj 2) ℓ μ q r₂₀) (kzH11 (Pj 2) ℓ μ q r₁₁) μ
  rw [← kz_nsCoeff hμ h1 h3 (Pj 2) (Pj 3) ℓ q r₁₁ r₂₀]
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · exact AndronovWittDegenerate.orbit_stable_of_neimarkSacker hfK hxs hT hper hr hsT
      (fun ξ hξ => (hsec ξ hξ).1) hPp hPD hμ hres (fun x => (hMa _).symm.trans (hMV x))
      (fun e => (congrArg _ (hMa e)).symm.trans (hWM e)) hWV hL hS hρ₀ hTay hWH hH' hσ hl
  · exact AndronovWittDegenerate.orbit_unstable_of_neimarkSacker hfK hxs hT hper hne hr hsT hsec
      hPp hPD hμ hres (fun x => (hMa _).symm.trans (hMV x))
      (fun e => (congrArg _ (hMa e)).symm.trans (hWM e)) hWV hL hS hρ₀ hTay hWH hH' hσ hl

/-- A real matrix acts on `a + i b` by `A a + i A b`. -/
@[tmio T, powerlib_foundation] theorem map_mulVec_cx (A : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    A.map (algebraMap ℝ ℂ) *ᵥ (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) =
      fun i => ((A *ᵥ a) i : ℂ) + ((A *ᵥ b) i : ℂ) * Complex.I := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, Complex.coe_algebraMap]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`1` and `μ²` are not multipliers** when the deflated matrix `Lm = Mm − V A W` is Schur
stable: `I − Mm` is injective on `Fin n → ℝ` and `μ² I − Mm` on the complexification (an
eigenvector would have `ℓ = 0` on its real and imaginary parts, so it would be an eigenvector of
`Lm` for an eigenvalue of modulus one). -/
@[tmio T, powerlib_foundation] theorem resolvent_injective {Mm Lm : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → μ ^ k ≠ 1) {q : Cx (Fin n → ℝ)}
    {ℓ : (Fin n → ℝ) →L[ℝ] ℂ} (hℓ : ∀ e, ℓ (Mm *ᵥ e) = μ * ℓ e)
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - kzV q (Map.rotCLM μ (kzW ℓ e))) (hS : LTI.SchurStable Lm) :
    (∀ e, e - Mm *ᵥ e = 0 → e = 0) ∧
      ∀ u : Cx (Fin n → ℝ), μ ^ 2 • u - Cx.cxLin (Matrix.toLin' Mm) u = 0 → u = 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have h1 : μ ≠ 1 := fun h => hres 1 le_rfl (by norm_num) (by rw [pow_one, h])
  have h3 : μ ^ 3 ≠ 1 := hres 3 (by norm_num) le_rfl
  set M : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' Mm).toContinuousLinearMap with hMdef
  have key : ∀ u, Cx.cxFun ℓ.toLinearMap (Cx.cxLin M.toLinearMap u) =
      μ * Cx.cxFun ℓ.toLinearMap u := cxFun_cxLin (fun e => hℓ e)
  -- an eigenvector of `Lm` for an eigenvalue of modulus one is zero
  have hev : ∀ (a b : Fin n → ℝ) (ν : ℂ), ‖ν‖ = 1 →
      Lm.map (algebraMap ℝ ℂ) *ᵥ (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) =
        ν • (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) → a = 0 ∧ b = 0 := by
    intro a b ν hν he
    by_contra hab
    have hv : (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      apply hab
      constructor
      · funext i; have := congrArg Complex.re (congrFun h0 i); simpa using this
      · funext i; have := congrArg Complex.im (congrFun h0 i); simpa using this
    have := hS ν _ hv he
    rw [hν] at this
    exact lt_irrefl _ this
  -- `ℓ = 0` gives `W = 0`
  have hW0 : ∀ e, ℓ e = 0 → kzW ℓ e = 0 := fun e he => cplx_injective (by
    rw [cplx_kzW, he]; simp [Map.cplx])
  refine ⟨fun e he => ?_, fun u hu => ?_⟩
  · have hMe : Mm *ᵥ e = e := (sub_eq_zero.mp he).symm
    have hℓe : ℓ e = 0 := by
      have h := hℓ e
      rw [hMe] at h
      have : (1 - μ) * ℓ e = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h1))
    have hLe : Lm *ᵥ e = e := by rw [hL, hW0 e hℓe, map_zero, map_zero, sub_zero, hMe]
    have := hev e 0 1 (by simp) (by
      rw [map_mulVec_cx, hLe, Matrix.mulVec_zero, one_smul])
    exact this.1
  · have hMu : Cx.cxLin M.toLinearMap u = μ ^ 2 • u := (sub_eq_zero.mp hu).symm
    have hl1 : Cx.cxFun ℓ.toLinearMap u = 0 := by
      have h := key u
      rw [hMu, map_smul, smul_eq_mul] at h
      have hne : μ ^ 2 - μ ≠ 0 := by
        rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 (sub_ne_zero.mpr h1)
      have : (μ ^ 2 - μ) * Cx.cxFun ℓ.toLinearMap u = 0 := by rw [sub_mul, h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hne
    have hl2 : Cx.cxFun ℓ.toLinearMap (star u) = 0 := by
      have h := key (star u)
      rw [Cx.cxLin_star, hMu, star_smul, Complex.star_def, map_smul, smul_eq_mul, map_pow] at h
      have hne : conj μ ^ 2 - μ ≠ 0 := by
        intro h0
        apply h3
        have : μ ^ 2 * (conj μ ^ 2 - μ) = 1 - μ ^ 3 := by
          linear_combination (μ * conj μ + 1) * hμc
        rw [h0, mul_zero] at this
        exact (sub_eq_zero.mp this.symm).symm
      have : (conj μ ^ 2 - μ) * Cx.cxFun ℓ.toLinearMap (star u) = 0 := by
        rw [sub_mul, h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hne
    rw [Cx.cxFun_apply] at hl1 hl2
    simp only [Cx.star_re, Cx.star_im, map_neg, ContinuousLinearMap.coe_coe] at hl1 hl2
    have hre : ℓ u.re = 0 := by linear_combination (hl1 + hl2) / 2
    have him : ℓ u.im = 0 := by
      have : Complex.I * (2 * ℓ u.im) = 0 := by linear_combination hl1 - hl2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)).resolve_left
        two_ne_zero
    have hLre : Lm *ᵥ u.re = (μ ^ 2 • u).re := by
      rw [hL, hW0 _ hre, map_zero, map_zero, sub_zero, ← hMu]; rfl
    have hLim : Lm *ᵥ u.im = (μ ^ 2 • u).im := by
      rw [hL, hW0 _ him, map_zero, map_zero, sub_zero, ← hMu]; rfl
    have hν : ‖μ ^ 2‖ = 1 := by rw [norm_pow, hμ, one_pow]
    have := hev u.re u.im (μ ^ 2) hν (by
      rw [map_mulVec_cx, hLre, hLim]
      funext i
      simp only [Cx.smul_re, Cx.smul_im, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      conv_rhs => rw [← Complex.re_add_im (μ ^ 2)]
      ring_nf
      rw [Complex.I_sq]
      ring)
    exact Cx.ext this.1 this.2

/-- **A complex pair of critical multipliers, from the field, decided by Kuznetsov's
coefficient.** For `f` of class `C⁴`, globally `K`-Lipschitz, a nonconstant `T`-periodic orbit
`x_*`, `p = x_*(0)`, `Mm = sectionMatrix M f(p)` (`M` the monodromy) with a complex eigenvector
`q` for `μ` (`|μ| = 1`, `μᵏ ≠ 1`, `k ≤ 4`), an adjoint eigenvector `ℓ` (`ℓ(q) = 1`), and
`Lm = Mm − V A W` Schur stable: the resolvent vectors `r₁₁ = (I − Mm)⁻¹ B(q, q̄)` and
`r₂₀ = (μ² I − Mm)⁻¹ B(q, q)` exist, `B`, `C` the second and third differentials of the
Poincaré map (`Πⱼ = poincareJet f x_* T j`), and Kuznetsov's coefficient
`c₁ = ½ ⟨p, C(q, q, q̄) + 2 B(q, r₁₁) + B(q̄, r₂₀)⟩` decides: `Re(μ̄ c₁) < 0` ⇒ `Π` locally
asymptotically stable at `p` and the orbit orbitally stable and attracting, `> 0` ⇒ `Π` unstable
at `p` and the orbit orbitally unstable. The return time `τ`, the section property, `Π p = p`,
`DΠ(p) = Mm` and the third-order expansion of `Π = poincareMap τ`
(`AndronovWittDegenerateField.exists_jet_poincareMap`) are exposed, so that the verdicts on `Π`
(read on `ℝⁿ` by `euclidMap`) can be stated. -/
@[tmio T, powerlib_foundation] theorem orbit_of_neimarkSacker_resolvent_field
    (hf : ContDiff ℝ 4 f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {μ : ℂ} (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1)
    {q : Cx (Fin n → ℝ)} {ℓ : (Fin n → ℝ) →L[ℝ] ℂ}
    (hq : Cx.cxLin (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))) q = μ • q)
    (hℓ : ∀ e, ℓ (sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e) =
      μ * ℓ e) (hℓq : Cx.cxFun ℓ.toLinearMap q = 1) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
      kzV q (Map.rotCLM μ (kzW ℓ e))) (hS : LTI.SchurStable Lm) :
    ∃ τ : (Fin n → ℝ) → ℝ, ∃ r s : ℝ, 0 < r ∧ s ≤ T / 2 ∧
    (∀ ξ, ‖ξ - xs 0‖ < r → |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
    poincareMap hfK τ (xs 0) = xs 0 ∧
    HasStrictFDerivAt (poincareMap hfK τ)
      (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
        (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
    (∃ Cp ρ : ℝ, 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
      ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
        sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e -
        ∑ j ∈ Finset.Icc 2 3, poincareJet f xs T j (fun _ => e)‖ ≤ Cp * ‖e‖ ^ (3 + 1)) ∧
    ∃ r₁₁ : Fin n → ℝ, ∃ r₂₀ : Cx (Fin n → ℝ),
      Cx.ofReal r₁₁ - Cx.cxLin (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs)
        T 0) (f (xs 0)))) (Cx.ofReal r₁₁) = kzB (poincareJet f xs T 2) q (star q) ∧
      μ ^ 2 • r₂₀ - Cx.cxLin (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs)
        T 0) (f (xs 0)))) r₂₀ = kzB (poincareJet f xs T 2) q q ∧
      ((conj μ * kzCoeff (poincareJet f xs T 2) (poincareJet f xs T 3) ℓ q r₁₁ r₂₀).re < 0 →
        Map.LocalAsymptoticStable (euclidMap (poincareMap hfK τ))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
          Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t →
            Metric.infDist (x t) (range xs) < ε) ∧
        ∃ c > 0, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
          Metric.infDist (x 0) (range xs) < c →
            Tendsto (fun t => Metric.infDist (x t) (range xs)) atTop (𝓝 0)) ∧
      (0 < (conj μ * kzCoeff (poincareJet f xs T 2) (poincareJet f xs T 3) ℓ q r₁₁ r₂₀).re →
        Map.Unstable (euclidMap (poincareMap hfK τ))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (xs 0)) ∧
        ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) ∧
          ‖x 0 - xs 0‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ Metric.infDist (x t) (range xs)) := by
  obtain ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, C, ρ, hρ, hTay⟩ :=
    AndronovWittDegenerateField.exists_jet_poincareMap (N := 3) hf hfK hxs hT hper hne
      (by norm_num)
  obtain ⟨hinj₁, hinj₂⟩ := resolvent_injective hμ (fun k hk hk3 => hres k hk (by omega)) hℓ hL hS
  obtain ⟨r₁₁, r₂₀, hr₁₁, hr₂₀⟩ := exists_resolvent
    (M := (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
      (f (xs 0)))).toContinuousLinearMap) (μ := μ) (poincareJet f xs T 2) q hinj₁ hinj₂
  exact ⟨τ, r, s, hr, hsT, hsec, hPp, hPD, ⟨C, ρ, hρ, hTay⟩, r₁₁, r₂₀, hr₁₁, hr₂₀,
    orbit_of_neimarkSacker_resolvent hfK hxs hT hper hne hr hsT hsec hPp hPD hμ hres hq hℓ hℓq hL
      hS hρ hTay hr₁₁ hr₂₀⟩

end OrbitLevel

end powerlib.Periodic.NeimarkSackerResolvent
