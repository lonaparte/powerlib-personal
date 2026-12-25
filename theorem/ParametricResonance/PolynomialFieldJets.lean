import theorem.ParametricResonance.SmoothForcedOrbitThird

/-! # Jets of a polynomial vector field with an additive input

The smooth forced-orbit theorems (`ForcedOrbit.smooth_orbit_floquet_stable`,
`ForcedOrbitSecond.smooth_orbit_boundary`, `ForcedOrbitThird.smooth_orbit_boundary_third`,
`ThirdMultiplier.smooth_orbit_critical_multiplier_third`) read a field `F(x, w)` only through
nested Fréchet derivatives at `q₀ = (x₀, w₀)`: `∂ₓF(q₀)` (`ForcedOrbit.matX`), `∂_wF(q₀)`,
`D_x(∂ₓF)(q₀)` (`smDx`), `D_w(∂ₓF)(q₀)` (`smM1`), `D²F(q₀)` and `D³F(q₀)` in the forcings `h₂`, `h₃`
(`ForcedOrbitSecond.smH2`, `ForcedOrbitThird.smH3`) and `D²(∂ₓF)(q₀)`, `D³(∂ₓF)(q₀)` in the
Jacobian terms `B₂`, `B₃` (`ForcedOrbitSecond.smB2`, `ForcedOrbitThird.smB3`). This file computes
all of them for the polynomial field `F(x, w) = A x + Q(x, x) + C(x, x, x) + w e` (`polyField`;
`A` linear, `Q` bilinear, `C` trilinear, bundled continuous linear maps, not assumed symmetric):
* `F` is analytic (`contDiff_polyField`: `ContDiff ℝ ⊤`, hence `C⁵` at every point);
* at every point, `F'(q)h = A h₁ + Q(x, h₁) + Q(h₁, x) + C(h₁, x, x) + C(x, h₁, x) + C(x, x, h₁)
  + h₂ e`, `F''(q)[h, k] = Q(h₁, k₁) + Q(k₁, h₁) + symC C h₁ k₁ x`,
  `F'''(q)[h, k, l] = symC C h₁ k₁ l₁` and `F'''' = 0` (`symC` the sum over the six orders of the
  arguments), and the same for `∂ₓF` (`fderiv_polyField` … `fderiv3_jacX_polyField`);
* at `q₀ = (0, w₀)`: `∂ₓF(q₀) = A`, `∂_wF = e`, `D_x(∂ₓF)(q₀) y = Q(y, ·) + Q(·, y)`,
  `D_w(∂ₓF) = 0`, `h₂ = Q(y₁, y₁) + A₀' y₁`, `B₂ = C(y₁, y₁, ·) + C(y₁, ·, y₁) + C(·, y₁, y₁)`,
  `h₃ = C(y₁, y₁, y₁) + Q(y₁, y₂) + Q(y₂, y₁) + A₀' y₂`, `B₃ = symC C y₁ y₂ ·`
  (`y₁ = Re{z e^{jωt}}` the first-order forced response, `y₂` the second-order one).
For any field whose input direction `∂_wF` is the same at every point, the derivatives of order
`≥ 2` reduce to those of `∂ₓF`: `D^{n+2}F(q)[v, c] = D^{n+1}(∂ₓF)(q)[v] c_x`
(`iteratedFDeriv_of_input_const`; at `n = 0` with `ForcedOrbit.toMatrix_fderiv_jacX`,
`D²F(q₀)[a, c] = (D_x(∂ₓF)(q₀) a_x + a_w D_w(∂ₓF)(q₀)) c_x`), and with `D_w(∂ₓF) = 0` the matrix
of `D²(∂ₓF)(q₀)[h, h]` is the derivative of `s ↦ D_x(∂ₓF)(q₀ + s h) h_x` at `0`
(`toMatrix_fderiv2_jacX_of_line`).
The derivatives are identified along lines (`fderiv_line`: `Λ(G'(q)h)` is the derivative of
`s ↦ Λ(G(q + s h))` at `0` for every continuous linear `Λ`), one order at a time from the closed
form of the previous one at every point.

Scope.
* Generic: `F : E × ℝ → E` on a real normed space `E` for the derivatives (`ℝ^X × ℝ → ℝ^X` for
  fields with a constant input direction); `E = ℝ^X` (finite `X`,
  sup norm) for the data of the smooth forced-orbit theorems, at `q₀ = (0, w₀)` (the
  equilibrium `F(q₀) = 0` needs `w₀ e = 0`, `polyField_zero`).
* Not covered: polynomial fields of degree `≥ 4` or with input-dependent Jacobian (`D_w(∂ₓF) ≠ 0`,
  products of `w` and `x`); these enter the same theorems through further terms.

Source: the analytic hypotheses of `ForcedOrbitThird.smooth_orbit_boundary_third` left undischarged
for polynomial fields in `theorem/ParametricResonance/TwoStateCounterexample.lean` (Scope); the
Fréchet derivative of continuous multilinear maps along lines (Dieudonné, *Foundations of Modern
Analysis*, Ch. VIII); `ForcedOrbit.matX_mulVec`, `HasFDerivAt.hasLineDerivAt`,
`HasDerivAt.clm_apply`.

Results.
* `polyField`, `symC`, `contDiff_polyField`, `polyField_zero`.
* `fderiv_line` — derivatives along lines, after a continuous linear map;
  `fderiv_of_affine_line` — the second and third derivatives along a line on which the map is
  affine vanish.
* `iteratedFDeriv_of_input_const` — the derivatives of every order of fields with a constant
  input direction through those of `∂ₓF`; `toMatrix_fderiv2_jacX_of_line` — the second
  derivative of `∂ₓF` along a line (from `ForcedOrbit.toMatrix_fderiv_jacX`).
* `fderiv_polyField`, `fderiv2_polyField`, `fderiv3_polyField`, `fderiv4_polyField` — the
  derivatives of `F` at every point; `fderiv_jacX_polyField`, `fderiv2_jacX_polyField`,
  `fderiv3_jacX_polyField` — those of `∂ₓF`.
* `matX_polyField_mulVec`, `matX_polyField_zero`, `fderivW_polyField` — `∂ₓF` and `∂_wF`.
* `smDx_polyField_mulVec`, `smM1_polyField`, `smA1_polyField_apply` — the first-order data.
* `smH2_polyField`, `smB2_polyField_mulVec`, `smH3_polyField`, `smB3_polyField_mulVec` — the
  second- and third-order data.

Corrections.
None: an extension (the smooth data of polynomial fields).

Family and connection conclusions.
None: static evidence on polynomial vector fields (their derivatives).
-/

noncomputable section
namespace powerlib.ParametricResonance.PolynomialField

set_option maxSynthPendingDepth 3

open Matrix Filter Topology
open ForcedOrbit (jacX matX matX_mulVec smDx smM1 smA1 harm DxC toMatrix_fderiv_jacX)
open ForcedOrbitSecond (smK smH2 smB2)
open ForcedOrbitThird (smH3 smB3)

/-! ## Derivatives along lines -/

section Line

variable {P U W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Derivatives along lines.** If `G` is differentiable at `q` and `s ↦ Λ(G(q + s h))` has the
derivative `w` at `0` (`Λ` continuous linear), then `Λ(G'(q) h) = w`. -/
@[tmio T, powerlib_foundation] theorem fderiv_line {G : P → U} {q : P}
    (hG : DifferentiableAt ℝ G q) (Λ : U →L[ℝ] W) (h : P) {w : W}
    (hd : HasDerivAt (fun s : ℝ => Λ (G (q + s • h))) w 0) : Λ (fderiv ℝ G q h) = w := by
  have hl : HasDerivAt (fun s : ℝ => q + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q
  have h1 := (Λ.hasFDerivAt.comp q hG.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h1.unique hd

@[tmio T, powerlib_foundation] private theorem hasDerivAt_affine (a b : U) :
    HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

/-- **Higher derivatives along an affine line vanish.** If `G` is `C³` and affine on the line
`q + s h` (`G(q + s h) = a + s b` for all `s`), then `G'(q + s h) h = b`,
`G''(q + s h)[h, h] = 0` and `G'''(q + s h)[h, h, h] = 0` at every point of the line. -/
@[tmio T, powerlib_foundation] theorem fderiv_of_affine_line {G : P → U} (hG : ContDiff ℝ 3 G)
    {q h : P} {a b : U} (hl : ∀ s : ℝ, G (q + s • h) = a + s • b) (s : ℝ) :
    fderiv ℝ G (q + s • h) h = b ∧ fderiv ℝ (fderiv ℝ G) (q + s • h) h h = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (q + s • h) h h h = 0 := by
  have hd1 : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hd1.fderiv_right (by norm_num)
  have e : ∀ r u : ℝ, q + r • h + u • h = q + (r + u) • h := fun r u => by
    rw [add_smul, add_assoc]
  have h1 : ∀ r : ℝ, fderiv ℝ G (q + r • h) h = b := fun r => by
    refine (fderiv_line ((hG.differentiable (by norm_num)) _) (ContinuousLinearMap.id ℝ U) h
      ?_).trans rfl
    have hc : HasDerivAt (fun u : ℝ => a + (r + u) • b) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add r).smul_const b).const_add a
    simpa only [ContinuousLinearMap.id_apply, e, hl] using hc
  have h2 : ∀ r : ℝ, fderiv ℝ (fderiv ℝ G) (q + r • h) h h = 0 := fun r => by
    refine fderiv_line ((hd1.differentiable (by norm_num)) _)
      (ContinuousLinearMap.apply ℝ U h) h ?_
    simpa only [ContinuousLinearMap.apply_apply, e, h1] using hasDerivAt_const (0 : ℝ) b
  refine ⟨h1 s, h2 s, ?_⟩
  refine fderiv_line ((hd2.differentiable (by norm_num)) _)
    ((ContinuousLinearMap.apply ℝ U h).comp (ContinuousLinearMap.apply ℝ (P →L[ℝ] U) h)) h ?_
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, e, h2] using hasDerivAt_const (0 : ℝ) (0 : U)

end Line

/-! ## Fields with a constant input direction -/

section InputConst

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **The derivatives of a field with a constant input direction, any order.** If `∂_wF(q) = b`
at every point and `F` is `C^{n+2}` at `q`, then
`D^{n+1}(DF)(q)[v] c = D^{n+1}(∂ₓF)(q)[v] c_x`: the derivative of order `n + 2` of `F` in the
directions `v, c` is that of order `n + 1` of `∂ₓF` in the directions `v`, applied to `c_x`
(`DF(q) c = ∂ₓF(q) c_x + c_w b` at every point; `ContinuousLinearMap.iteratedFDeriv_comp_left`).
With `iteratedFDeriv_succ_apply_right` it reads, at `n = 0, 1, 2`,
`D²F(q)[a, c] = D(∂ₓF)(q)[a] c_x`, `D³F(q)[a, b', c] = D²(∂ₓF)(q)[a, b'] c_x`,
`D⁴F(q)[a, b', d, c] = D³(∂ₓF)(q)[a, b', d] c_x`. -/
@[tmio T, powerlib_foundation] theorem iteratedFDeriv_of_input_const {F : (X → ℝ) × ℝ → X → ℝ}
    {q : (X → ℝ) × ℝ} {n : ℕ} (hF : ContDiffAt ℝ (n + 2) F q) {b : X → ℝ}
    (hb : ∀ q, fderiv ℝ F q (0, 1) = b) (v : Fin (n + 1) → (X → ℝ) × ℝ) (c : (X → ℝ) × ℝ) :
    iteratedFDeriv ℝ (n + 1) (fderiv ℝ F) q v c =
      iteratedFDeriv ℝ (n + 1) (jacX F) q v c.1 := by
  set Φ : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ((X → ℝ) × ℝ →L[ℝ] (X → ℝ)) :=
    (ContinuousLinearMap.compL ℝ ((X → ℝ) × ℝ) (X → ℝ) (X → ℝ)).flip
      (ContinuousLinearMap.fst ℝ (X → ℝ) ℝ) with hΦ
  have e : fderiv ℝ F = fun q' => Φ (jacX F q') +
      (ContinuousLinearMap.snd ℝ (X → ℝ) ℝ).smulRight b := by
    funext q'
    refine ContinuousLinearMap.ext fun c' => ?_
    have ec : c' = (c'.1, 0) + c'.2 • ((0 : X → ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [ec]
    rw [map_add, map_smul, hb]
    rfl
  have hJ : ContDiffAt ℝ (n + 1) (jacX F) q :=
    (hF.fderiv_right (m := n + 1) le_rfl).clm_comp contDiffAt_const
  have e2 : iteratedFDeriv ℝ (n + 1) (fderiv ℝ F) q =
      iteratedFDeriv ℝ (n + 1) (Φ ∘ jacX F) q := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, e]
    congr 3
    funext y
    exact fderiv_add_const _
  rw [e2, Φ.iteratedFDeriv_comp_left hJ le_rfl]
  rfl

/-- **The second derivative of `∂ₓF` along a line.** If `F` is `C³`, `D_w(∂ₓF) = 0` at every
point, `D_x(∂ₓF)(q₀ + s h) c_x = D(s)` for all `s` and the entries of `D` have the derivatives
`M` at `0`, then the matrix of `D²(∂ₓF)(q₀)[h, c]` is `M`. -/
@[tmio T, powerlib_foundation] theorem toMatrix_fderiv2_jacX_of_line
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiff ℝ 3 F)
    (hM1 : ∀ q, smM1 F q = 0) (h c : (X → ℝ) × ℝ) {Dr : ℝ → Matrix X X ℝ}
    (hDr : ∀ s : ℝ, smDx F (q0 + s • h) c.1 = Dr s) {M : Matrix X X ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => Dr s i j) (M i j) 0) :
    LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (jacX F)) q0 h c : (X → ℝ) →L[ℝ] (X → ℝ)) :
      (X → ℝ) →ₗ[ℝ] (X → ℝ)) = M := by
  have hJ2 : ContDiff ℝ 1 (fderiv ℝ (jacX F)) :=
    ((hF.fderiv_right (m := 2) (by norm_num)).clm_comp contDiff_const).fderiv_right
      (by norm_num)
  ext i j
  set Λ : ((X → ℝ) × ℝ →L[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j 1)).comp
      (ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) c)) with hΛ
  have e : ∀ s : ℝ, Λ (fderiv ℝ (jacX F) (q0 + s • h)) = Dr s i j := fun s => by
    rw [← hDr s]
    have := congrFun (congrFun (toMatrix_fderiv_jacX F (q0 + s • h) c) i) j
    rw [hM1, smul_zero, add_zero, LinearMap.toMatrix'_apply] at this
    rw [← this]
    rfl
  have h1 := fderiv_line (hJ2.differentiable one_ne_zero q0) Λ h (w := M i j) (by
    simpa only [e] using hM i j)
  rw [LinearMap.toMatrix'_apply, ← h1]
  rfl

end InputConst

/-! ## The polynomial field and its derivatives -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial field `F(x, w) = A x + Q(x, x) + C(x, x, x) + w e`. -/
def polyField (A : E →L[ℝ] E) (Q : E →L[ℝ] E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (e : E) (q : E × ℝ) : E :=
  A q.1 + Q q.1 q.1 + C q.1 q.1 q.1 + q.2 • e

/-- The symmetrization `Σ_σ C(u_σ₁, u_σ₂, u_σ₃)` of a trilinear map (six terms). -/
def symC (C : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (u v w : E) : E :=
  C u v w + C u w v + C v u w + C v w u + C w u v + C w v u

variable (A : E →L[ℝ] E) (Q : E →L[ℝ] E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (e : E)

/-- The polynomial field is analytic. -/
@[tmio T, powerlib_foundation] theorem contDiff_polyField : ContDiff ℝ ⊤ (polyField A Q C e) := by
  have h1 : ContDiff ℝ ⊤ (fun q : E × ℝ => q.1) := contDiff_fst
  have hQ : ContDiff ℝ ⊤ (fun q : E × ℝ => Q q.1 q.1) :=
    ((ContinuousLinearMap.contDiff (F := E →L[ℝ] E) Q).comp h1).clm_apply h1
  have hCc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ⊤) (F := E →L[ℝ] E →L[ℝ] E) C
  have hC1 : ContDiff ℝ ⊤ (fun q : E × ℝ => C q.1) := hCc.comp h1
  have hC : ContDiff ℝ ⊤ (fun q : E × ℝ => C q.1 q.1 q.1) := (hC1.clm_apply h1).clm_apply h1
  have hw : ContDiff ℝ ⊤ (fun q : E × ℝ => q.2 • e) := contDiff_snd.smul contDiff_const
  exact ((A.contDiff.comp h1).add hQ |>.add hC).add hw

/-- `F(0, w₀) = w₀ e`. -/
@[tmio T, powerlib_foundation] theorem polyField_zero (w0 : ℝ) :
    polyField A Q C e (0, w0) = w0 • e := by
  simp [polyField]

@[tmio T, powerlib_foundation] private theorem contDiff_fderiv_polyField :
    ContDiff ℝ ⊤ (fderiv ℝ (polyField A Q C e)) :=
  (contDiff_polyField A Q C e).fderiv_right le_top

@[tmio T, powerlib_foundation] private theorem contDiff_fderiv2_polyField :
    ContDiff ℝ ⊤ (fderiv ℝ (fderiv ℝ (polyField A Q C e))) :=
  (contDiff_fderiv_polyField A Q C e).fderiv_right le_top

/-- The field along a line. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_F_line (q h : E × ℝ) :
    HasDerivAt (fun s : ℝ => polyField A Q C e (q + s • h))
      (A h.1 + Q q.1 h.1 + Q h.1 q.1 + C h.1 q.1 q.1 + C q.1 h.1 q.1 + C q.1 q.1 h.1 + h.2 • e)
      0 := by
  have hu := hasDerivAt_affine q.1 h.1
  have hA := hasDerivAt_affine (A q.1) (A h.1)
  have hQ := (hasDerivAt_affine (Q q.1) (Q h.1)).clm_apply hu
  have hC := ((hasDerivAt_affine (C q.1) (C h.1)).clm_apply hu).clm_apply hu
  have hw := hasDerivAt_affine (q.2 • e) (h.2 • e)
  convert ((hA.add hQ).add hC).add hw using 1
  · funext s
    simp only [polyField, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
      map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    module
  · simp only [zero_smul, add_zero, _root_.add_apply]
    abel

/-- **The first derivative** at every point:
`F'(q) h = A h₁ + Q(x, h₁) + Q(h₁, x) + C(h₁, x, x) + C(x, h₁, x) + C(x, x, h₁) + h₂ e`. -/
@[tmio T, powerlib_foundation] theorem fderiv_polyField (q h : E × ℝ) :
    fderiv ℝ (polyField A Q C e) q h =
      A h.1 + Q q.1 h.1 + Q h.1 q.1 + C h.1 q.1 q.1 + C q.1 h.1 q.1 + C q.1 q.1 h.1 + h.2 • e := by
  have hd := (contDiff_polyField A Q C e).differentiable (by simp) q
  simpa using fderiv_line hd (ContinuousLinearMap.id ℝ E) h (hasDerivAt_F_line A Q C e q h)

/-- The first derivative along a line. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_fderiv_line (q h k : E × ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (polyField A Q C e) (q + s • h) k)
      (Q h.1 k.1 + Q k.1 h.1 + symC C h.1 k.1 q.1) 0 := by
  have hu := hasDerivAt_affine q.1 h.1
  have h2 := hasDerivAt_affine (Q q.1 k.1) (Q h.1 k.1)
  have h3 := hasDerivAt_affine (Q k.1 q.1) (Q k.1 h.1)
  have h4 := (hasDerivAt_affine (C k.1 q.1) (C k.1 h.1)).clm_apply hu
  have h5 := (hasDerivAt_affine (C q.1 k.1) (C h.1 k.1)).clm_apply hu
  have h6 := ((hasDerivAt_affine (C q.1) (C h.1)).clm_apply hu).clm_apply
    (hasDerivAt_const (0 : ℝ) k.1)
  convert ((((((hasDerivAt_const (0 : ℝ) (A k.1)).add h2).add h3).add h4).add h5).add h6).add
    (hasDerivAt_const (0 : ℝ) (k.2 • e)) using 1
  · funext s
    simp only [fderiv_polyField, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
      _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply]
    try module
  · simp only [symC, zero_smul, add_zero, _root_.add_apply, map_zero, zero_add]
    abel

/-- **The second derivative** at every point:
`F''(q)[h, k] = Q(h₁, k₁) + Q(k₁, h₁) + Σ_σ C(h₁, k₁, x)` (`symC`). -/
@[tmio T, powerlib_foundation] theorem fderiv2_polyField (q h k : E × ℝ) :
    fderiv ℝ (fderiv ℝ (polyField A Q C e)) q h k = Q h.1 k.1 + Q k.1 h.1 + symC C h.1 k.1 q.1 := by
  have hd := (contDiff_fderiv_polyField A Q C e).differentiable (by simp) q
  simpa using fderiv_line hd (ContinuousLinearMap.apply ℝ E k) h
    (hasDerivAt_fderiv_line A Q C e q h k)

/-- The second derivative along a line. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_fderiv2_line (q h k l : E × ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ (polyField A Q C e)) (q + s • h) k l)
      (symC C h.1 k.1 l.1) 0 := by
  convert (hasDerivAt_const (0 : ℝ) (Q k.1 l.1 + Q l.1 k.1)).add
    (hasDerivAt_affine (symC C k.1 l.1 q.1) (symC C k.1 l.1 h.1)) using 1
  · funext s
    simp only [fderiv2_polyField, symC, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
      _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply]
    try module
  · simp only [symC, zero_add]
    abel

/-- **The third derivative** at every point: `F'''(q)[h, k, l] = Σ_σ C(h₁, k₁, l₁)`. -/
@[tmio T, powerlib_foundation] theorem fderiv3_polyField (q h k l : E × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (polyField A Q C e))) q h k l = symC C h.1 k.1 l.1 := by
  have hd := (contDiff_fderiv2_polyField A Q C e).differentiable (by simp) q
  simpa using fderiv_line hd ((ContinuousLinearMap.apply ℝ E l).comp
    (ContinuousLinearMap.apply ℝ ((E × ℝ) →L[ℝ] E) k)) h (hasDerivAt_fderiv2_line A Q C e q h k l)

/-- **The fourth derivative vanishes.** -/
@[tmio T, powerlib_foundation] theorem fderiv4_polyField (q : E × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (polyField A Q C e)))) q = 0 := by
  have hc : fderiv ℝ (fderiv ℝ (fderiv ℝ (polyField A Q C e))) =
      fun _ => fderiv ℝ (fderiv ℝ (fderiv ℝ (polyField A Q C e))) (0 : E × ℝ) := by
    funext p
    refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k =>
      ContinuousLinearMap.ext fun l => ?_
    rw [fderiv3_polyField, fderiv3_polyField]
  rw [hc, fderiv_const_apply]

end Generic

/-! ## The data of the smooth forced-orbit theorems -/

section Smooth

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (A : (X → ℝ) →L[ℝ] (X → ℝ)) (Q : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ))
  (C : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] (X → ℝ)) (e : X → ℝ)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem contDiff_jacX_polyField :
    ContDiff ℝ ⊤ (jacX (polyField A Q C e)) := by
  unfold jacX
  exact (contDiff_fderiv_polyField A Q C e).clm_comp contDiff_const

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem contDiff_fderiv_jacX_polyField :
    ContDiff ℝ ⊤ (fderiv ℝ (jacX (polyField A Q C e))) :=
  (contDiff_jacX_polyField A Q C e).fderiv_right le_top

omit [DecidableEq X] in
/-- The derivative of `∂ₓF` at every point:
`D(∂ₓF)(q)[h] v = Q(h₁, v) + Q(v, h₁) + Σ_σ C(h₁, v, x)`. -/
@[tmio T, powerlib_foundation] theorem fderiv_jacX_polyField (q h : (X → ℝ) × ℝ) (v : X → ℝ) :
    fderiv ℝ (jacX (polyField A Q C e)) q h v = Q h.1 v + Q v h.1 + symC C h.1 v q.1 := by
  have hd := (contDiff_jacX_polyField A Q C e).differentiable (by simp) q
  have e1 : (fun s : ℝ => ContinuousLinearMap.apply ℝ (X → ℝ) v
      (jacX (polyField A Q C e) (q + s • h))) =
      fun s => fderiv ℝ (polyField A Q C e) (q + s • h) (v, 0) := by
    funext s; simp [jacX]
  have h1 := hasDerivAt_fderiv_line A Q C e q h (v, 0)
  rw [← e1] at h1
  simpa using fderiv_line hd (ContinuousLinearMap.apply ℝ (X → ℝ) v) h h1

omit [DecidableEq X] in
/-- The second derivative of `∂ₓF` at every point: `D²(∂ₓF)(q)[h, k] v = Σ_σ C(h₁, k₁, v)`. -/
@[tmio T, powerlib_foundation] theorem fderiv2_jacX_polyField (q h k : (X → ℝ) × ℝ)
    (v : X → ℝ) :
    fderiv ℝ (fderiv ℝ (jacX (polyField A Q C e))) q h k v = symC C h.1 k.1 v := by
  have hd := (contDiff_fderiv_jacX_polyField A Q C e).differentiable (by simp) q
  have h1 : HasDerivAt (fun s : ℝ => ((ContinuousLinearMap.apply ℝ (X → ℝ) v).comp
      (ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) k))
        (fderiv ℝ (jacX (polyField A Q C e)) (q + s • h))) (symC C h.1 k.1 v) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (Q k.1 v + Q v k.1)).add
      (hasDerivAt_affine (symC C k.1 v q.1) (symC C k.1 v h.1)) using 1
    · funext s
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        fderiv_jacX_polyField, symC, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
        _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply]
      try module
    · simp only [symC, zero_add]
      abel
  simpa using fderiv_line hd _ h h1

omit [DecidableEq X] in
/-- The third derivative of `∂ₓF` vanishes. -/
@[tmio T, powerlib_foundation] theorem fderiv3_jacX_polyField (q : (X → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (jacX (polyField A Q C e)))) q = 0 := by
  have hc : fderiv ℝ (fderiv ℝ (jacX (polyField A Q C e))) =
      fun _ => fderiv ℝ (fderiv ℝ (jacX (polyField A Q C e))) (0 : (X → ℝ) × ℝ) := by
    funext p
    refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k =>
      ContinuousLinearMap.ext fun v => ?_
    rw [fderiv2_jacX_polyField, fderiv2_jacX_polyField]
  rw [hc, fderiv_const_apply]

/-- `∂ₓF(q) v = A v + Q(x, v) + Q(v, x) + C(v, x, x) + C(x, v, x) + C(x, x, v)`. -/
@[tmio T, powerlib_foundation] theorem matX_polyField_mulVec (q : (X → ℝ) × ℝ) (v : X → ℝ) :
    matX (polyField A Q C e) q *ᵥ v =
      A v + Q q.1 v + Q v q.1 + C v q.1 q.1 + C q.1 v q.1 + C q.1 q.1 v := by
  rw [matX_mulVec, fderiv_polyField]
  simp

/-- `∂ₓF(0, w₀) = A`. -/
@[tmio T, powerlib_foundation] theorem matX_polyField_zero (w0 : ℝ) :
    matX (polyField A Q C e) (0, w0) = LinearMap.toMatrix' (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [matX_polyField_mulVec, LinearMap.toMatrix'_mulVec]
  simp

omit [DecidableEq X] in
/-- `∂_wF(q) = e` at every point. -/
@[tmio T, powerlib_foundation] theorem fderivW_polyField (q : (X → ℝ) × ℝ) :
    fderiv ℝ (polyField A Q C e) q (0, 1) = e := by
  simp [fderiv_polyField]

/-- `D_x(∂ₓF)(0, w₀) y = Q(y, ·) + Q(·, y)`. -/
@[tmio T, powerlib_foundation] theorem smDx_polyField_mulVec (w0 : ℝ) (y v : X → ℝ) :
    smDx (polyField A Q C e) (0, w0) y *ᵥ v = Q y v + Q v y := by
  show LinearMap.toMatrix' ((fderiv ℝ (jacX (polyField A Q C e)) (0, w0) (y, 0) :
    (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, fderiv_jacX_polyField]
  simp [symC]

/-- `D_w(∂ₓF)(0, w₀) = 0`: the input enters additively. -/
@[tmio T, powerlib_foundation] theorem smM1_polyField (w0 : ℝ) :
    smM1 (polyField A Q C e) (0, w0) = 0 := by
  have h0 : fderiv ℝ (jacX (polyField A Q C e)) (0, w0) (0, 1) = 0 :=
    ContinuousLinearMap.ext fun v => by rw [fderiv_jacX_polyField]; simp [symC]
  simp [smM1, ForcedOrbit.smMwV, h0]

/-- The pump `A₁ = D_x(∂ₓF)(q₀) z + V̂ D_w(∂ₓF)(q₀)` in entries:
`A₁ᵢⱼ = (Q(Re z, eⱼ) + Q(eⱼ, Re z))ᵢ + j (Q(Im z, eⱼ) + Q(eⱼ, Im z))ᵢ`. -/
@[tmio T, powerlib_foundation] theorem smA1_polyField_apply (w0 Vh : ℝ) (z : X → ℂ) (i j : X) :
    smA1 (polyField A Q C e) (0, w0) Vh z i j =
      (⟨(Q (fun k => (z k).re) (Pi.single j 1) + Q (Pi.single j 1) (fun k => (z k).re)) i,
        (Q (fun k => (z k).im) (Pi.single j 1) + Q (Pi.single j 1) (fun k => (z k).im)) i⟩ :
        ℂ) := by
  have h1 : ∀ y : X → ℝ, smDx (polyField A Q C e) (0, w0) y i j =
      (Q y (Pi.single j 1) + Q (Pi.single j 1) y) i := fun y => by
    rw [← smDx_polyField_mulVec, Matrix.mulVec_single_one]
    rfl
  simp only [smA1, smM1_polyField, Matrix.map_zero _ (map_zero (algebraMap ℝ ℂ)), smul_zero,
    add_zero, DxC, h1]

omit [DecidableEq X] in
/-- `h₂ = ½ D²F(q₀)[k, k] + A₀' y₁ = Q(y₁, y₁) + A₀' y₁`, `y₁ = Re{z e^{jωt}}`. -/
@[tmio T, powerlib_foundation] theorem smH2_polyField (w0 Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (t : ℝ) :
    smH2 (polyField A Q C e) (0, w0) Vh ω A0' z t =
      Q (harm z ω t) (harm z ω t) + A0' *ᵥ harm z ω t := by
  simp only [smH2, smK, fderiv2_polyField, symC, map_zero, _root_.zero_apply,
    add_zero]
  module

/-- `B₂ = ½ D²(∂ₓF)(q₀)[k, k] = C(y₁, y₁, ·) + C(y₁, ·, y₁) + C(·, y₁, y₁)`. -/
@[tmio T, powerlib_foundation] theorem smB2_polyField_mulVec (w0 Vh ω : ℝ) (z : X → ℂ)
    (t : ℝ) (v : X → ℝ) :
    smB2 (polyField A Q C e) (0, w0) Vh ω z t *ᵥ v =
      C (harm z ω t) (harm z ω t) v + C (harm z ω t) v (harm z ω t) +
        C v (harm z ω t) (harm z ω t) := by
  simp only [smB2, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe,
    fderiv2_jacX_polyField, symC, smK]
  module

omit [DecidableEq X] in
/-- `h₃ = ⅙ D³F(q₀)[k, k, k] + D²F(q₀)[k, k₂] + A₀' y₂ = C(y₁, y₁, y₁) + Q(y₁, y₂) + Q(y₂, y₁)
+ A₀' y₂`. -/
@[tmio T, powerlib_foundation] theorem smH3_polyField (w0 Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (y₂ : ℝ → X → ℝ) (t : ℝ) :
    smH3 (polyField A Q C e) (0, w0) Vh ω A0' z y₂ t =
      C (harm z ω t) (harm z ω t) (harm z ω t) + Q (harm z ω t) (y₂ t) + Q (y₂ t) (harm z ω t) +
        A0' *ᵥ y₂ t := by
  simp only [smH3, smK, fderiv3_polyField, fderiv2_polyField, symC, map_zero,
    _root_.zero_apply, add_zero]
  module

/-- `B₃ = ⅙ D³(∂ₓF)(q₀)[k, k, k] + D²(∂ₓF)(q₀)[k, k₂] = Σ_σ C(y₁, y₂, ·)`. -/
@[tmio T, powerlib_foundation] theorem smB3_polyField_mulVec (w0 Vh ω : ℝ) (z : X → ℂ)
    (y₂ : ℝ → X → ℝ) (t : ℝ) (v : X → ℝ) :
    smB3 (polyField A Q C e) (0, w0) Vh ω z y₂ t *ᵥ v = symC C (harm z ω t) (y₂ t) v := by
  simp only [smB3, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe,
    fderiv3_jacX_polyField, _root_.zero_apply, smul_zero, zero_add,
    fderiv2_jacX_polyField, smK]

end Smooth

end powerlib.ParametricResonance.PolynomialField
