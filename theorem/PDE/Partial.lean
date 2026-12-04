import dependencies.Mathlib
import theorem.Attributes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Partial derivatives on `ℝ × ℝ` (foundation)

Calculus tools for functions `F : ℝ × ℝ → ℝ` of `(x, t)`, shared by the one-dimensional PDE
modules, and the Fréchet derivative of a map of two real variables from its partial derivatives
(used for the first-order expansion of `theorem/GridTiedConverter/GFM/VSGRow.lean`).

Scope.
* Generic calculus; nothing here describes a physical system and no model family is defined.

Source: work-sync `theory/T-pde-systems.md` §1.4.4–§1.4.5, `theory/T-telegrapher-bergeron.md`
§1.1 (the partial-derivative notation of the telegrapher equations).

Results.
* `HasPartialsWithin U Ux Ut S q`: `U` has partial derivatives `Ux`, `Ut` (in `x` and `t`) within
  `S` at `q` (a Fréchet derivative within `S`, so C¹ up to the boundary of a strip);
  `strip a b = [a, b] × ℝ`.
* `const_along_segment`: a function with partial derivatives is constant along a segment on
  which its directional derivative vanishes (characteristics).
* `dx F`, `dt F` are the partial derivatives `fderiv ℝ F p (1,0)`, `fderiv ℝ F p (0,1)`;
  `hasFDerivAt_fderiv_apply`, `differentiable_dx`, `differentiable_dt` (for `C²` functions),
  `hasDerivAt_dx_line` (`s ↦ P((v + s y)₀, t)` has the derivative `y₀ ∂ₓP`), `dx_dt_comm`
  (mixed partials commute, Mathlib `ContDiffAt.isSymmSndFDerivAt`), `fderiv_combo` (the
  directional derivative of `a·F − b·G`, on any real normed space).
* `hasFDerivAt_of_partials`: a map of `ℝ × ℝ` into any normed space, differentiable at `0`, has
  the Fréchet derivative `v ↦ v₁ a + v₂ b` built from its partial derivatives `a`, `b` there.
-/

noncomputable section
namespace powerlib.PDE
open Set

/-- `U` has partial derivatives `Ux`, `Ut` (in `x` and `t`) within `S` at `q`. -/
abbrev HasPartialsWithin (U Ux Ut : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (q : ℝ × ℝ) : Prop :=
  HasFDerivWithinAt U
    (Ux q • ContinuousLinearMap.fst ℝ ℝ ℝ + Ut q • ContinuousLinearMap.snd ℝ ℝ ℝ) S q

/-- The space-time strip `[a, b] × ℝ`. -/
def strip (a b : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ univ

/-- A function with partial derivatives is constant along a segment on which its
directional derivative vanishes. -/
@[tmio T, powerlib_foundation] theorem const_along_segment {U Ux Ut : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    {p₀ d : ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmaps : ∀ s ∈ Icc a b, p₀ + s • d ∈ S)
    (hU : ∀ s ∈ Icc a b, HasPartialsWithin U Ux Ut S (p₀ + s • d))
    (hdir : ∀ s ∈ Icc a b, Ux (p₀ + s • d) * d.1 + Ut (p₀ + s • d) * d.2 = 0) :
    U (p₀ + b • d) = U (p₀ + a • d) := by
  have hderiv : ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun s => U (p₀ + s • d)) 0 (Icc a b) s := by
    intro s hs
    have hγ : HasDerivWithinAt (fun s : ℝ => p₀ + s • d) d (Icc a b) s := by
      have := ((hasDerivAt_id s).smul_const d).const_add p₀
      simpa using this.hasDerivWithinAt
    have hU' : HasFDerivWithinAt U
        (Ux (p₀ + s • d) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ut (p₀ + s • d) • ContinuousLinearMap.snd ℝ ℝ ℝ) S (p₀ + s • d) := hU s hs
    have h := hU'.comp_hasDerivWithinAt s hγ (fun s hs => hmaps s hs)
    have h0 : (Ux (p₀ + s • d) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Ut (p₀ + s • d) • ContinuousLinearMap.snd ℝ ℝ ℝ) d = 0 := by
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      linarith [hdir s hs]
    rw [h0] at h
    exact h
  have hconst := constant_of_has_deriv_right_zero (f := fun s => U (p₀ + s • d))
    (fun s hs => (hderiv s hs).continuousWithinAt)
    (fun s hs => (hderiv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    b ⟨hab, le_rfl⟩
  exact hconst

/-- Partial derivative in `x`. -/
def dx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

/-- Partial derivative in `t`. -/
def dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

@[tmio T, powerlib_foundation] theorem hasFDerivAt_fderiv_apply {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (w p : ℝ × ℝ) :
    HasFDerivAt (fun q => fderiv ℝ F q w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ F) p)) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd.hasFDerivAt

@[tmio T, powerlib_foundation] theorem differentiable_dx {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ (dx F) := fun p => (hasFDerivAt_fderiv_apply hF (1, 0) p).differentiableAt

@[tmio T, powerlib_foundation] theorem differentiable_dt {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ (dt F) := fun p => (hasFDerivAt_fderiv_apply hF (0, 1) p).differentiableAt

/-- A function of `(x, t)` read at the component `0` of a vector `v : Fin m → ℝ`, along the line
`v + s y` at fixed `t`: the derivative is `y₀ ∂ₓP(v₀, t)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_dx_line {m : ℕ} [NeZero m] {P : ℝ × ℝ → ℝ}
    {q : (Fin m → ℝ) × ℝ} (hP : DifferentiableAt ℝ P (q.1 0, q.2)) (y : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ => P ((q.1 + s • y) 0, q.2)) (y 0 * dx P (q.1 0, q.2)) 0 := by
  have hPl : HasDerivAt _ _ (0 : ℝ) := hP.hasFDerivAt.hasLineDerivAt (y 0, 0)
  have hlin : fderiv ℝ P (q.1 0, q.2) (y 0, 0) = y 0 * dx P (q.1 0, q.2) := by
    rw [dx, show ((y 0, (0 : ℝ)) : ℝ × ℝ) = y 0 • ((1, 0) : ℝ × ℝ) by simp, map_smul,
      smul_eq_mul]
  rw [← hlin]
  convert hPl using 1; funext s; simp

/-- Mixed partials commute for `C²` functions. -/
@[tmio T, powerlib_foundation] theorem dx_dt_comm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    dx (dt F) p = dt (dx F) p := by
  unfold dx dt
  rw [(hasFDerivAt_fderiv_apply hF (0, 1) p).fderiv, (hasFDerivAt_fderiv_apply hF (1, 0) p).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)

/-- Directional derivative of `a·F − b·G`, on any real normed space. -/
@[tmio T, powerlib_foundation] theorem fderiv_combo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (a b : ℝ) (w p : E) :
    fderiv ℝ (fun q => a * F q - b * G q) p w = a * fderiv ℝ F p w - b * fderiv ℝ G p w := by
  rw [fderiv_fun_sub ((hF p).const_mul a) ((hG p).const_mul b), fderiv_const_mul (hF p),
    fderiv_const_mul (hG p)]
  simp

/-- A map of two real variables (any normed codomain) differentiable at `0`, with partial
derivatives `a` and `b` there, has the Fréchet derivative `v ↦ v₁ a + v₂ b`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_of_partials {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ × ℝ → W} {a b : W} (hd : DifferentiableAt ℝ f 0)
    (ha : HasDerivAt (fun t : ℝ => f (t, 0)) a 0) (hb : HasDerivAt (fun t : ℝ => f (0, t)) b 0) :
    HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) 0 := by
  have h := hd.hasFDerivAt
  have l1 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have l2 : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id (0 : ℝ))
  have h' : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ), (0 : ℝ)) := by
    rw [Prod.mk_zero_zero]; exact h
  have e1 : fderiv ℝ f 0 (1, 0) = a :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (0 : ℝ) h' l1).unique ha
  have e2 : fderiv ℝ f 0 (0, 1) = b :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0, t) : ℝ × ℝ)) (0 : ℝ) h' l2).unique hb
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hv]
  simp only [map_add, map_smul, e1, e2]
  simp

end powerlib.PDE
