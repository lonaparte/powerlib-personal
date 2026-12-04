import theorem.ParametricResonance.SmoothOrbitStability

/-! # The forced orbit of a smooth field driven by a multi-channel phasor source

`SmoothForcedOrbit` and `SmoothOrbitStability` take a drive `w₀ + ε d(t)` of an input in any real
normed space, harmonic to first order. A grid source is a phasor: its magnitude and its angle are
two channels, and a general oscillation source modulates both, with arbitrary relative phases (an
interharmonic, for instance, modulates them in quadrature). This file supplies the phasor drive
`d(t) = Re{ŵ e^{jωt}}`, `ŵ ∈ ℂ^U`, of an input `w ∈ ℝ^U` (`harm_drive`):
* the forced response solves `(jωI − A₀) z = ∂_wF ŵ`;
* `A₁ = D_x(∂ₓF) z + D_w(∂ₓF) ŵ`;
* the criterion `|g/2| ≶ |λ₁|` (`g = u A₁ r̄`) of `smooth_orbit_floquet_stable_vec` and
  `smooth_orbit_floquet_unstable_vec` decides the Floquet multipliers of the actual forced orbit,
  and in the stable case the orbit is exponentially stable (`smooth_orbit_exp_stable_vec`).
For a field invariant under a joint shift of an angle state and the grid angle
(`F(x + s e, w + s u) = F(x, w)`, a grid-synchronized converter), the angle component of the
source enters only through the relative response: `∂_wF u = −A₀ e`, `D_w(∂ₓF) u = −D_x(∂ₓF) e`,
and `A₁(ŵ + θ̂u, z) = A₁(ŵ, z − θ̂e)`.

Model boundary.
* `F : ℝ^X × ℝ^U → ℝ^X` (finite `X`, `U`, sup norms); drive `w₀ + ε Re{ŵ e^{jωt}}` with a complex
  amplitude `ŵ`.
* The end-to-end statements are those of `SmoothForcedOrbit` and `SmoothOrbitStability` with
  the data of `harm_drive`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2.1–§2.2 (framework
`A₁ = Σ (∂A/∂x_l) z_l + G û` with an input vector `û`); the end-to-end statements for a
multi-channel phasor input are new.

Results.
* `linCV`, `linCV_harm` — a real-linear map between input spaces applied to a complex amplitude,
  and `L Re{ŵ e^{jωt}} = Re{(L ŵ) e^{jωt}}`.
* `fderivWC`, `smA1V`, `harm_drive` — the input direction `∂_wF ŵ`, the modulation
  `A₁ = D_x(∂ₓF) z + D_w(∂ₓF) ŵ` and the first-order data of the phasor drive.
* `fderiv_shift_eq_zero`, `fderivW_shift`, `jacX_shift`, `smMwV_shift`, `fderivWC_shift`,
  `forced_shift`, `smA1V_shift` — shift-invariant fields: the angle channel acts on the relative
  response as the rate input `−jωθ̂ e`, and only the relative response enters `A₁`;
  `fderivWC_smul_ofv`, `DxC_smul_ofv` — real directions with complex amplitudes.
* `uMag`, `uAng`, `gridSrc`, `harm_gridSrc`, `forced_gridSrc`, `smA1V_gridSrc` — the grid phasor
  source `(v̂, θ̂)` and the general source form of a grid-synchronized converter:
  `(jωI − A₀) z_rel = v̂ b_V − jωθ̂ e` and `A₁ = D_x(∂ₓF) z_rel + v̂ D_V(∂ₓF)`.

Corrections.
None: an extension.

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs with a vector input.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open TwoToOne (modReal)

/-- A real-linear map between input spaces applied to a complex amplitude:
`L(Re w) + j L(Im w)`. -/
def linCV {U W : Type*} [Fintype W] (L : (W → ℝ) →L[ℝ] (U → ℝ)) (w : W → ℂ) : U → ℂ :=
  fun k => ⟨L (fun j => (w j).re) k, L (fun j => (w j).im) k⟩

/-- `L Re{w e^{jωt}} = Re{(L w) e^{jωt}}`. -/
@[tmio T, powerlib_foundation] theorem linCV_harm {U W : Type*} [Fintype W]
    (L : (W → ℝ) →L[ℝ] (U → ℝ)) (w : W → ℂ) (ω t : ℝ) :
    L (harm w ω t) = harm (linCV L w) ω t := by
  have e : harm w ω t = Real.cos (ω * t) • (fun k => (w k).re) -
      Real.sin (ω * t) • (fun k => (w k).im) := by
    funext k; simp [harm]; ring
  rw [e, map_sub, map_smul, map_smul]
  funext i
  simp [harm, linCV]
  ring

section Vec

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U]

/-- The input direction `∂_wF(q₀) ŵ` for a complex amplitude `ŵ`. -/
def fderivWC (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (w : U → ℂ) : X → ℂ :=
  linCV ((fderiv ℝ F q0).comp (ContinuousLinearMap.inr ℝ (X → ℝ) (U → ℝ))) w

/-- The modulation `A₁ = D_x(∂ₓF)(q₀) z + D_w(∂ₓF)(q₀) ŵ`. -/
def smA1V (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (w : U → ℂ)
    (z : X → ℂ) : Matrix X X ℂ :=
  DxC (smDx F q0) z + DxC (smMwV F q0) w

/-- The phasor drive `d(t) = Re{ŵ e^{jωt}}` is continuous, `2π/ω`-periodic and harmonic to first
order with `β = ∂_wF(q₀) ŵ` and `G = D_w(∂ₓF)(q₀) ŵ`. -/
@[tmio T, powerlib_foundation] theorem harm_drive (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) (w : U → ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    Continuous (harm w ω) ∧ (∀ t, harm w ω (t + 2 * Real.pi / ω) = harm w ω t) ∧
      (∀ t, fderiv ℝ F q0 (0, harm w ω t) = harm (fderivWC F q0 w) ω t) ∧
      ∀ t, smMwV F q0 (harm w ω t) = modReal (DxC (smMwV F q0) w) ω t :=
  ⟨continuous_harm w ω, harm_periodic w hω,
    linCV_harm ((fderiv ℝ F q0).comp (ContinuousLinearMap.inr ℝ (X → ℝ) (U → ℝ))) w ω,
    Dx_harm _ w ω⟩

/-! ### Fields invariant under a joint shift of a state and an input (the grid angle)

For a converter synchronized to the grid, rotating the grid angle and every angle state by the
same amount leaves the field unchanged: `F(x + s e, w + s u) = F(x, w)`. Then the angle input
enters only through the relative coordinates `z − θ̂ e`: `∂_wF u = −A₀ e`,
`D_w(∂ₓF) u = −D_x(∂ₓF) e`, the angle part of the source acts on the relative response as the
rate input `−jωθ̂ e`, and only the relative response enters `A₁`. -/

omit [DecidableEq X] in
/-- Under the joint shift invariance the derivative along `(e, u)` vanishes. -/
@[tmio T, powerlib_foundation] theorem fderiv_shift_eq_zero {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q : (X → ℝ) × (U → ℝ)} (hF : DifferentiableAt ℝ F q) : fderiv ℝ F q (e, u) = 0 := by
  have hc : HasDerivAt (fun s : ℝ => F (q + s • (e, u))) 0 0 := by
    have h : (fun s : ℝ => F (q + s • (e, u))) = fun _ => F q := funext fun s => hinv q s
    rw [h]; exact hasDerivAt_const _ _
  exact HasDerivAt.unique (HasFDerivAt.hasLineDerivAt hF.hasFDerivAt (e, u)) hc

/-- `∂_wF(q) u = −∂ₓF(q) e`. -/
@[tmio T, powerlib_foundation] theorem fderivW_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q : (X → ℝ) × (U → ℝ)} (hF : DifferentiableAt ℝ F q) :
    fderiv ℝ F q (0, u) = -(matX F q *ᵥ e) := by
  have h0 := fderiv_shift_eq_zero hinv hF
  have hsplit : ((e, u) : (X → ℝ) × (U → ℝ)) = (e, 0) + (0, u) := by ext <;> simp
  rw [hsplit, map_add] at h0
  rw [matX_mulVec]
  exact eq_neg_of_add_eq_zero_right h0

omit [DecidableEq X] in
/-- The partial Jacobian is invariant under the joint shift. -/
@[tmio T, powerlib_foundation] theorem jacX_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    (q : (X → ℝ) × (U → ℝ)) (s : ℝ) : jacX F (q + s • (e, u)) = jacX F q := by
  have hF' : F = fun q => F (q + s • (e, u)) := funext fun q => (hinv q s).symm
  have h : fderiv ℝ F q = fderiv ℝ F (q + s • (e, u)) := by
    calc fderiv ℝ F q = fderiv ℝ (fun q => F (q + s • (e, u))) q :=
          congrArg (fun G => fderiv ℝ G q) hF'
      _ = fderiv ℝ F (q + s • (e, u)) := by rw [fderiv_comp_add_right]
  simp only [jacX, h]

/-- `D_w(∂ₓF)(q₀) u = −D_x(∂ₓF)(q₀) e`. -/
@[tmio T, powerlib_foundation] theorem smMwV_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 2 F q0) : smMwV F q0 u = -smDx F q0 e := by
  have hJ : DifferentiableAt ℝ (jacX F) q0 :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const).differentiableAt
      (by norm_num)
  have hc : HasDerivAt (fun s : ℝ => jacX F (q0 + s • (e, u))) 0 0 := by
    have h : (fun s : ℝ => jacX F (q0 + s • (e, u))) = fun _ => jacX F q0 :=
      funext fun s => jacX_shift hinv q0 s
    rw [h]; exact hasDerivAt_const _ _
  have h0 : fderiv ℝ (jacX F) q0 (e, u) = 0 :=
    HasDerivAt.unique (HasFDerivAt.hasLineDerivAt hJ.hasFDerivAt (e, u)) hc
  have hsplit : ((e, u) : (X → ℝ) × (U → ℝ)) = (e, 0) + (0, u) := by ext <;> simp
  rw [hsplit, map_add] at h0
  have h1 : fderiv ℝ (jacX F) q0 (0, u) = -fderiv ℝ (jacX F) q0 (e, 0) :=
    eq_neg_of_add_eq_zero_right h0
  ext i j
  simp [smMwV, smDx, h1]

/-- The source `ŵ + θ̂ u` (an angle component `θ̂ ∈ ℂ` along `u`) has the input direction
`∂_wF ŵ − θ̂ A₀ e`. -/
@[tmio T, powerlib_foundation] theorem fderivWC_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q0 : (X → ℝ) × (U → ℝ)} (hF : DifferentiableAt ℝ F q0) (w : U → ℂ) (θ : ℂ) :
    fderivWC F q0 (w + θ • ofv u) = fderivWC F q0 w - θ • ofv (matX F q0 *ᵥ e) := by
  have hB := fderivW_shift hinv hF
  have hre : (fun k => ((w + θ • ofv u) k).re) = (fun k => (w k).re) + θ.re • u := by
    funext k; simp [ofv]
  have him : (fun k => ((w + θ • ofv u) k).im) = (fun k => (w k).im) + θ.im • u := by
    funext k; simp [ofv]
  funext i
  simp only [fderivWC, linCV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hre,
    him, map_add, map_smul, hB]
  apply Complex.ext <;> simp [ofv, linCV] <;> ring

/-- The forced response to `ŵ + θ̂ u` in relative coordinates: `(jωI − A₀) z = ∂_wF(ŵ + θ̂u)` iff
`(jωI − A₀)(z − θ̂ e) = ∂_wF ŵ − jωθ̂ e`. -/
@[tmio T, powerlib_foundation] theorem forced_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q0 : (X → ℝ) × (U → ℝ)} (hF : DifferentiableAt ℝ F q0) (w : U → ℂ) (θ : ℂ) (ω : ℝ)
    (z : X → ℂ) :
    ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 (w + θ • ofv u) ↔
      ((ω : ℂ) * I) • (z - θ • ofv e) - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ (z - θ • ofv e) =
        fderivWC F q0 w - (((ω : ℂ) * I) * θ) • ofv e := by
  rw [fderivWC_shift hinv hF, Matrix.mulVec_sub, Matrix.mulVec_smul, map_ofReal_mulVec_ofv,
    smul_sub, smul_smul]
  constructor <;> intro h
  · rw [← sub_eq_zero] at h ⊢
    rw [← h]; abel
  · rw [← sub_eq_zero] at h ⊢
    rw [← h]; abel

/-- Only the relative response enters `A₁`: `A₁(ŵ + θ̂u, z) = A₁(ŵ, z − θ̂ e)`. -/
@[tmio T, powerlib_foundation] theorem smA1V_shift {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {e : X → ℝ} {u : U → ℝ} (hinv : ∀ (q : (X → ℝ) × (U → ℝ)) (s : ℝ), F (q + s • (e, u)) = F q)
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 2 F q0) (w : U → ℂ) (θ : ℂ) (z : X → ℂ) :
    smA1V F q0 (w + θ • ofv u) z = smA1V F q0 w (z - θ • ofv e) := by
  have hM := smMwV_shift hinv hF
  have hre : (fun k => ((w + θ • ofv u) k).re) = (fun k => (w k).re) + θ.re • u := by
    funext k; simp [ofv]
  have him : (fun k => ((w + θ • ofv u) k).im) = (fun k => (w k).im) + θ.im • u := by
    funext k; simp [ofv]
  have hzre : (fun k => ((z - θ • ofv e) k).re) = (fun k => (z k).re) - θ.re • e := by
    funext k; simp [ofv]
  have hzim : (fun k => ((z - θ • ofv e) k).im) = (fun k => (z k).im) - θ.im • e := by
    funext k; simp [ofv]
  ext i j
  simp only [smA1V, DxC, Matrix.add_apply, hre, him, hzre, hzim, map_add, map_sub,
    map_smul, hM]
  apply Complex.ext <;> simp <;> ring

omit [Fintype X] [DecidableEq X] in
/-- `∂_wF (c a) = c ∂_wF a` for a real direction `a` and a complex amplitude `c`. -/
@[tmio T, powerlib_foundation] theorem fderivWC_smul_ofv (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) (c : ℂ) (a : U → ℝ) :
    fderivWC F q0 (c • ofv a) = c • ofv (fderiv ℝ F q0 (0, a)) := by
  have hre : (fun k => ((c • ofv a) k).re) = c.re • a := by funext k; simp [ofv]
  have him : (fun k => ((c • ofv a) k).im) = c.im • a := by funext k; simp [ofv]
  funext i
  simp only [fderivWC, linCV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hre,
    him, map_smul]
  apply Complex.ext <;> simp [ofv]

omit [Fintype X] [DecidableEq X] [Fintype U] in
/-- `D (c a) = c D a` for a real-linear `D` into matrices and a real direction `a`. -/
@[tmio T, powerlib_foundation] theorem DxC_smul_ofv (M : (U → ℝ) →ₗ[ℝ] Matrix X X ℝ) (c : ℂ)
    (a : U → ℝ) : DxC M (c • ofv a) = c • (M a).map (algebraMap ℝ ℂ) := by
  have hre : (fun k => ((c • ofv a) k).re) = c.re • a := by funext k; simp [ofv]
  have him : (fun k => ((c • ofv a) k).im) = c.im • a := by funext k; simp [ofv]
  ext i j
  simp only [DxC, hre, him, map_smul]
  apply Complex.ext <;> simp

end Vec

/-! ### The grid phasor source

A grid source has two channels, the magnitude and the angle. The source `(v̂, θ̂)` drives
`w₀ + ε (Re{v̂ e^{jωt}}, Re{θ̂ e^{jωt}})`. For a grid-synchronized converter (`F` invariant under
the joint rotation of its angle state `e` and the grid angle) the general form is
* `(jωI − A₀) z_rel = v̂ b_V − jωθ̂ e` for the relative response `z_rel = z − θ̂ e`;
* `A₁ = D_x(∂ₓF) z_rel + v̂ D_V(∂ₓF)`.
-/

/-- The magnitude channel `(1, 0)`. -/
def uMag : Fin 2 → ℝ := ![1, 0]
/-- The angle channel `(0, 1)`. -/
def uAng : Fin 2 → ℝ := ![0, 1]
/-- The grid source with magnitude amplitude `v̂` and angle amplitude `θ̂`. -/
def gridSrc (v θ : ℂ) : Fin 2 → ℂ := v • ofv uMag + θ • ofv uAng

@[tmio T, powerlib_foundation] theorem harm_gridSrc (v θ : ℂ) (ω t : ℝ) :
    harm (gridSrc v θ) ω t =
      ![v.re * Real.cos (ω * t) - v.im * Real.sin (ω * t),
        θ.re * Real.cos (ω * t) - θ.im * Real.sin (ω * t)] := by
  funext k; fin_cases k <;> simp [harm, gridSrc, ofv, uMag, uAng]

section Grid

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The general source form, forced response: `(jωI − A₀) z = ∂_wF(v̂, θ̂)` iff the relative
response `z − θ̂ e` solves `(jωI − A₀)(z − θ̂ e) = v̂ b_V − jωθ̂ e`. -/
@[tmio T, powerlib_foundation] theorem forced_gridSrc {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ}
    (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : DifferentiableAt ℝ F q0) (v θ : ℂ) (ω : ℝ)
    (z : X → ℂ) :
    ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 (gridSrc v θ) ↔
      ((ω : ℂ) * I) • (z - θ • ofv e) - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ (z - θ • ofv e) =
        v • ofv (fderiv ℝ F q0 (0, uMag)) - (((ω : ℂ) * I) * θ) • ofv e := by
  rw [gridSrc, forced_shift hinv hF, fderivWC_smul_ofv]

/-- The general source form, modulation: `A₁(v̂, θ̂; z) = D_x(∂ₓF)(z − θ̂ e) + v̂ D_V(∂ₓF)`. -/
@[tmio T, powerlib_foundation] theorem smA1V_gridSrc {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ}
    (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 2 F q0) (v θ : ℂ) (z : X → ℂ) :
    smA1V F q0 (gridSrc v θ) (z + θ • ofv e) =
      DxC (smDx F q0) z + v • (smMwV F q0 uMag).map (algebraMap ℝ ℂ) := by
  rw [gridSrc, smA1V_shift hinv hF, add_sub_cancel_right, smA1V, DxC_smul_ofv]

end Grid

end powerlib.ParametricResonance.ForcedOrbit
