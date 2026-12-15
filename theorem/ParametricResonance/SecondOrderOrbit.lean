import theorem.ParametricResonance.SecondOrderSimple
import theorem.ParametricResonance.SmoothForcedOrbitVec

/-! # From the forced orbit to the modal second-order coefficient

`SecondOrderAveraging` and `SecondOrderSimple` treat a modal system
`Λ + εM(t) + ε²N(t) + ε³R(t)` whose coefficients are given trigonometric sums (`Data`, `pump`).
This module derives that system from a forced orbit. First, the constant real-to-complex modal
change `L · R` (`L A₀c R = Λ`) takes the physical variational matrix `BlockAveraging.physJ`,
`A₀c + ε(A₀' + Re{A₁e^{jωt}}) + ε²R_ε(t)` with `R_ε = N + εR₃`, to `pump` with `A' = L A₀' R`,
`Ã = L A₁ R`, `B̃ = L Ā₁ R` and second-order harmonics `L n_b R` (`physJ_pump`, `modalPump`), and
its fundamental matrices to modal ones with the same multipliers (`modal_hasDerivAt`,
`physJ_modal`); a simple mode of the physical system then has the multiplier
`e^{T(λ_m + εA'_mm + ε²N̂_mm)} + O(ε³)` (`physJ_simple`). Second, for a smooth field the forced
orbit is `εy_p + ε²x₂ + O(ε³)`, with `x₂` the periodic solution of a linear forced equation
(`orbit_x2`, `orbit_second`), and its variational matrix is
`A₀ + ε(D_x y_p + D_u) + ε²N₂ + O(ε³)` with `N₂` built from `x₂` and the second and third
derivatives of the field (`orbit_jacobian_second`). Third, for a phasor drive
`d = Re{ŵ e^{jωt}}` the forcing `h₂`, the second-order orbit `x₂` and `N₂` are trigonometric
polynomials with the harmonics `0`, `±1`, `±2` and explicit coefficients (`orbitH2_harm`,
`orbit_x2_harm`, `orbitN2_harm`), so the variational matrix of the forced orbit is `physJ` with
an explicit harmonic `ε²` term (`orbit_physJ_second`), and the second-order coefficient of a
simple mode is in closed form (`orbit_simple`).

Model boundary.
* Physical system: `physJ` on a finite state space `X`; complex modal coordinates `L`, `R` with
  `L R = I`, `R L = I`, `L A₀c R = diag λ`; `ω > 0`, `T = 2π/ω`. The `ε²` remainder is
  `R_ε(t) = N(t) + εR₃(ε, t)` with a harmonic sum `N(t) = Σ_b e^{jf_bωt} n_b` (complex `n_b`, the
  sum real) and `‖R₃‖ ≤ C_R`, `R_ε` continuous, for `ε ∈ (0, ε₁]`. For `physJ_simple` the modal
  index type is `Unit ⊕ Z` and the mode `m = inl ()` is simple, `e^{Tλ_z} ≠ e^{Tλ_m}`.
* Field: `F : ℝ^X × W → ℝ^X` with `F(q₀) = 0`, `C³` at `q₀` for the orbit (`orbit_second`) and
  `C⁴` for the variational matrix (`orbit_jacobian_second`); drive `w₀ + εd(t)` with `d`
  continuous and `T`-periodic, state perturbation `εA₀'`; `M⁻¹` inverts `I − e^{TA₀}`
  (`A₀ = ∂ₓF(q₀)` has no Floquet multiplier `1`). `y_p` is the periodic first-order response,
  `y_p' = A₀y_p + ∂_wF(q₀)d`. The harmonic decomposition and the end-to-end statements
  (`orbit_physJ_second`, `orbit_simple`) take `W = ℝ^U` and the phasor drive
  `d = Re{ŵ e^{jωt}}` (`harm_drive`), so `y_p = Re{z e^{jωt}}` with `(jωI − A₀) z = ∂_wF ŵ`
  (`smooth_link_vec`), the setting of `AnglePump`.
* The second-order term: `x₂ = green A₀ M⁻¹ T h₂` with
  `h₂ = ½D²F(q₀)[(y_p, d), (y_p, d)] + A₀'y_p` (`orbitH2`). It is `T`-periodic, solves
  `x₂' = A₀x₂ + h₂` and `A₀∫₀ᵀx₂ = −∫₀ᵀh₂` (`orbit_x2`), and it is the second-order Taylor
  coefficient of the orbit: `‖y − εy_p − ε²x₂‖ ≤ Cε³` uniformly in `t` (`orbit_second`). The
  coefficient `N₂ = D(∂ₓF)(q₀)[(x₂, 0)] + ½D²(∂ₓF)(q₀)[(y_p, d), (y_p, d)]` (`orbitN2`) is the
  `ε²` term of the variational matrix, so `R_ε = N₂ + O(ε)` (`orbit_jacobian_second`).
* Harmonic decomposition for the phasor drive: `(y_p, d) = cos(ωt) a − sin(ωt) b` with
  `a + jb = (z, ŵ)` (`pairRe`, `pairIm`, `harm_pair`), and a bilinear term splits into a mean and
  a second harmonic (`bilin_cos_sin`). So `h₂ = h̄₂ + Re{A₀'z e^{jωt}} + Re{ĥ₂ e^{2jωt}}` with
  `h̄₂ = ¼(D²F[a, a] + D²F[b, b]) = ¼ Re D²F[(z, ŵ), (z̄, ŵ̄)]` (`h2Mean`) and
  `ĥ₂ = ¼D²F[(z, ŵ), (z, ŵ)]` (`h2Second`, `orbitH2_harm`); `x₂ = x̄₂ + Re{x₂,₁e^{jωt}} +
  Re{x₂,₂e^{2jωt}}` with `x̄₂ = −A₀⁻¹h̄₂`, `x₂,₁ = (jωI − A₀)⁻¹A₀'z`, `x₂,₂ = (2jωI − A₀)⁻¹ĥ₂`
  (`x2Mean`, `x2First`, `x2Second`, `orbit_x2_harm`); the resolvents at `jkω` exist for every
  integer `k` because `I − e^{TA₀}` is invertible (`isUnit_det_resolvent_int`,
  `isUnit_det_of_exp`). Then `N₂ = N̄₂ + Re{D_x(∂ₓF)x₂,₁ e^{jωt}} + Re{N₂,₂e^{2jωt}}` with
  `N̄₂ = D(∂ₓF)[(x̄₂, 0)] + ¼ Re D²(∂ₓF)[(z, ŵ), (z̄, ŵ̄)]` (`n2Mean`) and
  `N₂,₂ = D_x(∂ₓF)x₂,₂ + ¼D²(∂ₓF)[(z, ŵ), (z, ŵ)]` (`n2Second`, `orbitN2_harm`); as a harmonic
  sum with the numbers `0, 1, −1, 2, −2` (`twoHarmFreq`) and the coefficients `n2Coef`
  (`orbitN2_trig`, `map_twoHarm`).
* The second-order coefficient of a simple mode is `N̂_mm = s₂(m) + δ(m) + (L N̄ R)_mm`
  (`pump_Nhat_diag`), with `N̄ = Σ_{f_b = 0} n_b` the mean of the `ε²` term. For the forced orbit
  `N̄ = N̄₂` in closed form (`orbit_simple`): it needs only the resolvent at `0` (`A₀⁻¹`); the
  resolvents at `±jω`, `±2jω` enter only the harmonics `±1`, `±2` of `N₂`, which reach the
  off-diagonal entries of `N̂` used at a tongue tip (`SecondOrderOrbitTip`).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`, "`A₁` 部分"); technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07)
§2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}` along the forced trajectory,
`A₁ = Σ (∂A/∂x_l) z_l + G û`); `gfm5_scripts/frame.py` `analyse_pair`.

Results.
* The physical system in modal coordinates: `trig_conj`, `physJ_pump`, `modal_hasDerivAt`,
  `modalPump`, `physJ_modal`; `physJ_simple` (a simple mode of `physJ` at second order).
* Harmonics up to the second: `twoHarmFreq`, `twoHarmCoef`, `map_twoHarm`, `sum_twoHarmFreq`.
* Taylor expansion to second order: `cubic_remainder_of_ball` (a map with a Lipschitz second
  derivative on a ball agrees with its quadratic Taylor polynomial up to `K‖h‖³`, `K` from the
  radii and the Lipschitz constant), `cubic_remainder` (its case of a `C³` map), `exists_bound₂`,
  `norm_taylor2_rest_le`, `taylor2_split`,
  `bilin_cos_sin`.
* The forced orbit to second order: `orbitH2`, `continuous_orbitH2`, `orbitH2_periodic`,
  `orbit_x2`, `smNV_sub_orbitH2`, `norm_orbitH2_le`, `orbit_second_family` (fields `F_p`,
  `p ∈ S`, with one radius and one Lipschitz constant of `DF_p`, `D(∂ₓF_p)`, `D²F_p` on the balls
  around `q₀(p)`, one Green bound and bounds on `DF_p(q₀(p))`, `D²F_p(q₀(p))`,
  `D(∂ₓF_p)(q₀(p))`, `A₀'`, `y_p`: one `c, C, ε₁` for all `p`), `orbit_second` (its case of a
  constant family). `orbit_x2` has no constants, so it holds at each `p` of a family.
* The variational matrix to second order: `orbitN2`, `smJV_sub_orbitN2`,
  `orbit_jacobian_second_family` (in addition a Lipschitz `D²(∂ₓF_p)` and a bound on
  `D²(∂ₓF_p)(q₀(p))`), `orbit_jacobian_second`.
* Resolvents at the harmonics: `isUnit_det_resolvent`, `isUnit_det_resolvent_int`,
  `isUnit_det_of_exp`, `resolvent_mulVec`.
* The harmonic decomposition for a phasor drive: `harm_eq`, `mulVec_harm`, `harm_ofv`,
  `modReal_ofReal`, `harm_two_periodic`, `pairRe`, `pairIm`, `harm_pair`, `h2Mean`, `h2Second`,
  `orbitH2_harm`, `x2Mean`, `x2First`, `x2Second`, `orbit_x2_harm`, `d2J`, `n2Mean`,
  `n2Second`, `n2Coef`, `orbitN2_eq`, `d2J_cos_sin`, `orbitN2_harm`, `orbitN2_trig`.
* End to end: `norm_harm_le`, `orbit_physJ_second_family` (one `c, ε₁, C_R` for a family of
  fields with the data of `orbit_jacobian_second_family` and a bound on `z(p)`),
  `orbit_physJ_second` (the variational matrix of the forced orbit is `physJ` with
  `R_ε = N₂ + εR₃`, `N₂` the harmonic sum `n2Coef`), `orbit_simple`
  (`N̂_mm = s₂(m) + δ(m) + (L N̄₂ R)_mm` with `N̄₂ = n2Mean` for a simple mode of the forced
  orbit of a `C⁴` field).

Corrections.
* Five-types §1.3 and conclusion 4, `χ = ε₁² Re s₂/σ`: for the variational matrix of a forced
  orbit the second-order diagonal coefficient is `s₂(m) + δ(m) + (L N̄₂ R)_mm`, where
  `N̄₂ = D(∂ₓF)[(x̄₂, 0)] + ¼ Re D²(∂ₓF)[(z, ŵ), (z̄, ŵ̄)]`, `x̄₂ = −A₀⁻¹h̄₂`,
  `h̄₂ = ¼ Re D²F[(z, ŵ), (z̄, ŵ̄)]` (`n2Mean`; the factor is `¼`: `½` from the Taylor term
  times `½` from the mean of `cos²` and `sin²`): it needs the mean of the second-order orbit and
  the third derivatives of the field, which `frame.py`'s `s₂` (the `A₁` part) omits
  (`orbit_simple`; `SecondOrderAveraging` Corrections for the tip coefficient `c = σ₂ + Re κ₂`).

Family and connection conclusions.
* None: generic statements about smooth periodically forced fields and modulated linear systems;
  no model family.
-/

noncomputable section

namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (physJ)
open TwoToOne (modReal)

section Physical

variable {X ι β : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
/-- A constant change of coordinates `L · R` acts harmonic by harmonic. -/
@[tmio T, powerlib_foundation] theorem trig_conj (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    (K : Finset β) (f : β → ℤ) (c : β → Matrix X X ℂ) (ω t : ℝ) :
    L * trig K f c ω t * R = trig K f (fun b => L * c b * R) ω t := by
  simp only [trig, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq X] [Fintype ι] in
/-- **The physical system in complex modal coordinates.** If `L A₀c R = Λ` and the physical
`ε²` remainder is `R_ε(t) = N(t) + ε R₃(t)` with a harmonic sum `N(t) = Σ_b e^{j f_b ω t} n_b`,
then `L · physJ · R` is the modal system `pump` with `A' = L A₀' R`, `Ã = L A₁ R`,
`B̃ = L Ā₁ R`, the second-order harmonics `L n_b R` and the remainder `L R₃ R`. -/
@[tmio T, powerlib_foundation] theorem physJ_pump (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    {A0c : Matrix X X ℝ} {lam : ι → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) (ω : ℝ)
    (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix X X ℂ) (R₃ : ℝ → Matrix X X ℂ) {ε t : ℝ}
    (hRm : (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) :
    L * (physJ A0c A0' A1 Rm ω ε t).map (algebraMap ℝ ℂ) * R =
      (pump lam (L * A0'.map (algebraMap ℝ ℂ) * R) (L * A1 * R)
        (L * A1.map (starRingEnd ℂ) * R) ω K₂ f₂ (fun b => L * n b * R)).sys ε
        (fun s => L * R₃ s * R) t := by
  have h1 : (physJ A0c A0' A1 Rm ω ε t).map (algebraMap ℝ ℂ) = A0c.map (algebraMap ℝ ℂ) +
      (ε : ℂ) • (A0'.map (algebraMap ℝ ℂ) + (modReal A1 ω t).map (algebraMap ℝ ℂ)) +
      (ε : ℂ) ^ 2 • (Rm ε t).map (algebraMap ℝ ℂ) := by
    ext i j; simp [physJ]
  rw [h1, hRm, CombinationAveraging.map_modReal, CombinationAveraging.conj_exp_mul_I]
  simp only [Data.sys, pump_M, Data.N, SecondOrderShift.harmonic, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hΛ, trig_conj]
  simp only [pump]
  module

omit [DecidableEq ι] in
/-- The complex modal image `L Φ(t) R` of a real fundamental matrix `Φ' = J Φ` solves
`(LΦR)' = (L J R)(L Φ R)` when `R L = I`. -/
@[tmio T, powerlib_foundation] theorem modal_hasDerivAt (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    (hRL : R * L = 1) {J Φ : ℝ → Matrix X X ℝ} {t : ℝ} (hΦ : HasDerivAt Φ (J t * Φ t) t) :
    HasDerivAt (fun s => L * (Φ s).map (algebraMap ℝ ℂ) * R)
      (L * (J t).map (algebraMap ℝ ℂ) * R * (L * (Φ t).map (algebraMap ℝ ℂ) * R)) t := by
  let T : Matrix X X ℝ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun M => L * M.map (algebraMap ℝ ℂ) * R
      map_add' := fun M N => by
        simp only [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        have e : (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) :=
          Linear.complexify_smul c M
        simp only [e, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        exact Complex.coe_smul c _ }
  have h := (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt t hΦ
  have e : LinearMap.toContinuousLinearMap T (J t * Φ t) =
      L * (J t).map (algebraMap ℝ ℂ) * R * (L * (Φ t).map (algebraMap ℝ ℂ) * R) := by
    change L * (J t * Φ t).map (algebraMap ℝ ℂ) * R = _
    rw [Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R L, hRL, Matrix.one_mul]
  exact h.congr_deriv e

/-- The modal data `pump` of `L · physJ · R` (`physJ_pump`): `A' = L A₀' R`, `Ã = L A₁ R`,
`B̃ = L Ā₁ R` and the second-order harmonics `L n_b R`. -/
def modalPump (L : Matrix ι X ℂ) (R : Matrix X ι ℂ) (lam : ι → ℂ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (ω : ℝ) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix X X ℂ) :
    Data ι (Fin 3) β :=
  pump lam (L * A0'.map (algebraMap ℝ ℂ) * R) (L * A1 * R) (L * A1.map (starRingEnd ℂ) * R) ω
    K₂ f₂ (fun b => L * n b * R)

/-- **The physical system in modal coordinates, at one `ε`.** If `L A₀c R = Λ`, `L R = I`,
`R L = I` and the `ε²` remainder is `R_ε = N + εR₃` with `N` a harmonic sum and `R_ε`
continuous, then `Y = L Φ R` (`Φ` the fundamental matrix of `physJ`) has `Y(0) = I`, solves the
modal system `modalPump` with remainder `L R₃ R` (`physJ_pump`, `modal_hasDerivAt`), and the
monodromy `Φ(T)` and `Y(T)` have the same eigenvalues. -/
@[tmio T, powerlib_foundation] theorem physJ_modal (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ} {lam : ι → ℂ}
    (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (ω : ℝ) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix X X ℂ)
    {Rm : ℝ → ℝ → Matrix X X ℝ} {ε : ℝ} (hRc : Continuous (Rm ε)) {R₃ : ℝ → Matrix X X ℂ}
    (hRm : ∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ t) (T : ℝ) :
    ∃ Y : ℝ → Matrix ι ι ℂ, Y 0 = 1 ∧
      (∀ t, HasDerivAt Y ((modalPump L R lam A0' A1 ω K₂ f₂ n).sys ε
        (fun s => L * R₃ s * R) t * Y t) t) ∧
      ∀ μ : ℂ, (∃ v : X → ℂ, v ≠ 0 ∧
          (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v =
            μ • v) ↔
        ∃ v : ι → ℂ, v ≠ 0 ∧ Y T *ᵥ v = μ • v := by
  have hJc : Continuous (physJ A0c A0' A1 Rm ω ε) := by
    show Continuous fun t => A0c + ε • (A0' + modReal A1 ω t) + ε ^ 2 • Rm ε t
    exact (continuous_const.add ((continuous_const.add
      (TwoToOne.continuous_modReal A1 ω)).const_smul ε)).add (hRc.const_smul (ε ^ 2))
  set Y : ℝ → Matrix ι ι ℂ := fun s =>
    L * (Periodic.transition (physJ A0c A0' A1 Rm ω ε) s 0).map (algebraMap ℝ ℂ) * R with hYd
  refine ⟨Y, by simp [hYd, LinearSystems.stateTransitionMatrix_self, hLR], fun t => ?_,
    fun μ => ?_⟩
  · have h1 := modal_hasDerivAt L R hRL (Dynamics.stm_hasDerivAt hJc t 0)
    rwa [physJ_pump L R hΛ A0' A1 Rm ω K₂ f₂ n R₃ (hRm t)] at h1
  have hYT : Y T = L * (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) T 0).map
      (algebraMap ℝ ℂ) * R := by
    simp only [hYd, Periodic.monodromy, zero_add]
  rw [hYT]
  set Mo := (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) T 0).map (algebraMap ℝ ℂ)
  constructor
  · rintro ⟨w, hw, hμw⟩
    refine ⟨L *ᵥ w, fun h0 => hw ?_, ?_⟩
    · rw [← one_mulVec w, ← hRL, ← mulVec_mulVec, h0, mulVec_zero]
    · rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRL, Matrix.mul_one,
        ← mulVec_mulVec, hμw, mulVec_smul]
  · rintro ⟨v, hv, hμv⟩
    refine ⟨R *ᵥ v, fun h0 => hv ?_, ?_⟩
    · rw [← one_mulVec v, ← hLR, ← mulVec_mulVec, h0, mulVec_zero]
    · calc Mo *ᵥ (R *ᵥ v) = R *ᵥ ((L * Mo * R) *ᵥ v) := by
            rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL,
              Matrix.one_mul]
        _ = μ • (R *ᵥ v) := by rw [hμv, mulVec_smul]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **A simple mode of the physical system at second order.** Complex modal coordinates
`L A₀c R = diag λ` (`L R = I`, `R L = I`) with the mode `m = inl ()` simple
(`e^{Tλ_z} ≠ e^{Tλ_m}`, `T = 2π/ω`), and the physical `ε²` remainder
`R_ε(t) = N(t) + ε R₃(t)` with a harmonic sum `N` and `‖R₃‖ ≤ C_R`. Then for all small `ε > 0`
the monodromy of `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)` has a multiplier within `K_μ ε³` of
`e^{T(λ_m + ε A'_mm + ε² ν₂)}` with `A' = L A₀' R` and
`ν₂ = s₂(m) + δ(m) + (L N̄ R)_mm`, `N̄ = Σ_{f_b = 0} n_b` the mean of `N`
(`pump_Nhat_diag`); every multiplier within `r` of `e^{Tλ_m}` is that close to it. -/
@[tmio T, powerlib_foundation] theorem physJ_simple (L : Matrix (Unit ⊕ Z) X ℂ)
    (R : Matrix X (Unit ⊕ Z) ℂ) (hLR : L * R = 1) (hRL : R * L = 1) {A0c : Matrix X X ℝ}
    {lam : Unit ⊕ Z → ℂ} (hΛ : L * A0c.map (algebraMap ℝ ℂ) * R = diagonal lam) {ω : ℝ}
    (hω : 0 < ω) (hnr : ∀ z, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z)) ≠
      cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ())))
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (K₂ : Finset β) (f₂ : β → ℤ)
    (n : β → Matrix X X ℂ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (CR : ℝ) :
    ∃ Kμ r : ℝ, 0 < r ∧ ∀ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → ℝ → Matrix X X ℂ),
    (∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (Rm ε)) →
    (∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t,
      (Rm ε t).map (algebraMap ℝ ℂ) = trig K₂ f₂ n ω t + (ε : ℂ) • R₃ ε t) →
    (∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₃ ε t‖ ≤ CR) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) +
          ε * (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * A1 * R) (L * A1.map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            detuneShift lam (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) +
            ∑ b ∈ K₂, if f₂ b = 0 then (L * n b * R) (Sum.inl ()) (Sum.inl ()) else 0)))‖ ≤
          Kμ * ε ^ 3) ∧
      ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))‖ ≤ r →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) +
          ε * (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * A1 * R) (L * A1.map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            detuneShift lam (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) +
            ∑ b ∈ K₂, if f₂ b = 0 then (L * n b * R) (Sum.inl ()) (Sum.inl ()) else 0)))‖ ≤
          Kμ * ε ^ 3 := by
  obtain ⟨Kμ, r, hr, h⟩ := (modalPump L R lam A0' A1 ω K₂ f₂ n).simple_mode hω hnr
    (‖L‖ * CR * ‖R‖)
  rw [modalPump, pump_Mhat_diag _ _ _ _ hω.ne', pump_Nhat_diag _ _ _ _ hω.ne'] at h
  refine ⟨Kμ, r, hr, fun Rm R₃ hRc hRm hR₃ => ?_⟩
  filter_upwards [h, Ioc_mem_nhdsGT hε₁] with ε hε ⟨hε0, hε1⟩
  obtain ⟨Y, hY0, hY, hiff⟩ := physJ_modal L R hLR hRL hΛ A0' A1 ω K₂ f₂ n (hRc ε hε0 hε1)
    (hRm ε hε0 hε1) (2 * Real.pi / ω)
  have hRb : ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖L * R₃ ε t * R‖ ≤ ‖L‖ * CR * ‖R‖ := fun t _ =>
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hR₃ ε hε0 hε1 t)
        (norm_nonneg _))) (norm_nonneg _))
  obtain ⟨h1, h2⟩ := hε _ hRb Y hY0 hY
  refine ⟨?_, fun μ w hw hμw hμr => ?_⟩
  · obtain ⟨μ, v, hv, hμv, hμ⟩ := h1
    obtain ⟨w, hw, hμw⟩ := (hiff μ).2 ⟨v, hv, hμv⟩
    exact ⟨μ, w, hw, hμw, hμ⟩
  · obtain ⟨v, hv, hμv⟩ := (hiff μ).1 ⟨w, hw, hμw⟩
    exact h2 μ v hv hμv hμr

end Physical

/-! ### Real matrices with harmonics up to the second -/

section TwoHarm

variable {X : Type*}

/-- The harmonic numbers `0, 1, −1, 2, −2` of a real matrix with harmonics up to the second. -/
def twoHarmFreq : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The complex harmonic coefficients `(M₀, ½P₁, ½P̄₁, ½P₂, ½P̄₂)` of
`M₀ + Re{P₁ e^{jωt}} + Re{P₂ e^{2jωt}}`. -/
def twoHarmCoef (M₀ : Matrix X X ℝ) (P₁ P₂ : Matrix X X ℂ) : Fin 5 → Matrix X X ℂ :=
  ![M₀.map (algebraMap ℝ ℂ), (1 / 2 : ℂ) • P₁, (1 / 2 : ℂ) • P₁.map (starRingEnd ℂ),
    (1 / 2 : ℂ) • P₂, (1 / 2 : ℂ) • P₂.map (starRingEnd ℂ)]

/-- `M₀ + Re{P₁ e^{jωt}} + Re{P₂ e^{2jωt}}` as the harmonic sum `trig` with the harmonic numbers
`twoHarmFreq` and the coefficients `twoHarmCoef`. -/
@[tmio T, powerlib_foundation] theorem map_twoHarm (M₀ : Matrix X X ℝ) (P₁ P₂ : Matrix X X ℂ)
    (ω t : ℝ) : (M₀ + modReal P₁ ω t + modReal P₂ (2 * ω) t).map (algebraMap ℝ ℂ) =
      trig Finset.univ twoHarmFreq (twoHarmCoef M₀ P₁ P₂) ω t := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    CombinationAveraging.map_modReal, CombinationAveraging.map_modReal,
    CombinationAveraging.conj_exp_mul_I, CombinationAveraging.conj_exp_mul_I]
  simp only [trig, Fin.sum_univ_five, twoHarmFreq, twoHarmCoef, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  have e0 : cexp (((((0 : ℤ) : ℝ) * ω * t : ℝ) : ℂ) * I) = 1 := by simp
  have e1 : cexp (((((1 : ℤ) : ℝ) * ω * t : ℝ) : ℂ) * I) = cexp (((ω * t : ℝ) : ℂ) * I) := by
    push_cast; ring_nf
  have e2 : cexp (((((-1 : ℤ) : ℝ) * ω * t : ℝ) : ℂ) * I) =
      cexp (-(((ω * t : ℝ) : ℂ) * I)) := by
    push_cast; ring_nf
  have e3 : cexp (((((2 : ℤ) : ℝ) * ω * t : ℝ) : ℂ) * I) =
      cexp (((2 * ω * t : ℝ) : ℂ) * I) := by
    push_cast; ring_nf
  have e4 : cexp (((((-2 : ℤ) : ℝ) * ω * t : ℝ) : ℂ) * I) =
      cexp (-(((2 * ω * t : ℝ) : ℂ) * I)) := by
    push_cast; ring_nf
  rw [e0, e1, e2, e3, e4]
  module

/-- Only the harmonic number `0` of `twoHarmFreq` is the mean. -/
@[tmio T, powerlib_foundation] theorem sum_twoHarmFreq (g : Fin 5 → ℂ) :
    (∑ b ∈ Finset.univ, if twoHarmFreq b = 0 then g b else 0) = g 0 := by
  simp [Fin.sum_univ_five, twoHarmFreq]

end TwoHarm

end powerlib.ParametricResonance.SecondOrderAveraging

namespace powerlib.ParametricResonance.ForcedOrbit

open Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open BlockAveraging (expS)

section Cubic

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The cubic Taylor remainder from ball data.** If `G` is differentiable on the ball of
radius `R₀` about `q₀` and `DG` has there, on the ball of radius `R₁`, a `K₁`-Lipschitz derivative,
then `G` agrees with `G(q₀) + DG(q₀)h + ½D²G(q₀)[h, h]` up to `K₁‖h‖³` for `‖h‖ ≤ min R₀ R₁`.
The constant depends on `G` only through `R₀`, `R₁`, `K₁`. -/
@[tmio T, powerlib_foundation] theorem cubic_remainder_of_ball {G : P → V} {q0 : P}
    {R0 R1 K1 : ℝ} (hd0 : ∀ q ∈ closedBall q0 R0, HasFDerivAt G (fderiv ℝ G q) q) (hK1 : 0 ≤ K1)
    (hd1 : ∀ q ∈ closedBall q0 R1, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) q) q)
    (hl1 : ∀ q ∈ closedBall q0 R1, ∀ q' ∈ closedBall q0 R1,
      ‖fderiv ℝ (fderiv ℝ G) q - fderiv ℝ (fderiv ℝ G) q'‖ ≤ K1 * ‖q - q'‖) (h : P)
    (hh : ‖h‖ ≤ min R0 R1) :
    ‖G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h h‖ ≤
      K1 * ‖h‖ ^ 3 := by
  set B := fderiv ℝ (fderiv ℝ G) q0 with hB
  set φ : ℝ → V := fun s => G (q0 + s • h) - s • fderiv ℝ G q0 h - (s ^ 2 / 2) • B h h
    with hφ
  set φ' : ℝ → V := fun s => fderiv ℝ G (q0 + s • h) h - fderiv ℝ G q0 h - s • B h h
    with hφ'
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Icc 0 1) s := by
    intro s hs
    have hq : q0 + s • h ∈ closedBall q0 R0 := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ R0 := by rw [one_mul]; exact hh.trans (min_le_left _ _)
    have h1 : HasDerivAt (fun s : ℝ => q0 + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add q0
    have h2 := (hd0 _ hq).comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
    have h4 := (h2.sub ((hasDerivAt_id s).smul_const (fderiv ℝ G q0 h))).sub
      (h3.smul_const (B h h))
    simp only [id, one_smul] at h4
    exact h4.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖φ' s‖ ≤ K1 * ‖h‖ ^ 3 := by
    intro s hs
    have hsh : ‖s • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    have hsub : closedBall q0 ‖s • h‖ ⊆ closedBall q0 R1 :=
      closedBall_subset_closedBall (hsh.trans (hh.trans (min_le_right _ _)))
    have hq := quad_remainder hK1 hd1 hl1 hsub
    have e : φ' s = (fderiv ℝ G (q0 + s • h) - fderiv ℝ G q0 - B (s • h)) h := by
      simp only [hφ', _root_.sub_apply, map_smul, _root_.smul_apply]
    rw [e]
    calc ‖(fderiv ℝ G (q0 + s • h) - fderiv ℝ G q0 - B (s • h)) h‖
        ≤ ‖fderiv ℝ G (q0 + s • h) - fderiv ℝ G q0 - B (s • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K1 * ‖s • h‖ ^ 2 * ‖h‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ ≤ K1 * ‖h‖ ^ 2 * ‖h‖ := by gcongr
      _ = K1 * ‖h‖ ^ 3 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    (right_mem_Icc.2 zero_le_one)
  have e : φ 1 - φ 0 =
      G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • B h h := by
    simp only [hφ, one_smul, zero_smul, add_zero, sub_zero]
    norm_num
    abel
  rw [e, sub_zero, mul_one] at hmv
  exact hmv

/-- **The cubic Taylor remainder.** A map that is `C³` at `q₀` agrees with its second-order
Taylor polynomial `G(q₀) + DG(q₀)h + ½D²G(q₀)[h, h]` up to `K‖h‖³` for `‖h‖ ≤ r`. -/
@[tmio T, powerlib_foundation] theorem cubic_remainder {G : P → V} {q0 : P}
    (hG : ContDiffAt ℝ 3 G q0) :
    ∃ r K, 0 < r ∧ 0 ≤ K ∧ ∀ h : P, ‖h‖ ≤ r →
      ‖G (q0 + h) - G q0 - fderiv ℝ G q0 h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h h‖ ≤
        K * ‖h‖ ^ 3 := by
  obtain ⟨R1, K1, hR1, hK1, hd1, hl1⟩ :=
    exists_lipschitz_ball (hG.fderiv_right (m := 2) (by norm_num))
  obtain ⟨R0, K0, hR0, -, hd0, -⟩ := exists_lipschitz_ball (hG.of_le (by norm_num))
  exact ⟨min R0 R1, K1, lt_min hR0 hR1, hK1, cubic_remainder_of_ball hd0 hK1 hd1 hl1⟩

/-- A continuous bilinear map is bounded: `‖B h k‖ ≤ K ‖h‖ ‖k‖` (`K = ‖B‖`). -/
@[tmio T, powerlib_foundation] theorem exists_bound₂ (B : P →L[ℝ] P →L[ℝ] V) :
    ∃ K, 0 ≤ K ∧ ∀ h k, ‖B h k‖ ≤ K * ‖h‖ * ‖k‖ :=
  ⟨‖B‖, B.opNorm_nonneg, B.le_opNorm₂⟩

/-- The cubic Taylor defect at `u + e` plus the cross terms `½(D²G[u, e] + D²G[e, u + e])` is
at most `K p_h³ + K_B (p_u p_e + p_e p_h)` when `‖u + e‖ ≤ p_h ≤ r`, `‖u‖ ≤ p_u`, `‖e‖ ≤ p_e`. -/
@[tmio T, powerlib_foundation] theorem norm_taylor2_rest_le {G : P → V} {q0 : P} {r K KB : ℝ}
    (hcub : ∀ h : P, ‖h‖ ≤ r → ‖G (q0 + h) - G q0 - fderiv ℝ G q0 h -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 h h‖ ≤ K * ‖h‖ ^ 3) (hK : 0 ≤ K)
    (hKB : ∀ h k, ‖fderiv ℝ (fderiv ℝ G) q0 h k‖ ≤ KB * ‖h‖ * ‖k‖) (hKB0 : 0 ≤ KB)
    (u e : P) {ph pu pe : ℝ} (hh : ‖u + e‖ ≤ ph) (hhr : ph ≤ r) (hu : ‖u‖ ≤ pu)
    (he : ‖e‖ ≤ pe) :
    ‖(G (q0 + (u + e)) - G q0 - fderiv ℝ G q0 (u + e) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 (u + e) (u + e)) +
      (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ G) q0 u e + fderiv ℝ (fderiv ℝ G) q0 e (u + e))‖ ≤
      K * ph ^ 3 + (KB * pu * pe + KB * pe * ph) := by
  have hpu : 0 ≤ pu := (norm_nonneg _).trans hu
  have hpe : 0 ≤ pe := (norm_nonneg _).trans he
  have h1 := (hcub _ (hh.trans hhr)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 3) hK)
  have hb1 := (hKB u e).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hKB0) he
    (norm_nonneg _) (mul_nonneg hKB0 hpu))
  have hb2 := (hKB e (u + e)).trans (mul_le_mul (mul_le_mul_of_nonneg_left he hKB0) hh
    (norm_nonneg _) (mul_nonneg hKB0 hpe))
  have h3 : ‖(1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ G) q0 u e +
      fderiv ℝ (fderiv ℝ G) q0 e (u + e))‖ ≤ KB * pu * pe + KB * pe * ph := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hs := (norm_add_le _ _).trans (add_le_add hb1 hb2)
    have := norm_nonneg (fderiv ℝ (fderiv ℝ G) q0 u e + fderiv ℝ (fderiv ℝ G) q0 e (u + e))
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h3)

/-- The second-order expansion along `h = εv + (ε²x + e)`: the defect from
`G(q₀) + DG(εv) + ε²(DG x + ½D²G[v, v])` is the cubic Taylor remainder at `h`, plus
`½(D²G[εv, ε²x + e] + D²G[ε²x + e, h])`, plus `DG e`. -/
@[tmio T, powerlib_foundation] theorem taylor2_split (G : P → V) (q0 : P) (ε : ℝ) (v x e : P) :
    G (q0 + (ε • v + (ε ^ 2 • x + e))) - G q0 - fderiv ℝ G q0 (ε • v) -
        ε ^ 2 • (fderiv ℝ G q0 x + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0 v v) =
      ((G (q0 + (ε • v + (ε ^ 2 • x + e))) - G q0 -
        fderiv ℝ G q0 (ε • v + (ε ^ 2 • x + e)) - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ G) q0
          (ε • v + (ε ^ 2 • x + e)) (ε • v + (ε ^ 2 • x + e))) +
      (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ G) q0 (ε • v) (ε ^ 2 • x + e) +
        fderiv ℝ (fderiv ℝ G) q0 (ε ^ 2 • x + e) (ε • v + (ε ^ 2 • x + e)))) +
      fderiv ℝ G q0 e := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
  module

/-- A bilinear map on `cos θ a − sin θ b`: the mean `½(B[a, a] + B[b, b])` and the second
harmonic `cos 2θ · ½(B[a, a] − B[b, b]) − sin 2θ · ½(B[a, b] + B[b, a])`. -/
@[tmio T, powerlib_foundation] theorem bilin_cos_sin (B : P →L[ℝ] P →L[ℝ] V) (a b : P) (θ : ℝ) :
    B (Real.cos θ • a - Real.sin θ • b) (Real.cos θ • a - Real.sin θ • b) =
      (1 / 2 : ℝ) • (B a a + B b b) + Real.cos (2 * θ) • ((1 / 2 : ℝ) • (B a a - B b b)) -
        Real.sin (2 * θ) • ((1 / 2 : ℝ) • (B a b + B b a)) := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, Real.cos_two_mul,
    Real.sin_two_mul]
  linear_combination (norm := module) h • B b b

end Cubic

/-! ### The second-order term of the forced orbit -/

section Second

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The second-order forcing of the forced orbit along the first-order response `y_p`:
`h₂(t) = ½ D²F(q₀)[(y_p(t), d(t)), (y_p(t), d(t))] + A₀' y_p(t)`. -/
def orbitH2 (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ)
    (yp : ℝ → X → ℝ) (t : ℝ) : X → ℝ :=
  (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 (yp t, d t) (yp t, d t) + A0' *ᵥ yp t

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem continuous_orbitH2 (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) {d : ℝ → W} (hd : Continuous d) (A0' : Matrix X X ℝ)
    {yp : ℝ → X → ℝ} (hyp : Continuous yp) : Continuous (orbitH2 F q0 d A0' yp) := by
  have hv : Continuous fun t => ((yp t, d t) : (X → ℝ) × W) := hyp.prodMk hd
  exact ((((fderiv ℝ (fderiv ℝ F) q0).continuous.comp hv).clm_apply hv).const_smul (1 / 2 : ℝ)).add
    (continuous_const.matrix_mulVec hyp)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem orbitH2_periodic (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) {d : ℝ → W} {T : ℝ} (hdp : ∀ t, d (t + T) = d t) (A0' : Matrix X X ℝ)
    {yp : ℝ → X → ℝ} (hypp : ∀ t, yp (t + T) = yp t) (t : ℝ) :
    orbitH2 F q0 d A0' yp (t + T) = orbitH2 F q0 d A0' yp t := by
  simp only [orbitH2, hdp, hypp]

/-- **The second-order term `x₂` of the forced orbit.** With `y_p` the periodic first-order
response, `x₂ = green A₀ M⁻¹ T h₂` (`A₀ = ∂ₓF(q₀)`) is `T`-periodic, solves the linear forced
equation `x₂' = A₀ x₂ + h₂(t)`, and its period integral solves `A₀ ∫₀ᵀ x₂ = −∫₀ᵀ h₂`. -/
@[tmio T, powerlib_foundation] theorem orbit_x2 (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) {d : ℝ → W} (hd : Continuous d) {T : ℝ} (hdp : ∀ t, d (t + T) = d t)
    {Minv : Matrix X X ℝ} (hL : Minv * (1 - expS (matX F q0) T) = 1)
    (hR : (1 - expS (matX F q0) T) * Minv = 1) (A0' : Matrix X X ℝ) {yp : ℝ → X → ℝ}
    (hyp : Continuous yp) (hypp : ∀ t, yp (t + T) = yp t) :
    (∀ t, green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) (t + T) =
      green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) t) ∧
    (∀ t, HasDerivAt (green (matX F q0) Minv T (orbitH2 F q0 d A0' yp))
      (matX F q0 *ᵥ green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) t +
        orbitH2 F q0 d A0' yp t) t) ∧
    matX F q0 *ᵥ (∫ t in (0 : ℝ)..T, green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) t) =
      -∫ t in (0 : ℝ)..T, orbitH2 F q0 d A0' yp t := by
  have hc := continuous_orbitH2 F q0 hd A0' hyp
  have hp := orbitH2_periodic F q0 hdp A0' hypp
  have hx := green_hasDerivAt hL hR hc hp
  have hxp := green_periodic (matX F q0) Minv T hc hp
  refine ⟨hxp, hx, ?_⟩
  set x := green (matX F q0) Minv T (orbitH2 F q0 d A0' yp)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hAx : Continuous fun t => matX F q0 *ᵥ x t := continuous_const.matrix_mulVec hxc
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => hx t) ((hAx.add hc).intervalIntegrable 0 T)
  rw [← zero_add T, hxp 0, zero_add, sub_self,
    intervalIntegral.integral_add (hAx.intervalIntegrable 0 T) (hc.intervalIntegrable 0 T)] at h1
  have h2 : ∫ t in (0 : ℝ)..T, matX F q0 *ᵥ x t = matX F q0 *ᵥ ∫ t in (0 : ℝ)..T, x t :=
    (mulVecCLM (matX F q0)).intervalIntegral_comp_comm (hxc.intervalIntegrable 0 T)
  rw [h2] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The pointwise estimate behind `orbit_second`: along an orbit `y` within `C₁ε²` of `ε y_p`,
the remainder `N_ε(t, y) − ε² h₂(t)` is `O(ε³)` (`cubic_remainder` of `F`). -/
@[tmio T, powerlib_foundation] theorem smNV_sub_orbitH2 {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF0 : F q0 = 0) {r Kc : ℝ}
    (hcub : ∀ h : (X → ℝ) × W, ‖h‖ ≤ r → ‖F (q0 + h) - F q0 - fderiv ℝ F q0 h -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 h h‖ ≤ Kc * ‖h‖ ^ 3) (hKc : 0 ≤ Kc)
    (d : ℝ → W) (A0' : Matrix X X ℝ) (yp : ℝ → X → ℝ) {ε t c a bp C1 : ℝ} (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hbp : 0 ≤ bp) {y : X → ℝ}
    (hy : ‖y‖ ≤ c * ε) (hd : ‖d t‖ ≤ a) (hyp : ‖yp t‖ ≤ bp)
    (he : ‖y - ε • yp t‖ ≤ C1 * ε ^ 2) (hr : (c + a) * ε ≤ r) :
    ‖smNV F q0 d A0' ε t y - ε ^ 2 • orbitH2 F q0 d A0' yp t‖ ≤
      (Kc * (c + a) ^ 3 + ‖fderiv ℝ (fderiv ℝ F) q0‖ * C1 * (c + a + (bp + a)) +
        ‖A0'‖ * C1) * ε ^ 3 := by
  have hq : q0 + ((y, ε • d t) : (X → ℝ) × W) = (q0.1 + y, q0.2 + ε • d t) := rfl
  have hDF : fderiv ℝ F q0 (y, ε • d t) = matX F q0 *ᵥ y + ε • smBV F q0 d t := by
    rw [matX_mulVec, smBV, ← map_smul, ← map_add]; congr 1; ext <;> simp
  have hsplit : ((y, ε • d t) : (X → ℝ) × W) =
      ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)) := by
    ext <;> simp
  have key : smNV F q0 d A0' ε t y - ε ^ 2 • orbitH2 F q0 d A0' yp t =
      ((F (q0 + (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)))) - F q0 -
        fderiv ℝ F q0 (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W))) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0
          (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)))
          (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)))) +
      (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ F) q0 (ε • ((yp t, d t) : (X → ℝ) × W))
          (y - ε • yp t, (0 : W)) + fderiv ℝ (fderiv ℝ F) q0 (y - ε • yp t, (0 : W))
          (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W))))) +
      ε • (A0' *ᵥ (y - ε • yp t)) := by
    have hB : fderiv ℝ (fderiv ℝ F) q0
        (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)))
        (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W))) =
        ε ^ 2 • fderiv ℝ (fderiv ℝ F) q0 (yp t, d t) (yp t, d t) +
        (fderiv ℝ (fderiv ℝ F) q0 (ε • ((yp t, d t) : (X → ℝ) × W)) (y - ε • yp t, (0 : W)) +
          fderiv ℝ (fderiv ℝ F) q0 (y - ε • yp t, (0 : W))
            (ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W)))) := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
      module
    rw [hB, ← hsplit, hF0, hDF, hq]
    simp only [smNV, orbitH2, mulVec_sub, mulVec_smul]
    module
  rw [key]
  have hh : ‖ε • ((yp t, d t) : (X → ℝ) × W) + (y - ε • yp t, (0 : W))‖ ≤ (c + a) * ε := by
    rw [← hsplit, Prod.norm_def, norm_smul, Real.norm_of_nonneg hε]
    refine max_le (hy.trans ?_) ?_
    · nlinarith
    · nlinarith
  have hv : ‖ε • ((yp t, d t) : (X → ℝ) × W)‖ ≤ (bp + a) * ε := by
    rw [norm_smul, Real.norm_of_nonneg hε, Prod.norm_def, mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hε
  have h12 := norm_taylor2_rest_le (pe := C1 * ε ^ 2) hcub hKc
    (fun h k => (fderiv ℝ (fderiv ℝ F) q0).le_opNorm₂ h k) (fderiv ℝ (fderiv ℝ F) q0).opNorm_nonneg
    (ε • ((yp t, d t) : (X → ℝ) × W)) (y - ε • yp t, (0 : W)) hh hr hv
    (by rw [norm_prod_zero]; exact he)
  have h3 : ‖ε • (A0' *ᵥ (y - ε • yp t))‖ ≤ ε * (‖A0'‖ * (C1 * ε ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hε
  refine ((norm_add_le _ _).trans (add_le_add h12 h3)).trans (le_of_eq ?_)
  ring

/-- The estimate of `orbit_second` for one field at one `ε`, from the data that the uniform
version takes: the Green bound `C_L`, the first-order expansion `‖y − εy_p‖ ≤ C₁ε²` of
`forced_orbit`, the cubic remainder and the bounds `B₂ ≥ ‖D²F(q₀)‖`, `M_A ≥ ‖A₀'‖`. -/
@[tmio T, powerlib_foundation] private theorem orbit_second_point {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF0 : F q0 = 0) {d : ℝ → W} (hd : Continuous d) {T : ℝ}
    (hdp : ∀ t, d (t + T) = d t) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) T) = 1) (hR : (1 - expS (matX F q0) T) * Minv = 1)
    {CL : ℝ} (hCL : ∀ (h : ℝ → X → ℝ) (H : ℝ), Continuous h → (∀ s, ‖h s‖ ≤ H) →
      ∀ t, ‖green (matX F q0) Minv T h t‖ ≤ CL * H) {A0' : Matrix X X ℝ} {yp : ℝ → X → ℝ}
    (hypp : ∀ t, yp (t + T) = yp t)
    (hyp : ∀ t, HasDerivAt yp (matX F q0 *ᵥ yp t + smBV F q0 d t) t) {a bp : ℝ}
    (hbp : ∀ t, ‖yp t‖ ≤ bp) (ha : ∀ t, ‖d t‖ ≤ a) (ha' : 0 ≤ a) (hbp' : 0 ≤ bp)
    {c C1 ρ ε0 ε1 : ℝ} (hc : 0 ≤ c) (hC1 : 0 ≤ C1)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun u : ℝ × (X → ℝ) => smNV F q0 d A0' ε u.1 u.2)
      (Set.univ ×ˢ closedBall 0 ρ)) {r Kc : ℝ}
    (hcub : ∀ h : (X → ℝ) × W, ‖h‖ ≤ r → ‖F (q0 + h) - F q0 - fderiv ℝ F q0 h -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 h h‖ ≤ Kc * ‖h‖ ^ 3) (hKc : 0 ≤ Kc) {B2 MA : ℝ}
    (hB2 : ‖fderiv ℝ (fderiv ℝ F) q0‖ ≤ B2) (hMA : ‖A0'‖ ≤ MA) (hcρ : c * ε1 ≤ ρ) {ε : ℝ}
    (hexp : ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
      (∀ t, HasDerivAt y (matX F q0 *ᵥ y t + (ε • smBV F q0 d t + smNV F q0 d A0' ε t (y t))) t) →
      ∀ yp : ℝ → X → ℝ, (∀ t, yp (t + T) = yp t) →
      (∀ t, HasDerivAt yp (matX F q0 *ᵥ yp t + smBV F q0 d t) t) →
      ∀ t, ‖y t - ε • yp t‖ ≤ C1 * ε ^ 2)
    (hε0 : 0 < ε) (hεε1 : ε ≤ ε1) (hε10 : ε1 ≤ ε0) (hεr : ε ≤ r / (c + a + 1))
    (y : ℝ → X → ℝ) (hyper : ∀ t, y (t + T) = y t) (hyb : ∀ t, ‖y t‖ ≤ c * ε)
    (hyd : ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) (t : ℝ) :
    ‖y t - ε • yp t - ε ^ 2 • green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) t‖ ≤
      CL * (Kc * (c + a) ^ 3 + B2 * C1 * (c + a + (bp + a)) + MA * C1) * ε ^ 3 := by
  have hypc : Continuous yp := continuous_iff_continuousAt.2 fun t => (hyp t).continuousAt
  have hh2c := continuous_orbitH2 F q0 hd A0' hypc
  have hh2p := orbitH2_periodic F q0 hdp A0' hypp
  obtain ⟨hx2p, hx2d, -⟩ := orbit_x2 F q0 hd hdp hL hR A0' hypc hypp
  have hNp : ∀ ε t y, smNV F q0 d A0' ε (t + T) y = smNV F q0 d A0' ε t y := fun ε t y => by
    simp only [smNV, smBV, hdp]
  have hyd' : ∀ t, HasDerivAt y (matX F q0 *ᵥ y t +
      (ε • smBV F q0 d t + smNV F q0 d A0' ε t (y t))) t := fun t => by
    rw [smNV_rhs]; exact hyd t
  have he := hexp y hyper hyb hyd' yp hypp hyp
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  have hNy : Continuous fun t => smNV F q0 d A0' ε t (y t) :=
    (hNc ε hε0.le (hεε1.trans hε10)).comp_continuous (continuous_id.prodMk hyc) fun t =>
      ⟨mem_univ _, mem_closedBall_zero_iff.2 ((hyb t).trans
        ((mul_le_mul_of_nonneg_left hεε1 hc).trans hcρ))⟩
  set x2 := green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) with hx2
  set g : ℝ → X → ℝ := fun s => smNV F q0 d A0' ε s (y s) - ε ^ 2 • orbitH2 F q0 d A0' yp s
    with hg
  have hgc : Continuous g := hNy.sub (hh2c.const_smul (ε ^ 2))
  have hgp : ∀ s, g (s + T) = g s := fun s => by simp only [hg, hNp, hyper, hh2p]
  have hz : ∀ s, HasDerivAt (fun s => y s - ε • yp s - ε ^ 2 • x2 s)
      (matX F q0 *ᵥ (y s - ε • yp s - ε ^ 2 • x2 s) + g s) s := fun s => by
    have h := ((hyd' s).sub ((hyp s).const_smul ε)).sub ((hx2d s).const_smul (ε ^ 2))
    convert h using 1
    simp only [hg, mulVec_sub, mulVec_smul]
    module
  have hzp : ∀ s, y (s + T) - ε • yp (s + T) - ε ^ 2 • x2 (s + T) =
      y s - ε • yp s - ε ^ 2 • x2 s := fun s => by rw [hyper, hypp, hx2p]
  rw [periodic_eq_green hL hR hgc hgp hz hzp t, mul_assoc]
  refine hCL g _ hgc (fun s => ?_) t
  have hεr' : (c + a) * ε ≤ r := by
    rw [le_div_iff₀ (by positivity)] at hεr
    nlinarith
  refine (smNV_sub_orbitH2 hF0 hcub hKc d A0' yp hε0.le hc ha' hbp' (hyb s) (ha s) (hbp s)
    (he s) hεr').trans ?_
  gcongr

/-- **The forced orbit to second order, uniformly over a family of fields.** Fields `F_p`
(`p ∈ S`) with equilibria `q₀(p)`, `I − e^{TA₀(p)}` invertible, and one set of ball data for all
`p`: `∂F_p`, `∂(∂ₓF_p)` and `∂²F_p` are `L₁`-, `L₂`-, `L₃`-Lipschitz on the balls of radii `r₁`,
`r₂`, `r₃` about `q₀(p)`; one Green bound `C_L`; bounds `B₁`, `B₂`, `D_B`, `M_A`, `b_p` on
`‖∂F_p(q₀)‖`, `‖∂²F_p(q₀)‖`, `‖∂(∂ₓF_p)(q₀)‖`, `‖A₀'(p)‖` and the first-order responses `y_p`.
Then the constants `c`, `C`, `ε₁` of `orbit_second` are the same for every `p ∈ S`. -/
@[tmio T, powerlib_foundation] theorem orbit_second_family {P : Type*} {S : Set P}
    {F : P → (X → ℝ) × W → X → ℝ} {q0 : P → (X → ℝ) × W} {Minv A0' : P → Matrix X X ℝ}
    {yp : P → ℝ → X → ℝ} {r1 L1 r2 L2 r3 L3 : ℝ} (hr1 : 0 < r1) (hL1 : 0 ≤ L1)
    (hd1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, HasFDerivAt (F p) (fderiv ℝ (F p) q) q)
    (hl1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, ∀ q' ∈ closedBall (q0 p) r1,
      ‖fderiv ℝ (F p) q - fderiv ℝ (F p) q'‖ ≤ L1 * ‖q - q'‖) (hr2 : 0 < r2) (hL2 : 0 ≤ L2)
    (hd2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2,
      HasFDerivAt (jacX (F p)) (fderiv ℝ (jacX (F p)) q) q)
    (hl2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2, ∀ q' ∈ closedBall (q0 p) r2,
      ‖fderiv ℝ (jacX (F p)) q - fderiv ℝ (jacX (F p)) q'‖ ≤ L2 * ‖q - q'‖)
    (hr3 : 0 < r3) (hL3 : 0 ≤ L3) (hd3 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r3,
      HasFDerivAt (fderiv ℝ (F p)) (fderiv ℝ (fderiv ℝ (F p)) q) q)
    (hl3 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r3, ∀ q' ∈ closedBall (q0 p) r3,
      ‖fderiv ℝ (fderiv ℝ (F p)) q - fderiv ℝ (fderiv ℝ (F p)) q'‖ ≤ L3 * ‖q - q'‖)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {d : ℝ → W} (hd : Continuous d) {T : ℝ} (hT : 0 < T)
    (hdp : ∀ t, d (t + T) = d t) (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) T) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) T) * Minv p = 1) {CL B1 B2 DB MA bp : ℝ}
    (hCL0 : 0 ≤ CL) (hCL : ∀ p ∈ S, ∀ (h : ℝ → X → ℝ) (H : ℝ), Continuous h →
      (∀ s, ‖h s‖ ≤ H) → ∀ t, ‖green (matX (F p) (q0 p)) (Minv p) T h t‖ ≤ CL * H)
    (hB1 : ∀ p ∈ S, ‖fderiv ℝ (F p) (q0 p)‖ ≤ B1)
    (hB2 : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ (F p)) (q0 p)‖ ≤ B2)
    (hDB : ∀ p ∈ S, ‖fderiv ℝ (jacX (F p)) (q0 p)‖ ≤ DB) (hMA : ∀ p ∈ S, ‖A0' p‖ ≤ MA)
    (hypp : ∀ p ∈ S, ∀ t, yp p (t + T) = yp p t)
    (hyp : ∀ p ∈ S, ∀ t,
      HasDerivAt (yp p) (matX (F p) (q0 p) *ᵥ yp p t + smBV (F p) (q0 p) d t) t)
    (hbp : ∀ p ∈ S, ∀ t, ‖yp p t‖ ≤ bp) :
    ∃ c C ε1, 0 ≤ c ∧ 0 ≤ C ∧ 0 < ε1 ∧ ∀ p ∈ S, ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F p ((q0 p).1 + y t, (q0 p).2 + ε • d t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F p ((q0 p).1 + y t, (q0 p).2 + ε • d t) + ε • (A0' p *ᵥ y t)) t) →
        ∀ t, ‖y t - ε • yp p t - ε ^ 2 • green (matX (F p) (q0 p)) (Minv p) T
          (orbitH2 (F p) (q0 p) d (A0' p) (yp p)) t‖ ≤ C * ε ^ 3 := by
  obtain ⟨a0, ha0⟩ := Periodic.exists_bound_of_periodic hd hdp hT
  set a := max a0 0 with had
  have ha : ∀ t, ‖d t‖ ≤ a := fun t => (ha0 t).trans (le_max_left _ _)
  have ha' : 0 ≤ a := le_max_right _ _
  have hbp' : ∀ p ∈ S, ∀ t, ‖yp p t‖ ≤ max bp 0 := fun p hp t =>
    (hbp p hp t).trans (le_max_left _ _)
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ0, hε0, -, -, hest⟩ :=
    smooth_estimates_family hr1 hL1 hd1 hl1 hr2 hL2 hd2 hl2 hF0 hd ha hMA hDB
  have hb : ∀ p ∈ S, Continuous (smBV (F p) (q0 p) d) := fun p _ =>
    (fderiv ℝ (F p) (q0 p)).continuous.comp (continuous_const.prodMk hd)
  have hbp0 : ∀ p ∈ S, ∀ t, smBV (F p) (q0 p) d (t + T) = smBV (F p) (q0 p) d t :=
    fun p _ t => by simp only [smBV, hdp]
  have hNp : ∀ p ∈ S, ∀ ε t y,
      smNV (F p) (q0 p) d (A0' p) ε (t + T) y = smNV (F p) (q0 p) d (A0' p) ε t y :=
    fun p _ ε t y => by simp only [smNV, smBV, hdp]
  have hBb : ∀ p ∈ S, ∀ t, ‖smBV (F p) (q0 p) d t‖ ≤ max B1 0 * a := fun p hp t => by
    refine ((fderiv ℝ (F p) (q0 p)).le_opNorm _).trans (mul_le_mul
      ((hB1 p hp).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
    rw [Prod.norm_def, norm_zero]
    exact max_le ha' (ha t)
  obtain ⟨c, C1, ε1, hc, hC1, hε1, hε10, hcρ, hmain⟩ :=
    forced_orbit_family (A := fun p => matX (F p) (q0 p)) (Minv := Minv)
      (b := fun p => smBV (F p) (q0 p) d) (N := fun p => smNV (F p) (q0 p) d (A0' p)) hL hR hb
      hbp0 hCL0 hCL hBb hK hρ0 hε0 (fun p hp => (hest p hp).1) hNp (fun p hp => (hest p hp).2.1)
      (fun p hp => (hest p hp).2.2.1)
  set K3 := L3 * (c + a) ^ 3 + max B2 0 * C1 * (c + a + (max bp 0 + a)) + max MA 0 * C1
    with hK3
  have hK30 : 0 ≤ K3 := by positivity
  refine ⟨c, CL * K3, min ε1 (min r1 r3 / (c + a + 1)), hc, mul_nonneg hCL0 hK30,
    lt_min hε1 (by have := lt_min hr1 hr3; positivity), fun p hp ε hε0 hε => ⟨?_, ?_⟩⟩
  · obtain ⟨y, h1, h2, h3⟩ := (hmain p hp ε hε0 (hε.trans (min_le_left _ _))).1
    exact ⟨y, h1, h2, fun t => by simpa only [smNV_rhs] using h3 t⟩
  · intro y hyper hyb hyd t
    exact orbit_second_point (hF0 p hp) hd hdp (hL p hp) (hR p hp) (hCL p hp) (hypp p hp)
      (hyp p hp) (hbp' p hp) ha ha' (le_max_right _ _) hc hC1 (hest p hp).1
      (fun h hh => cubic_remainder_of_ball (hd1 p hp) hL3 (hd3 p hp) (hl3 p hp) h hh)
      hL3 ((hB2 p hp).trans (le_max_left _ _)) ((hMA p hp).trans (le_max_left _ _)) hcρ
      (hmain p hp ε hε0 (hε.trans (min_le_left _ _))).2.2 hε0 (hε.trans (min_le_left _ _))
      hε10 (hε.trans (min_le_right _ _)) y hyper hyb hyd t

/-- **The forced orbit to second order.** For a field `C³` at an equilibrium `q₀` and a
continuous `T`-periodic drive, the forced orbit `y` of `forced_orbit` (unique in the ball of
radius `cε`) satisfies `‖y(t) − ε y_p(t) − ε² x₂(t)‖ ≤ C ε³` uniformly in `t`, with `y_p` the
periodic first-order response and `x₂ = green A₀ M⁻¹ T h₂` (`orbit_x2`). -/
@[tmio T, powerlib_foundation] theorem orbit_second {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {d : ℝ → W}
    (hd : Continuous d) {T : ℝ} (hT : 0 < T) (hdp : ∀ t, d (t + T) = d t)
    {Minv : Matrix X X ℝ} (hL : Minv * (1 - expS (matX F q0) T) = 1)
    (hR : (1 - expS (matX F q0) T) * Minv = 1) (A0' : Matrix X X ℝ) {yp : ℝ → X → ℝ}
    (hypp : ∀ t, yp (t + T) = yp t)
    (hyp : ∀ t, HasDerivAt yp (matX F q0 *ᵥ yp t + smBV F q0 d t) t) :
    ∃ c C ε1, 0 ≤ c ∧ 0 ≤ C ∧ 0 < ε1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∀ t, ‖y t - ε • yp t - ε ^ 2 • green (matX F q0) Minv T (orbitH2 F q0 d A0' yp) t‖ ≤
          C * ε ^ 3 := by
  have hypc : Continuous yp := continuous_iff_continuousAt.2 fun t => (hyp t).continuousAt
  obtain ⟨r1, L1, hr1, hL1, hd1, hl1⟩ := exists_lipschitz_ball (hF.of_le (by norm_num))
  obtain ⟨r2, L2, hr2, hL2, hd2, hl2⟩ := exists_lipschitz_ball
    ((hF.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const :
      ContDiffAt ℝ 2 (jacX F) q0)
  obtain ⟨r3, L3, hr3, hL3, hd3, hl3⟩ :=
    exists_lipschitz_ball (hF.fderiv_right (m := 2) (by norm_num))
  obtain ⟨CL, hCL0, hCL⟩ := green_bound (matX F q0) Minv hT.le
  obtain ⟨b0, hb0⟩ := Periodic.exists_bound_of_periodic hypc hypp hT
  obtain ⟨c, C, ε1, hc, hC, hε1, h⟩ := orbit_second_family (S := (univ : Set Unit))
    (F := fun _ => F) (q0 := fun _ => q0) (Minv := fun _ => Minv) (A0' := fun _ => A0')
    (yp := fun _ => yp) hr1 hL1 (fun _ _ => hd1) (fun _ _ => hl1) hr2 hL2 (fun _ _ => hd2)
    (fun _ _ => hl2) hr3 hL3 (fun _ _ => hd3) (fun _ _ => hl3) (fun _ _ => hF0) hd hT hdp
    (fun _ _ => hL) (fun _ _ => hR) hCL0 (fun _ _ => hCL) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => hypp)
    (fun _ _ => hyp) (fun _ _ => hb0)
  exact ⟨c, C, ε1, hc, hC, hε1, h () trivial⟩

/-- The second-order coefficient of the variational matrix along the forced orbit,
`N₂(t) = D(∂ₓF)(q₀)[(x₂(t), 0)] + ½ D²(∂ₓF)(q₀)[(y_p, d), (y_p, d)]` (matrix of `∂ₓF`). -/
def orbitN2 (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (yp x2 : ℝ → X → ℝ)
    (t : ℝ) : Matrix X X ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ (jacX F) q0 (x2 t, 0) +
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (jacX F)) q0 (yp t, d t) (yp t, d t) :
      (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))

/-- The pointwise estimate behind `orbit_jacobian_second`: along an orbit `y` with
`‖y − εy_p‖ ≤ C₁ε²` and `‖y − εy_p − ε²x₂‖ ≤ C₂ε³`, the variational matrix is
`A₀ + ε(D_x y_p + D_u) + ε²N₂ + O(ε³)` (`cubic_remainder` of `∂ₓF`). -/
@[tmio T, powerlib_foundation] theorem smJV_sub_orbitN2 {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} {rj Kj : ℝ}
    (hcub : ∀ h : (X → ℝ) × W, ‖h‖ ≤ rj → ‖jacX F (q0 + h) - jacX F q0 -
      fderiv ℝ (jacX F) q0 h - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (jacX F)) q0 h h‖ ≤
        Kj * ‖h‖ ^ 3) (hKj : 0 ≤ Kj)
    {KD KB : ℝ} (hKD : ∀ h, ‖fderiv ℝ (jacX F) q0 h‖ ≤ KD * ‖h‖) (hKD0 : 0 ≤ KD)
    (hKB : ∀ h k, ‖fderiv ℝ (fderiv ℝ (jacX F)) q0 h k‖ ≤ KB * ‖h‖ * ‖k‖) (hKB0 : 0 ≤ KB)
    (d : ℝ → W) (A0' : Matrix X X ℝ) (yp x2 : ℝ → X → ℝ) {ε t c a bp C1 C2 : ℝ} (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hbp : 0 ≤ bp) {y : X → ℝ}
    (hy : ‖y‖ ≤ c * ε) (hd : ‖d t‖ ≤ a) (hyp : ‖yp t‖ ≤ bp)
    (he : ‖y - ε • yp t‖ ≤ C1 * ε ^ 2) (he2 : ‖y - ε • yp t - ε ^ 2 • x2 t‖ ≤ C2 * ε ^ 3)
    (hr : (c + a) * ε ≤ rj) :
    ‖smJV F q0 d A0' ε t y - matX F q0 - ε • (smDx F q0 (yp t) + smDuV F q0 d A0' t) -
        ε ^ 2 • orbitN2 F q0 d yp x2 t‖ ≤
      (Kj * (c + a) ^ 3 + KD * C2 + KB * C1 * (bp + a + (c + a))) * ε ^ 3 := by
  have hsplit : ((y, ε • d t) : (X → ℝ) × W) = ε • ((yp t, d t) : (X → ℝ) × W) +
      (ε ^ 2 • ((x2 t, 0) : (X → ℝ) × W) + (y - ε • yp t - ε ^ 2 • x2 t, (0 : W))) := by
    ext <;> simp
  have he1 : ε ^ 2 • ((x2 t, 0) : (X → ℝ) × W) + (y - ε • yp t - ε ^ 2 • x2 t, (0 : W)) =
      (y - ε • yp t, (0 : W)) := by
    ext <;> simp
  have hq : q0 + ((y, ε • d t) : (X → ℝ) × W) = (q0.1 + y, q0.2 + ε • d t) := rfl
  have hDv : fderiv ℝ (jacX F) q0 (ε • ((yp t, d t) : (X → ℝ) × W)) =
      ε • (fderiv ℝ (jacX F) q0 (yp t, 0) + fderiv ℝ (jacX F) q0 (0, d t)) := by
    rw [map_smul, ← map_add]; congr 2; ext <;> simp
  have key : smJV F q0 d A0' ε t y - matX F q0 - ε • (smDx F q0 (yp t) + smDuV F q0 d A0' t) -
      ε ^ 2 • orbitN2 F q0 d yp x2 t = LinearMap.toMatrix'
        ((jacX F (q0 + (ε • ((yp t, d t) : (X → ℝ) × W) + (ε ^ 2 • ((x2 t, 0) : (X → ℝ) × W) +
          (y - ε • yp t - ε ^ 2 • x2 t, (0 : W))))) - jacX F q0 -
          fderiv ℝ (jacX F) q0 (ε • ((yp t, d t) : (X → ℝ) × W)) -
          ε ^ 2 • (fderiv ℝ (jacX F) q0 (x2 t, 0) + (1 / 2 : ℝ) •
            fderiv ℝ (fderiv ℝ (jacX F)) q0 (yp t, d t) (yp t, d t)) :
          (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
    rw [← hsplit, hDv, hq]
    simp only [smJV, smDuV, smDx, smMwV, matX, orbitN2, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_add]
    abel
  rw [key, Matrix.linfty_opNorm_toMatrix, taylor2_split]
  have hh : ‖ε • ((yp t, d t) : (X → ℝ) × W) + (ε ^ 2 • ((x2 t, 0) : (X → ℝ) × W) +
      (y - ε • yp t - ε ^ 2 • x2 t, (0 : W)))‖ ≤ (c + a) * ε := by
    rw [← hsplit, Prod.norm_def, norm_smul, Real.norm_of_nonneg hε]
    refine max_le (hy.trans ?_) ?_
    · nlinarith
    · nlinarith
  have hv : ‖ε • ((yp t, d t) : (X → ℝ) × W)‖ ≤ (bp + a) * ε := by
    rw [norm_smul, Real.norm_of_nonneg hε, Prod.norm_def, mul_comm]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hε
  have h12 := norm_taylor2_rest_le (pe := C1 * ε ^ 2) hcub hKj hKB hKB0
    (ε • ((yp t, d t) : (X → ℝ) × W))
    (ε ^ 2 • ((x2 t, 0) : (X → ℝ) × W) + (y - ε • yp t - ε ^ 2 • x2 t, (0 : W))) hh hr hv
    (by rw [he1, norm_prod_zero]; exact he)
  have h3 : ‖fderiv ℝ (jacX F) q0 (y - ε • yp t - ε ^ 2 • x2 t, (0 : W))‖ ≤ KD * (C2 * ε ^ 3) :=
    (hKD _).trans (mul_le_mul_of_nonneg_left (by rw [norm_prod_zero]; exact he2) hKD0)
  refine ((norm_add_le _ _).trans (add_le_add h12 h3)).trans (le_of_eq ?_)
  ring

/-- `‖h₂(t)‖ ≤ B₂(b_p + a)² + M_A b_p` from `‖D²F(q₀)‖ ≤ B₂`, `‖A₀'‖ ≤ M_A`, `‖y_p(t)‖ ≤ b_p`,
`‖d(t)‖ ≤ a`. -/
@[tmio T, powerlib_foundation] theorem norm_orbitH2_le (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ) (yp : ℝ → X → ℝ) {B2 MA a bp : ℝ}
    (hB2 : ‖fderiv ℝ (fderiv ℝ F) q0‖ ≤ B2) (hMA : ‖A0'‖ ≤ MA) (ha : 0 ≤ a) (hbp : 0 ≤ bp)
    {t : ℝ} (hd : ‖d t‖ ≤ a) (hyp : ‖yp t‖ ≤ bp) :
    ‖orbitH2 F q0 d A0' yp t‖ ≤ B2 * (bp + a) ^ 2 + MA * bp := by
  have hv : ‖((yp t, d t) : (X → ℝ) × W)‖ ≤ bp + a := by
    rw [Prod.norm_def]; exact max_le (by linarith) (by linarith)
  have hB20 : 0 ≤ B2 := (ContinuousLinearMap.opNorm_nonneg _).trans hB2
  have h1 : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) q0 (yp t, d t) (yp t, d t)‖ ≤
      B2 * (bp + a) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h := (fderiv ℝ (fderiv ℝ F) q0).le_opNorm₂ (yp t, d t) (yp t, d t)
    have h' : ‖fderiv ℝ (fderiv ℝ F) q0‖ * ‖((yp t, d t) : (X → ℝ) × W)‖ *
        ‖((yp t, d t) : (X → ℝ) × W)‖ ≤ B2 * (bp + a) * (bp + a) := by
      gcongr
    nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ F) q0 (yp t, d t) (yp t, d t))]
  have h2 : ‖A0' *ᵥ yp t‖ ≤ MA * bp :=
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hMA hyp (norm_nonneg _)
      ((norm_nonneg _).trans hMA))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

set_option maxSynthPendingDepth 2 in
/-- **The variational matrix along the forced orbit to second order, uniformly over a family
of fields.** In the setting of `orbit_second_family`, with moreover `∂²(∂ₓF_p)` `L₄`-Lipschitz on
the ball of radius `r₄` about `q₀(p)` and `‖∂²(∂ₓF_p)(q₀)‖ ≤ B_J`, the constants `c`, `C`, `ε₁`
of `orbit_jacobian_second` are the same for every `p ∈ S`. -/
@[tmio T, powerlib_foundation] theorem orbit_jacobian_second_family {P : Type*} {S : Set P}
    {F : P → (X → ℝ) × W → X → ℝ} {q0 : P → (X → ℝ) × W} {Minv A0' : P → Matrix X X ℝ}
    {yp : P → ℝ → X → ℝ} {r1 L1 r2 L2 r3 L3 r4 L4 : ℝ} (hr1 : 0 < r1) (hL1 : 0 ≤ L1)
    (hd1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, HasFDerivAt (F p) (fderiv ℝ (F p) q) q)
    (hl1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, ∀ q' ∈ closedBall (q0 p) r1,
      ‖fderiv ℝ (F p) q - fderiv ℝ (F p) q'‖ ≤ L1 * ‖q - q'‖) (hr2 : 0 < r2) (hL2 : 0 ≤ L2)
    (hd2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2,
      HasFDerivAt (jacX (F p)) (fderiv ℝ (jacX (F p)) q) q)
    (hl2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2, ∀ q' ∈ closedBall (q0 p) r2,
      ‖fderiv ℝ (jacX (F p)) q - fderiv ℝ (jacX (F p)) q'‖ ≤ L2 * ‖q - q'‖)
    (hr3 : 0 < r3) (hL3 : 0 ≤ L3) (hd3 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r3,
      HasFDerivAt (fderiv ℝ (F p)) (fderiv ℝ (fderiv ℝ (F p)) q) q)
    (hl3 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r3, ∀ q' ∈ closedBall (q0 p) r3,
      ‖fderiv ℝ (fderiv ℝ (F p)) q - fderiv ℝ (fderiv ℝ (F p)) q'‖ ≤ L3 * ‖q - q'‖)
    (hr4 : 0 < r4) (hL4 : 0 ≤ L4) (hd4 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r4,
      HasFDerivAt (fderiv ℝ (jacX (F p))) (fderiv ℝ (fderiv ℝ (jacX (F p))) q) q)
    (hl4 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r4, ∀ q' ∈ closedBall (q0 p) r4,
      ‖fderiv ℝ (fderiv ℝ (jacX (F p))) q - fderiv ℝ (fderiv ℝ (jacX (F p))) q'‖ ≤
        L4 * ‖q - q'‖)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {d : ℝ → W} (hd : Continuous d) {T : ℝ} (hT : 0 < T)
    (hdp : ∀ t, d (t + T) = d t) (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) T) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) T) * Minv p = 1) {CL B1 B2 DB BJ MA bp : ℝ}
    (hCL0 : 0 ≤ CL) (hCL : ∀ p ∈ S, ∀ (h : ℝ → X → ℝ) (H : ℝ), Continuous h →
      (∀ s, ‖h s‖ ≤ H) → ∀ t, ‖green (matX (F p) (q0 p)) (Minv p) T h t‖ ≤ CL * H)
    (hB1 : ∀ p ∈ S, ‖fderiv ℝ (F p) (q0 p)‖ ≤ B1)
    (hB2 : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ (F p)) (q0 p)‖ ≤ B2)
    (hDB : ∀ p ∈ S, ‖fderiv ℝ (jacX (F p)) (q0 p)‖ ≤ DB)
    (hBJ : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ (jacX (F p))) (q0 p)‖ ≤ BJ)
    (hMA : ∀ p ∈ S, ‖A0' p‖ ≤ MA) (hypp : ∀ p ∈ S, ∀ t, yp p (t + T) = yp p t)
    (hyp : ∀ p ∈ S, ∀ t,
      HasDerivAt (yp p) (matX (F p) (q0 p) *ᵥ yp p t + smBV (F p) (q0 p) d t) t)
    (hbp : ∀ p ∈ S, ∀ t, ‖yp p t‖ ≤ bp) :
    ∃ c C ε1, 0 ≤ c ∧ 0 ≤ C ∧ 0 < ε1 ∧ ∀ p ∈ S, ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F p ((q0 p).1 + y t, (q0 p).2 + ε • d t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F p ((q0 p).1 + y t, (q0 p).2 + ε • d t) + ε • (A0' p *ᵥ y t)) t) →
        ∀ t, ‖smJV (F p) (q0 p) d (A0' p) ε t (y t) - matX (F p) (q0 p) -
          ε • (smDx (F p) (q0 p) (yp p t) + smDuV (F p) (q0 p) d (A0' p) t) -
          ε ^ 2 • orbitN2 (F p) (q0 p) d (yp p) (green (matX (F p) (q0 p)) (Minv p) T
            (orbitH2 (F p) (q0 p) d (A0' p) (yp p))) t‖ ≤ C * ε ^ 3 := by
  obtain ⟨c, C2, ε2, hc, hC2, hε2, h2⟩ := orbit_second_family hr1 hL1 hd1 hl1 hr2 hL2 hd2 hl2
    hr3 hL3 hd3 hl3 hF0 hd hT hdp hL hR hCL0 hCL hB1 hB2 hDB hMA hypp hyp hbp
  obtain ⟨a0, ha0⟩ := Periodic.exists_bound_of_periodic hd hdp hT
  set a := max a0 0 with had
  have ha : ∀ t, ‖d t‖ ≤ a := fun t => (ha0 t).trans (le_max_left _ _)
  have ha' : 0 ≤ a := le_max_right _ _
  set bp' := max bp 0 with hbpd
  have hbp' : ∀ p ∈ S, ∀ t, ‖yp p t‖ ≤ bp' := fun p hp t =>
    (hbp p hp t).trans (le_max_left _ _)
  have hbp0 : 0 ≤ bp' := le_max_right _ _
  set bx := CL * (max B2 0 * (bp' + a) ^ 2 + max MA 0 * bp') with hbxd
  have hbx : ∀ p ∈ S, ∀ t, ‖green (matX (F p) (q0 p)) (Minv p) T
      (orbitH2 (F p) (q0 p) d (A0' p) (yp p)) t‖ ≤ bx := fun p hp t =>
    hCL p hp _ _ (continuous_orbitH2 (F p) (q0 p) hd (A0' p)
      (continuous_iff_continuousAt.2 fun t => (hyp p hp t).continuousAt))
      (fun s => norm_orbitH2_le (F p) (q0 p) d (A0' p) (yp p)
        ((hB2 p hp).trans (le_max_left _ _)) ((hMA p hp).trans (le_max_left _ _)) ha' hbp0
        (ha s) (hbp' p hp s)) t
  have hbx0 : 0 ≤ bx := by positivity
  set C1 := bx + C2 with hC1
  refine ⟨c, L4 * (c + a) ^ 3 + max DB 0 * C2 + max BJ 0 * C1 * (bp' + a + (c + a)),
    min ε2 (min 1 (min r2 r4 / (c + a + 1))), hc, by positivity,
    lt_min hε2 (lt_min one_pos (by have := lt_min hr2 hr4; positivity)),
    fun p hp ε hε0 hε => ?_⟩
  have hεε2 : ε ≤ ε2 := hε.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hex, hsec⟩ := h2 p hp ε hε0 hεε2
  refine ⟨hex, fun y hyper hyb hyd t => ?_⟩
  have hs := hsec y hyper hyb hyd t
  have hεr : (c + a) * ε ≤ min r2 r4 := by
    have h1 : ε ≤ min r2 r4 / (c + a + 1) :=
      hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have he : ‖y t - ε • yp p t‖ ≤ C1 * ε ^ 2 := by
    set x2 := green (matX (F p) (q0 p)) (Minv p) T (orbitH2 (F p) (q0 p) d (A0' p) (yp p))
    have hsm : ‖ε ^ 2 • x2 t‖ ≤ ε ^ 2 * bx := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hbx p hp t) (by positivity)
    have htri : ‖y t - ε • yp p t‖ ≤ ‖y t - ε • yp p t - ε ^ 2 • x2 t‖ + ‖ε ^ 2 • x2 t‖ := by
      have := norm_add_le (y t - ε • yp p t - ε ^ 2 • x2 t) (ε ^ 2 • x2 t)
      rwa [sub_add_cancel] at this
    have hε3 : C2 * ε ^ 3 ≤ C2 * ε ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hε0.le hε1 (by norm_num)) hC2
    rw [hC1]
    nlinarith
  exact smJV_sub_orbitN2 (fun h hh => cubic_remainder_of_ball (hd2 p hp) hL4 (hd4 p hp)
    (hl4 p hp) h hh) hL4 (fun h => ((fderiv ℝ (jacX (F p)) (q0 p)).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right ((hDB p hp).trans (le_max_left _ _)) (norm_nonneg _)))
    (le_max_right _ _) (fun h k => ((fderiv ℝ (fderiv ℝ (jacX (F p))) (q0 p)).le_opNorm₂ h k).trans
      (by gcongr; exact (hBJ p hp).trans (le_max_left _ _))) (le_max_right _ _) d (A0' p) (yp p)
    _ hε0.le hc ha' hbp0 (hyb t) (ha t) (hbp' p hp t) he hs hεr

/-- **The variational matrix along the forced orbit to second order.** For a field `C⁴` at an
equilibrium `q₀`, the variational matrix `∂ₓF(x₀ + y(t), w₀ + εd(t)) + εA₀'` of the forced orbit
`y` of `orbit_second` is `A₀ + ε(D_x(∂ₓF)y_p + D_u(t)) + ε² N₂(t) + O(ε³)` uniformly in `t`, with
`N₂ = D(∂ₓF)[(x₂, 0)] + ½D²(∂ₓF)[(y_p, d), (y_p, d)]` (`orbitN2`) and `x₂` the second-order term
of the orbit (`orbit_x2`). Hence the `ε²` remainder `R_ε` of `BlockAveraging.physJ` along the
orbit is `N₂ + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem orbit_jacobian_second {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {d : ℝ → W}
    (hd : Continuous d) {T : ℝ} (hT : 0 < T) (hdp : ∀ t, d (t + T) = d t)
    {Minv : Matrix X X ℝ} (hL : Minv * (1 - expS (matX F q0) T) = 1)
    (hR : (1 - expS (matX F q0) T) * Minv = 1) (A0' : Matrix X X ℝ) {yp : ℝ → X → ℝ}
    (hypp : ∀ t, yp (t + T) = yp t)
    (hyp : ∀ t, HasDerivAt yp (matX F q0 *ᵥ yp t + smBV F q0 d t) t) :
    ∃ c C ε1, 0 ≤ c ∧ 0 ≤ C ∧ 0 < ε1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 →
      (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∀ t, ‖smJV F q0 d A0' ε t (y t) - matX F q0 -
          ε • (smDx F q0 (yp t) + smDuV F q0 d A0' t) - ε ^ 2 • orbitN2 F q0 d yp
            (green (matX F q0) Minv T (orbitH2 F q0 d A0' yp)) t‖ ≤ C * ε ^ 3 := by
  have hypc : Continuous yp := continuous_iff_continuousAt.2 fun t => (hyp t).continuousAt
  have hJ3 : ContDiffAt ℝ 3 (jacX F) q0 :=
    (hF.fderiv_right (m := 3) (by norm_num)).clm_comp contDiffAt_const
  obtain ⟨r1, L1, hr1, hL1, hd1, hl1⟩ := exists_lipschitz_ball (hF.of_le (by norm_num))
  obtain ⟨r2, L2, hr2, hL2, hd2, hl2⟩ := exists_lipschitz_ball (hJ3.of_le (by norm_num))
  obtain ⟨r3, L3, hr3, hL3, hd3, hl3⟩ :=
    exists_lipschitz_ball (hF.fderiv_right (m := 2) (by norm_num))
  obtain ⟨r4, L4, hr4, hL4, hd4, hl4⟩ :=
    exists_lipschitz_ball (hJ3.fderiv_right (m := 2) (by norm_num))
  obtain ⟨CL, hCL0, hCL⟩ := green_bound (matX F q0) Minv hT.le
  obtain ⟨b0, hb0⟩ := Periodic.exists_bound_of_periodic hypc hypp hT
  obtain ⟨c, C, ε1, hc, hC, hε1, h⟩ := orbit_jacobian_second_family (S := (univ : Set Unit))
    (F := fun _ => F) (q0 := fun _ => q0) (Minv := fun _ => Minv) (A0' := fun _ => A0')
    (yp := fun _ => yp) hr1 hL1 (fun _ _ => hd1) (fun _ _ => hl1) hr2 hL2 (fun _ _ => hd2)
    (fun _ _ => hl2) hr3 hL3 (fun _ _ => hd3) (fun _ _ => hl3) hr4 hL4 (fun _ _ => hd4)
    (fun _ _ => hl4) (fun _ _ => hF0) hd hT hdp (fun _ _ => hL) (fun _ _ => hR) hCL0
    (fun _ _ => hCL) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => hypp) (fun _ _ => hyp) (fun _ _ => hb0)
  exact ⟨c, C, ε1, hc, hC, hε1, h () trivial⟩

end Second

/-! ### The resolvents at the harmonics of the drive -/

section Resolvent

open Complex

variable {X : Type*} [Fintype X] [DecidableEq X]

@[tmio T, powerlib_foundation] theorem isUnit_det_resolvent {A Minv : Matrix X X ℝ} {T : ℝ}
    (hL : Minv * (1 - expS A T) = 1) {μ : ℂ} (hμ : cexp ((T : ℂ) * μ) = 1) :
    IsUnit (Linear.characteristicMatrix A μ).det := by
  rw [isUnit_iff_ne_zero, Linear.characteristicMatrix]
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have hE : (expS A T).map (algebraMap ℝ ℂ) *ᵥ v = v := by
    rw [BlockAveraging.expS, Periodic.map_exp_smul,
      Periodic.exp_mulVec_of_eigen _ (by rw [smul_mulVec, hAv, smul_smul]), hμ, one_smul]
  have h1 : (Minv.map (algebraMap ℝ ℂ) * (1 - expS A T).map (algebraMap ℝ ℂ)) *ᵥ v = v := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  rw [← mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
    sub_mulVec,
    one_mulVec, hE, sub_self, mulVec_zero] at h1
  exact hv0 h1.symm

@[tmio T, powerlib_foundation] theorem isUnit_det_resolvent_int {A Minv : Matrix X X ℝ} {ω : ℝ}
    (hω : ω ≠ 0)
    (hL : Minv * (1 - expS A (2 * Real.pi / ω)) = 1) (k : ℤ) :
    IsUnit (Linear.characteristicMatrix A (((k * ω : ℝ) : ℂ) * I)).det := by
  refine isUnit_det_resolvent hL ?_
  have e : (((2 * Real.pi / ω : ℝ) : ℂ) * (((k * ω : ℝ) : ℂ) * I)) = k * (2 * Real.pi * I) := by
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    push_cast; field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

@[tmio T, powerlib_foundation] theorem isUnit_det_of_exp {A Minv : Matrix X X ℝ} {T : ℝ}
    (hL : Minv * (1 - expS A T) = 1) : IsUnit A.det := by
  have h := isUnit_det_resolvent hL (μ := 0) (by simp)
  rw [Linear.characteristicMatrix, zero_smul, zero_sub, det_neg, isUnit_iff_ne_zero] at h
  rw [isUnit_iff_ne_zero]
  intro h0
  apply h
  have e : (A.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ A.det := by
    rw [RingHom.map_det]; rfl
  rw [e, h0, map_zero, mul_zero]

end Resolvent

/-! ### The harmonic decomposition of the second-order orbit and of `N₂`

For the phasor drive `d = Re{ŵ e^{jωt}}` (`harm_drive`) the first-order response is
`y_p = Re{z e^{jωt}}`, so `(y_p, d) = cos(ωt) a − sin(ωt) b` with `a + jb = (z, ŵ)`, and every
quadratic term splits into a mean and a second harmonic (`bilin_cos_sin`). -/

section Harmonic

open Complex
open TwoToOne (modReal)
open SecondOrderAveraging (trig twoHarmFreq twoHarmCoef)

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem harm_eq (z : X → ℂ) (ω t : ℝ) :
    harm z ω t = Real.cos (ω * t) • (fun i => (z i).re) - Real.sin (ω * t) • fun i => (z i).im := by
  funext i; simp [harm]; ring

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem mulVec_harm (A : Matrix X X ℝ) (z : X → ℂ) (ω t : ℝ) :
    A *ᵥ harm z ω t = harm (A.map (algebraMap ℝ ℂ) *ᵥ z) ω t := by
  funext i
  simp only [harm, mulVec, dotProduct, Complex.re_sum, Complex.im_sum, map_apply,
    Complex.coe_algebraMap, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem harm_ofv (u v : X → ℝ) (ω t : ℝ) :
    harm (ofv u + I • ofv v) ω t = Real.cos (ω * t) • u - Real.sin (ω * t) • v := by
  funext i; simp [harm, ofv]; ring

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem modReal_ofReal (M M' : Matrix X X ℝ) (ω t : ℝ) :
    modReal (M.map (algebraMap ℝ ℂ) + I • M'.map (algebraMap ℝ ℂ)) ω t =
      Real.cos (ω * t) • M - Real.sin (ω * t) • M' := by
  ext i j; simp [modReal, NormalForm.pumpRe]; ring

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem harm_two_periodic (z : X → ℂ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    harm z (2 * ω) (t + 2 * Real.pi / ω) = harm z (2 * ω) t := by
  have e : 2 * ω * (t + 2 * Real.pi / ω) = 2 * ω * t + (2 : ℕ) * (2 * Real.pi) := by
    field_simp; push_cast; ring
  funext i
  simp only [harm, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The real part `(Re z, Re ŵ)` of a state–input phasor. -/
def pairRe (z : X → ℂ) (w : U → ℂ) : (X → ℝ) × (U → ℝ) := (fun i => (z i).re, fun k => (w k).re)

/-- The imaginary part `(Im z, Im ŵ)` of a state–input phasor. -/
def pairIm (z : X → ℂ) (w : U → ℂ) : (X → ℝ) × (U → ℝ) := (fun i => (z i).im, fun k => (w k).im)

omit [Fintype X] [DecidableEq X] [Fintype U] in
@[tmio T, powerlib_foundation] theorem harm_pair (z : X → ℂ) (w : U → ℂ) (ω t : ℝ) :
    ((harm z ω t, harm w ω t) : (X → ℝ) × (U → ℝ)) =
      Real.cos (ω * t) • pairRe z w - Real.sin (ω * t) • pairIm z w := by
  rw [harm_eq, harm_eq]; rfl

/-- The mean `h̄₂ = ¼(D²F(q₀)[a, a] + D²F(q₀)[b, b])` of the second-order forcing along
`(y_p, d) = Re{(z, ŵ) e^{jωt}}`, `a + jb = (z, ŵ)`: `¼ Re D²F[(z, ŵ), (z̄, ŵ̄)]`. -/
def h2Mean (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) : X → ℝ :=
  (1 / 4 : ℝ) • (fderiv ℝ (fderiv ℝ F) q0 (pairRe z w) (pairRe z w) +
    fderiv ℝ (fderiv ℝ F) q0 (pairIm z w) (pairIm z w))

/-- The second-harmonic amplitude `¼ D²F(q₀)[(z, ŵ), (z, ŵ)]` of the second-order forcing. -/
def h2Second (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) : X → ℂ :=
  ofv ((1 / 4 : ℝ) • (fderiv ℝ (fderiv ℝ F) q0 (pairRe z w) (pairRe z w) -
    fderiv ℝ (fderiv ℝ F) q0 (pairIm z w) (pairIm z w))) +
  I • ofv ((1 / 4 : ℝ) • (fderiv ℝ (fderiv ℝ F) q0 (pairRe z w) (pairIm z w) +
    fderiv ℝ (fderiv ℝ F) q0 (pairIm z w) (pairRe z w)))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem orbitH2_harm (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ))
    (A0' : Matrix X X ℝ) (z : X → ℂ) (w : U → ℂ) (ω t : ℝ) :
    orbitH2 F q0 (harm w ω) A0' (harm z ω) t = h2Mean F q0 z w +
      harm (A0'.map (algebraMap ℝ ℂ) *ᵥ z) ω t + harm (h2Second F q0 z w) (2 * ω) t := by
  rw [orbitH2, harm_pair, bilin_cos_sin, mulVec_harm, h2Second, harm_ofv, h2Mean,
    ← mul_assoc]
  module

/-- The mean `x̄₂ = −A₀⁻¹ h̄₂` of the second-order orbit. -/
def x2Mean (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) : X → ℝ :=
  -((matX F q0)⁻¹ *ᵥ h2Mean F q0 z w)

/-- The first harmonic `(jωI − A₀)⁻¹ A₀' z` of the second-order orbit. -/
def x2First (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (ω : ℝ) : X → ℂ :=
  (Linear.characteristicMatrix (matX F q0) ((ω : ℂ) * I))⁻¹ *ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ z)

/-- The second harmonic `(2jωI − A₀)⁻¹ ĥ₂` of the second-order orbit. -/
def x2Second (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) (ω : ℝ) : X → ℂ :=
  (Linear.characteristicMatrix (matX F q0) (((2 * ω : ℝ) : ℂ) * I))⁻¹ *ᵥ h2Second F q0 z w

/-- A resolvent equation `(μ I − A) v = b` from an invertible `μ I − A`. -/
@[tmio T, powerlib_foundation] theorem resolvent_mulVec {A : Matrix X X ℝ} {μ : ℂ}
    (h : IsUnit (Linear.characteristicMatrix A μ).det) (b : X → ℂ) :
    μ • ((Linear.characteristicMatrix A μ)⁻¹ *ᵥ b) -
      A.map (algebraMap ℝ ℂ) *ᵥ ((Linear.characteristicMatrix A μ)⁻¹ *ᵥ b) = b := by
  calc _ = Linear.characteristicMatrix A μ *ᵥ ((Linear.characteristicMatrix A μ)⁻¹ *ᵥ b) := by
        rw [Linear.characteristicMatrix, sub_mulVec, smul_mulVec, one_mulVec]
    _ = b := by rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

/-- **The second-order orbit of a harmonic drive.** For `d = Re{ŵ e^{jωt}}`, `y_p = Re{z e^{jωt}}`
and `I − e^{TA₀}` invertible (`T = 2π/ω`), the second-order term `x₂ = green A₀ M⁻¹ T h₂` of the
forced orbit is `x̄₂ + Re{x₂,₁ e^{jωt}} + Re{x₂,₂ e^{2jωt}}` with `x̄₂ = −A₀⁻¹ h̄₂`,
`x₂,₁ = (jωI − A₀)⁻¹ A₀' z` and `x₂,₂ = (2jωI − A₀)⁻¹ ĥ₂`; the three resolvents exist because
`e^{TA₀}` has no eigenvalue `1` (`isUnit_det_resolvent_int`). -/
@[tmio T, powerlib_foundation] theorem orbit_x2_harm (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) {ω : ℝ}
    (hω : ω ≠ 0) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (w : U → ℂ) (t : ℝ) :
    green (matX F q0) Minv (2 * Real.pi / ω) (orbitH2 F q0 (harm w ω) A0' (harm z ω)) t =
      x2Mean F q0 z w + harm (x2First F q0 A0' z ω) ω t +
        harm (x2Second F q0 z w ω) (2 * ω) t := by
  have u1 := isUnit_det_resolvent_int hω hL 1
  rw [Int.cast_one, one_mul] at u1
  have u2 := isUnit_det_resolvent_int hω hL 2
  rw [Int.cast_ofNat] at u2
  have h1 := resolvent_mulVec u1 (A0'.map (algebraMap ℝ ℂ) *ᵥ z)
  have h2 := resolvent_mulVec u2 (h2Second F q0 z w)
  have hA : matX F q0 *ᵥ x2Mean F q0 z w = -h2Mean F q0 z w := by
    rw [x2Mean, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_exp hL),
      one_mulVec]
  refine (periodic_eq_green hL hR (continuous_orbitH2 F q0 (continuous_harm w ω) A0'
    (continuous_harm z ω)) (orbitH2_periodic F q0 (harm_periodic w hω) A0'
      (harm_periodic z hω)) (y := fun s => x2Mean F q0 z w + harm (x2First F q0 A0' z ω) ω s +
        harm (x2Second F q0 z w ω) (2 * ω) s) (fun s => ?_) (fun s => ?_) t).symm
  · have d1 := harm_hasDerivAt (A := matX F q0) h1 s
    have d2 := harm_hasDerivAt (A := matX F q0) h2 s
    have d := ((hasDerivAt_const s (x2Mean F q0 z w)).add d1).add d2
    refine d.congr_deriv ?_
    rw [orbitH2_harm, mulVec_add, mulVec_add, hA, x2First, x2Second]
    abel
  · simp only [harm_periodic _ hω, harm_two_periodic _ hω]

/-- `D²(∂ₓF)(q₀)[u, v]` as a matrix. -/
def d2J (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ))
    (u v : (X → ℝ) × (U → ℝ)) : Matrix X X ℝ :=
  LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (jacX F)) q0 u v : (X → ℝ) →L[ℝ] (X → ℝ)) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ))

/-- The mean `N̄₂ = D(∂ₓF)(q₀)[(x̄₂, 0)] + ¼ Re D²(∂ₓF)(q₀)[(z, ŵ), (z̄, ŵ̄)]` of the second-order
coefficient of the variational matrix along the forced orbit. -/
def n2Mean (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) : Matrix X X ℝ :=
  smDx F q0 (x2Mean F q0 z w) + (1 / 4 : ℝ) • (d2J F q0 (pairRe z w) (pairRe z w) +
    d2J F q0 (pairIm z w) (pairIm z w))

/-- The second-harmonic amplitude of `N₂`: `D_x(∂ₓF) x₂,₂ + ¼ D²(∂ₓF)[(z, ŵ), (z, ŵ)]`. -/
def n2Second (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) (ω : ℝ) : Matrix X X ℂ :=
  DxC (smDx F q0) (x2Second F q0 z w ω) +
    (((1 / 4 : ℝ) • (d2J F q0 (pairRe z w) (pairRe z w) -
      d2J F q0 (pairIm z w) (pairIm z w))).map (algebraMap ℝ ℂ) +
    I • ((1 / 4 : ℝ) • (d2J F q0 (pairRe z w) (pairIm z w) +
      d2J F q0 (pairIm z w) (pairRe z w))).map (algebraMap ℝ ℂ))

@[tmio T, powerlib_foundation] theorem orbitN2_eq (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ))
    (d : ℝ → U → ℝ) (yp x2 : ℝ → X → ℝ) (t : ℝ) :
    orbitN2 F q0 d yp x2 t = smDx F q0 (x2 t) + (1 / 2 : ℝ) • d2J F q0 (yp t, d t) (yp t, d t) := by
  simp only [orbitN2, d2J, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  rfl

@[tmio T, powerlib_foundation] theorem d2J_cos_sin (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ))
    (a b : (X → ℝ) × (U → ℝ)) (θ : ℝ) :
    d2J F q0 (Real.cos θ • a - Real.sin θ • b) (Real.cos θ • a - Real.sin θ • b) =
      (1 / 2 : ℝ) • (d2J F q0 a a + d2J F q0 b b) +
        Real.cos (2 * θ) • ((1 / 2 : ℝ) • (d2J F q0 a a - d2J F q0 b b)) -
        Real.sin (2 * θ) • ((1 / 2 : ℝ) • (d2J F q0 a b + d2J F q0 b a)) := by
  rw [d2J, bilin_cos_sin]
  simp only [d2J, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_sub, map_smul]

/-- **The harmonic decomposition of `N₂`.** For the harmonic drive `d = Re{ŵ e^{jωt}}`,
`y_p = Re{z e^{jωt}}` and `x₂` of `orbit_x2_harm`, the second-order coefficient of the
variational matrix is `N̄₂ + Re{D_x(∂ₓF) x₂,₁ e^{jωt}} + Re{N₂,₂ e^{2jωt}}` (`n2Mean`,
`n2Second`). -/
@[tmio T, powerlib_foundation] theorem orbitN2_harm (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) {ω : ℝ}
    (hω : ω ≠ 0) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (w : U → ℂ) (t : ℝ) :
    orbitN2 F q0 (harm w ω) (harm z ω) (green (matX F q0) Minv (2 * Real.pi / ω)
      (orbitH2 F q0 (harm w ω) A0' (harm z ω))) t =
      n2Mean F q0 z w + modReal (DxC (smDx F q0) (x2First F q0 A0' z ω)) ω t +
        modReal (n2Second F q0 z w ω) (2 * ω) t := by
  rw [orbitN2_eq, orbit_x2_harm F q0 hω hL hR A0' z w t, map_add, map_add, Dx_harm, Dx_harm,
    harm_pair, d2J_cos_sin, n2Second, modReal_add, modReal_ofReal, n2Mean, ← mul_assoc]
  module

def n2Coef (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (w : U → ℂ) (ω : ℝ) : Fin 5 → Matrix X X ℂ :=
  twoHarmCoef (n2Mean F q0 z w) (DxC (smDx F q0) (x2First F q0 A0' z ω)) (n2Second F q0 z w ω)

@[tmio T, powerlib_foundation] theorem orbitN2_trig (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) {ω : ℝ}
    (hω : ω ≠ 0) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (A0' : Matrix X X ℝ)
    (z : X → ℂ) (w : U → ℂ) (t : ℝ) :
    (orbitN2 F q0 (harm w ω) (harm z ω) (green (matX F q0) Minv (2 * Real.pi / ω)
      (orbitH2 F q0 (harm w ω) A0' (harm z ω))) t).map (algebraMap ℝ ℂ) =
      trig Finset.univ twoHarmFreq (n2Coef F q0 A0' z w ω) ω t := by
  rw [orbitN2_harm F q0 hω hL hR A0' z w t, SecondOrderAveraging.map_twoHarm]; rfl

end Harmonic

end powerlib.ParametricResonance.ForcedOrbit

namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (physJ expS)
open TwoToOne (modReal)
open ForcedOrbit (matX jacX smDx smBV smJV smDuV harm DxC green orbitH2 orbitN2 fderivWC smA1V
  n2Coef n2Mean)

section Orbit

variable {X U Z : Type*} [Fintype X] [DecidableEq X] [Fintype U] [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] in
/-- `‖Re{z e^{jωt}}‖ ≤ 2‖z‖`. -/
@[tmio T, powerlib_foundation] theorem norm_harm_le (z : X → ℂ) (ω t : ℝ) :
    ‖harm z ω t‖ ≤ 2 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hz := norm_le_pi_norm z i
  have h1 := Complex.abs_re_le_norm (z i)
  have h2 := Complex.abs_im_le_norm (z i)
  have hc := Real.abs_cos_le_one (ω * t)
  have hs := Real.abs_sin_le_one (ω * t)
  calc ‖harm z ω t i‖ = ‖(z i).re * Real.cos (ω * t) - (z i).im * Real.sin (ω * t)‖ := rfl
    _ ≤ ‖(z i).re * Real.cos (ω * t)‖ + ‖(z i).im * Real.sin (ω * t)‖ := norm_sub_le _ _
    _ = |(z i).re| * |Real.cos (ω * t)| + |(z i).im| * |Real.sin (ω * t)| := by
        simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ ‖z i‖ * 1 + ‖z i‖ * 1 := by gcongr
    _ ≤ 2 * ‖z‖ := by linarith

/-- The decomposition of `orbit_physJ_second` for one field, from the second-order estimate of
the variational matrix along the orbits and the continuity of `smJV` on the ball. -/
@[tmio T, powerlib_foundation] private theorem orbit_physJ_point
    {F : (X → ℝ) × (U → ℝ) → X → ℝ} {q0 : (X → ℝ) × (U → ℝ)} {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ} (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) (z : X → ℂ)
    (A0' : Matrix X X ℝ) {c ρ ε0 ε2 C : ℝ} (hε20 : ε2 ≤ ε0)
    (hερ : ∀ ε, 0 < ε → ε ≤ ε2 → c * ε ≤ ρ)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn
      (fun u : ℝ × (X → ℝ) => smJV F q0 (harm w ω) A0' ε u.1 u.2)
        (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hmain : ∀ ε, 0 < ε → ε ≤ ε2 → ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) →
      (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) →
      ∀ t, ‖smJV F q0 (harm w ω) A0' ε t (y t) - matX F q0 -
        ε • (smDx F q0 (harm z ω t) + smDuV F q0 (harm w ω) A0' t) - ε ^ 2 •
          orbitN2 F q0 (harm w ω) (harm z ω) (green (matX F q0) Minv (2 * Real.pi / ω)
            (orbitH2 F q0 (harm w ω) A0' (harm z ω))) t‖ ≤ C * ε ^ 3)
    (hlink : ∀ t, smDx F q0 (harm z ω t) + smDuV F q0 (harm w ω) A0' t =
      A0' + modReal (smA1V F q0 w z) ω t) (y : ℝ → ℝ → X → ℝ)
    (hy : ∀ ε, 0 < ε → ε ≤ ε2 →
      (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
      ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
        ε • (A0' *ᵥ y ε t)) t) :
    ∃ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → ℝ → Matrix X X ℂ), ∀ ε, 0 < ε → ε ≤ ε2 →
      physJ (matX F q0) A0' (smA1V F q0 w z) Rm ω ε =
        (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t)) ∧ Continuous (Rm ε) ∧
      (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) =
        trig Finset.univ twoHarmFreq (n2Coef F q0 A0' z w ω) ω t + (ε : ℂ) • R₃ ε t) ∧
      ∀ t, ‖R₃ ε t‖ ≤ C := by
  set A1 := smA1V F q0 w z with hA1
  set N2 := orbitN2 F q0 (harm w ω) (harm z ω) (green (matX F q0) Minv (2 * Real.pi / ω)
    (orbitH2 F q0 (harm w ω) A0' (harm z ω))) with hN2
  set Rm : ℝ → ℝ → Matrix X X ℝ := fun ε t => (ε ^ 2)⁻¹ • (smJV F q0 (harm w ω) A0' ε t (y ε t) -
    matX F q0 - ε • (A0' + modReal A1 ω t)) with hRmd
  set R₃ : ℝ → ℝ → Matrix X X ℂ := fun ε t =>
    (ε : ℂ)⁻¹ • ((Rm ε t).map (algebraMap ℝ ℂ) - (N2 t).map (algebraMap ℝ ℂ)) with hR₃d
  refine ⟨Rm, R₃, fun ε h0 h1 => ⟨?_, ?_, fun t => ?_, fun t => ?_⟩⟩
  · funext t
    simp only [physJ, hRmd, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h0.ne'), one_smul]
    abel
  · obtain ⟨-, hyb, hyd⟩ := hy ε h0 h1
    have hyc : Continuous (y ε) := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
    have hJ : Continuous fun t => smJV F q0 (harm w ω) A0' ε t (y ε t) :=
      (hJc ε h0.le (h1.trans hε20)).comp_continuous (continuous_id.prodMk hyc) fun t =>
        ⟨mem_univ _, mem_closedBall_zero_iff.2 ((hyb t).trans (hερ ε h0 h1))⟩
    exact ((hJ.sub continuous_const).sub ((continuous_const.add
      (TwoToOne.continuous_modReal A1 ω)).const_smul ε)).const_smul (ε ^ 2)⁻¹
  · rw [← ForcedOrbit.orbitN2_trig F q0 hω.ne' hL hR A0' z w t, hR₃d, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast h0.ne'), one_smul, add_sub_cancel]
  · obtain ⟨hyp, hyb, hyd⟩ := hy ε h0 h1
    have hb := hmain ε h0 h1 (y ε) hyp hyb hyd t
    have e : Rm ε t - N2 t = (ε ^ 2)⁻¹ • (smJV F q0 (harm w ω) A0' ε t (y ε t) - matX F q0 -
        ε • (smDx F q0 (harm z ω t) + smDuV F q0 (harm w ω) A0' t) - ε ^ 2 • N2 t) := by
      rw [hRmd, hlink t, smul_sub (ε ^ 2)⁻¹ _ (ε ^ 2 • N2 t), smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 h0.ne'), one_smul]
    rw [hR₃d, norm_smul, ← Matrix.map_sub _ (map_sub _), LTI.norm_map_algebraMap, e,
      norm_smul, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (by positivity)]
    calc ε⁻¹ * ((ε ^ 2)⁻¹ * ‖smJV F q0 (harm w ω) A0' ε t (y ε t) - matX F q0 -
          ε • (smDx F q0 (harm z ω t) + smDuV F q0 (harm w ω) A0' t) - ε ^ 2 • N2 t‖) ≤
          ε⁻¹ * ((ε ^ 2)⁻¹ * (C * ε ^ 3)) := by gcongr
      _ = C := by field_simp

set_option maxSynthPendingDepth 2 in
/-- **The variational matrix of the forced orbit in the form of `physJ`, uniformly over a family
of fields.** In the setting of `orbit_jacobian_second_family` for the phasor drive
`d = Re{ŵ e^{jωt}}` (`T = 2π/ω`) with first-order responses `(jωI − A₀(p)) z(p) = ∂_wF_p ŵ`,
`‖z(p)‖ ≤ Z_b`: the radius `c`, the threshold `ε₁` and the remainder bound `C_R` of
`orbit_physJ_second` are the same for every `p ∈ S`. -/
@[tmio T, powerlib_foundation] theorem orbit_physJ_second_family {P : Type*} {S : Set P}
    {F : P → (X → ℝ) × (U → ℝ) → X → ℝ} {q0 : P → (X → ℝ) × (U → ℝ)}
    {Minv A0' : P → Matrix X X ℝ} {z : P → X → ℂ} {r1 L1 r2 L2 r3 L3 r4 L4 : ℝ}
    (hr1 : 0 < r1) (hL1 : 0 ≤ L1)
    (hd1 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r1, HasFDerivAt (F p) (fderiv ℝ (F p) q) q)
    (hl1 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r1, ∀ q' ∈ Metric.closedBall (q0 p) r1,
      ‖fderiv ℝ (F p) q - fderiv ℝ (F p) q'‖ ≤ L1 * ‖q - q'‖) (hr2 : 0 < r2) (hL2 : 0 ≤ L2)
    (hd2 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r2,
      HasFDerivAt (jacX (F p)) (fderiv ℝ (jacX (F p)) q) q)
    (hl2 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r2, ∀ q' ∈ Metric.closedBall (q0 p) r2,
      ‖fderiv ℝ (jacX (F p)) q - fderiv ℝ (jacX (F p)) q'‖ ≤ L2 * ‖q - q'‖)
    (hr3 : 0 < r3) (hL3 : 0 ≤ L3) (hd3 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r3,
      HasFDerivAt (fderiv ℝ (F p)) (fderiv ℝ (fderiv ℝ (F p)) q) q)
    (hl3 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r3, ∀ q' ∈ Metric.closedBall (q0 p) r3,
      ‖fderiv ℝ (fderiv ℝ (F p)) q - fderiv ℝ (fderiv ℝ (F p)) q'‖ ≤ L3 * ‖q - q'‖)
    (hr4 : 0 < r4) (hL4 : 0 ≤ L4) (hd4 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r4,
      HasFDerivAt (fderiv ℝ (jacX (F p))) (fderiv ℝ (fderiv ℝ (jacX (F p))) q) q)
    (hl4 : ∀ p ∈ S, ∀ q ∈ Metric.closedBall (q0 p) r4, ∀ q' ∈ Metric.closedBall (q0 p) r4,
      ‖fderiv ℝ (fderiv ℝ (jacX (F p))) q - fderiv ℝ (fderiv ℝ (jacX (F p))) q'‖ ≤
        L4 * ‖q - q'‖)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {ω : ℝ} (hω : 0 < ω) (w : U → ℂ)
    (hL : ∀ p ∈ S, Minv p * (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) = 1)
    (hR : ∀ p ∈ S, (1 - expS (matX (F p) (q0 p)) (2 * Real.pi / ω)) * Minv p = 1)
    (hz : ∀ p ∈ S, ((ω : ℂ) * I) • z p - (matX (F p) (q0 p)).map (algebraMap ℝ ℂ) *ᵥ z p =
      fderivWC (F p) (q0 p) w) {CL B1 B2 DB BJ MA Zb : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ p ∈ S, ∀ (h : ℝ → X → ℝ) (H : ℝ), Continuous h → (∀ s, ‖h s‖ ≤ H) →
      ∀ t, ‖green (matX (F p) (q0 p)) (Minv p) (2 * Real.pi / ω) h t‖ ≤ CL * H)
    (hB1 : ∀ p ∈ S, ‖fderiv ℝ (F p) (q0 p)‖ ≤ B1)
    (hB2 : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ (F p)) (q0 p)‖ ≤ B2)
    (hDB : ∀ p ∈ S, ‖fderiv ℝ (jacX (F p)) (q0 p)‖ ≤ DB)
    (hBJ : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ (jacX (F p))) (q0 p)‖ ≤ BJ)
    (hMA : ∀ p ∈ S, ‖A0' p‖ ≤ MA) (hZ : ∀ p ∈ S, ‖z p‖ ≤ Zb) :
    ∃ c ε1 CR : ℝ, 0 < ε1 ∧ ∀ p ∈ S,
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F p ((q0 p).1 + y t,
          (q0 p).2 + ε • harm w ω t) + ε • (A0' p *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt (y ε) (F p ((q0 p).1 + y ε t, (q0 p).2 + ε • harm w ω t) +
          ε • (A0' p *ᵥ y ε t)) t) →
      ∃ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → ℝ → Matrix X X ℂ), ∀ ε, 0 < ε → ε ≤ ε1 →
        physJ (matX (F p) (q0 p)) (A0' p) (smA1V (F p) (q0 p) w (z p)) Rm ω ε =
          (fun t => smJV (F p) (q0 p) (harm w ω) (A0' p) ε t (y ε t)) ∧ Continuous (Rm ε) ∧
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) = trig Finset.univ twoHarmFreq
          (n2Coef (F p) (q0 p) (A0' p) (z p) w ω) ω t + (ε : ℂ) • R₃ ε t) ∧
        ∀ t, ‖R₃ ε t‖ ≤ CR := by
  have hT0 : 0 < 2 * Real.pi / ω := by positivity
  have hd := ForcedOrbit.continuous_harm w ω
  have hdp := ForcedOrbit.harm_periodic w hω.ne'
  have hlk : ∀ p ∈ S, _ := fun p hp => ForcedOrbit.smooth_link_vec (F p) (q0 p) hω.ne' hd hdp
    (ForcedOrbit.harm_drive (F p) (q0 p) w hω.ne').2.2.1
    (ForcedOrbit.harm_drive (F p) (q0 p) w hω.ne').2.2.2 (hz p hp) (A0' p)
  obtain ⟨c, C, ε1, hc, hC, hε1, hmain⟩ := ForcedOrbit.orbit_jacobian_second_family
    (yp := fun p => harm (z p) ω) hr1 hL1 hd1 hl1 hr2 hL2 hd2 hl2 hr3 hL3 hd3 hl3 hr4 hL4 hd4 hl4
    hF0 hd hT0 hdp hL hR hCL0 hCL hB1 hB2 hDB hBJ hMA (fun p hp => (hlk p hp).2.2.2.2.1)
    (fun p hp => (hlk p hp).2.2.2.2.2.1)
    (fun p hp t => (norm_harm_le (z p) ω t).trans
      (mul_le_mul_of_nonneg_left (hZ p hp) two_pos.le))
  obtain ⟨K, ρ, ε0, KJ, KD, -, hρ0, hε0, -, -, hest⟩ := ForcedOrbit.smooth_estimates_family hr1
    hL1 hd1 hl1 hr2 hL2 hd2 hl2 hF0 hd (norm_harm_le w ω) hMA hDB
  refine ⟨c, min ε1 (min ε0 (ρ / (c + 1))), C, lt_min hε1 (lt_min hε0 (by positivity)),
    fun p hp => ⟨fun ε h0 h1 => (hmain p hp ε h0 (h1.trans (min_le_left _ _))).1,
      fun y hy => orbit_physJ_point hω w (hL p hp) (hR p hp) (z p) (A0' p)
        ((min_le_right _ _).trans (min_le_left _ _)) (fun ε h0 h1 => ?_) (hest p hp).2.2.2.2.1
        (fun ε h0 h1 => (hmain p hp ε h0 (h1.trans (min_le_left _ _))).2)
        (hlk p hp).2.2.2.2.2.2 y hy⟩⟩
  have h2 : ε ≤ ρ / (c + 1) := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h2
  nlinarith

/-- **The variational matrix of the forced orbit in the form of `physJ`, to second order.** A
field `C⁴` at an equilibrium `q₀` with `I − e^{TA₀}` invertible (`T = 2π/ω`), the phasor drive
`d = Re{ŵ e^{jωt}}` and its first-order response `(jωI − A₀) z = ∂_wF ŵ`: for every family of
forced orbits `y_ε` (radius `cε`, `ε ∈ (0, ε₁]`) the variational matrix along `y_ε` is
`physJ` with `A₁ = D_x(∂ₓF) z + D_w(∂ₓF) ŵ` (`smA1V`) and an `ε²` remainder `R_ε` that is
continuous and equals `N₂ + εR₃` with `‖R₃‖ ≤ C_R` and `N₂` the harmonic sum `n2Coef`
(`orbitN2_trig`, `orbit_jacobian_second`, `smooth_link_vec`). -/
@[tmio T, powerlib_foundation] theorem orbit_physJ_second {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)}
    (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω) (w : U → ℂ)
    {Minv : Matrix X X ℝ} (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (A0' : Matrix X X ℝ) :
    ∃ c ε1 CR : ℝ, 0 < ε1 ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
          ε • (A0' *ᵥ y ε t)) t) →
      ∃ (Rm : ℝ → ℝ → Matrix X X ℝ) (R₃ : ℝ → ℝ → Matrix X X ℂ), ∀ ε, 0 < ε → ε ≤ ε1 →
        physJ (matX F q0) A0' (smA1V F q0 w z) Rm ω ε =
          (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t)) ∧ Continuous (Rm ε) ∧
        (∀ t, (Rm ε t).map (algebraMap ℝ ℂ) =
          trig Finset.univ twoHarmFreq (n2Coef F q0 A0' z w ω) ω t + (ε : ℂ) • R₃ ε t) ∧
        ∀ t, ‖R₃ ε t‖ ≤ CR := by
  have hJ3 : ContDiffAt ℝ 3 (jacX F) q0 :=
    (hF.fderiv_right (m := 3) (by norm_num)).clm_comp contDiffAt_const
  obtain ⟨r1, L1, hr1, hL1, hd1, hl1⟩ := ForcedOrbit.exists_lipschitz_ball (hF.of_le (by norm_num))
  obtain ⟨r2, L2, hr2, hL2, hd2, hl2⟩ := ForcedOrbit.exists_lipschitz_ball (hJ3.of_le (by norm_num))
  obtain ⟨r3, L3, hr3, hL3, hd3, hl3⟩ :=
    ForcedOrbit.exists_lipschitz_ball (hF.fderiv_right (m := 2) (by norm_num))
  obtain ⟨r4, L4, hr4, hL4, hd4, hl4⟩ :=
    ForcedOrbit.exists_lipschitz_ball (hJ3.fderiv_right (m := 2) (by norm_num))
  obtain ⟨CL, hCL0, hCL⟩ := ForcedOrbit.green_bound (matX F q0) Minv
    (T := 2 * Real.pi / ω) (by positivity)
  obtain ⟨c, ε1, CR, hε1, h⟩ := orbit_physJ_second_family (S := (univ : Set Unit))
    (F := fun _ => F) (q0 := fun _ => q0) (Minv := fun _ => Minv) (A0' := fun _ => A0')
    (z := fun _ => z) hr1 hL1 (fun _ _ => hd1) (fun _ _ => hl1) hr2 hL2 (fun _ _ => hd2)
    (fun _ _ => hl2) hr3 hL3 (fun _ _ => hd3) (fun _ _ => hl3) hr4 hL4 (fun _ _ => hd4)
    (fun _ _ => hl4) (fun _ _ => hF0) hω w (fun _ _ => hL) (fun _ _ => hR) (fun _ _ => hz) hCL0
    (fun _ _ => hCL) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨c, ε1, CR, hε1, h () trivial⟩

/-- **A simple mode of the forced orbit at second order, in closed form.** A field `C⁴` at an
equilibrium `q₀`, the phasor drive `d = Re{ŵ e^{jωt}}`, `I − e^{TA₀}` invertible, `z` the
first-order response `(jωI − A₀) z = ∂_wF ŵ`, `A₁ = D_x(∂ₓF) z + D_w(∂ₓF) ŵ` (`smA1V`), and
complex modal coordinates `L A₀ R = diag λ` with the mode `m = inl ()` simple. For every family of
forced orbits `y_ε` (radius `cε`) and all small `ε > 0` the monodromy of the variational
equation along `y_ε` has a multiplier within `K_μ ε³` of `e^{T(λ_m + ε A'_mm + ε² ν₂)}`,
`A' = L A₀' R`, `ν₂ = s₂(m) + δ(m) + (L N̄₂ R)_mm` with the mean
`N̄₂ = D(∂ₓF)[(x̄₂, 0)] + ¼ Re D²(∂ₓF)[(z, ŵ), (z̄, ŵ̄)]`, `x̄₂ = −A₀⁻¹ h̄₂`,
`h̄₂ = ¼ Re D²F[(z, ŵ), (z̄, ŵ̄)]` (`n2Mean`); every multiplier within `r` of `e^{Tλ_m}` is that
close to it (`orbit_physJ_second`, `physJ_simple`, `sum_twoHarmFreq`). -/
@[tmio T, powerlib_foundation] theorem orbit_simple {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (A0' : Matrix X X ℝ) (L : Matrix (Unit ⊕ Z) X ℂ) (R : Matrix X (Unit ⊕ Z) ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {lam : Unit ⊕ Z → ℂ}
    (hΛ : L * (matX F q0).map (algebraMap ℝ ℂ) * R = diagonal lam)
    (hnr : ∀ k, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr k)) ≠
      cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))) :
    ∃ c ε1 Kμ r : ℝ, 0 < ε1 ∧ 0 < r ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t) +
          ε • (A0' *ᵥ y ε t)) t) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) +
          ε * (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * smA1V F q0 w z * R)
            (L * (smA1V F q0 w z).map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            detuneShift lam (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) +
            (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()))))‖ ≤
          Kμ * ε ^ 3) ∧
      ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) A0' ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))‖ ≤ r →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) +
          ε * (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * smA1V F q0 w z * R)
            (L * (smA1V F q0 w z).map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            detuneShift lam (L * A0'.map (algebraMap ℝ ℂ) * R) (Sum.inl ()) +
            (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()))))‖ ≤
          Kμ * ε ^ 3 := by
  obtain ⟨c, ε1, CR, hε1, hex, hfam⟩ := orbit_physJ_second hF hF0 hω w hL hR hz A0'
  obtain ⟨Kμ, r, hr, hsim⟩ := physJ_simple L R hLR hRL hΛ hω hnr A0' (smA1V F q0 w z)
    Finset.univ twoHarmFreq (n2Coef F q0 A0' z w ω) hε1 CR
  refine ⟨c, ε1, Kμ, r, hε1, hr, hex, fun y hy => ?_⟩
  obtain ⟨Rm, R₃, hRR⟩ := hfam y hy
  filter_upwards [hsim Rm R₃ (fun ε h0 h1 => (hRR ε h0 h1).2.1)
    (fun ε h0 h1 => (hRR ε h0 h1).2.2.1) (fun ε h0 h1 => (hRR ε h0 h1).2.2.2),
    Ioc_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
  rw [sum_twoHarmFreq, (hRR ε h0 h1).1] at hε
  exact hε

end Orbit

end powerlib.ParametricResonance.SecondOrderAveraging
