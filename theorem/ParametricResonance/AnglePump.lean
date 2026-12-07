import theorem.ParametricResonance.CombinationDetuned
import theorem.ParametricResonance.PortDisturbance

/-! # The grid-angle pump of a grid-synchronized field: forced response, combination resonance
of the forced orbit, and row shares

Three generic complements for a smooth field `F(x, w)` whose grid angle is pumped,
`θ_g = ε Re{θ̂ e^{jωt}}`.
* **Rotation invariance.** A grid-synchronized field is invariant under the joint shift of its
  absolute angle states (`e`) and the grid angle (`uAng`). The consequences are the existing
  `ForcedOrbit.fderivW_shift` (`∂F/∂θ_g = −A₀ e`), `smMwV_shift`, `forced_gridSrc` and
  `smA1V_gridSrc`; here the field is the phasor form of its grid-referred slice
  (`phasor_of_shift`), so every end-to-end statement of `PortDisturbance` applies to it, and the
  forced response has the closed form `z = θ̂ (e − jω (jωI − A₀)⁻¹ e)` (`forced_angle`).
* **Combination resonance of the forced orbit.** `CombinationAveraging` decides the sum and
  difference resonances of `A₀ + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R_ε(t)`. For a `C³` field the
  variational matrix along the forced orbit has this form with `A₁ = D_x(∂ₓF) z + D_w(∂ₓF) ŵ`
  (`ForcedOrbit.orbit_variational`); the forced orbit exists because the combination resonance
  keeps `1` off the spectrum of `e^{TA₀}` (`exists_minv_of_modalForm`). For a rotation-invariant
  field pumped through `θ_g` both resonances are stated with the relative response
  (`orbit_angle_stable`, `orbit_angle_unstable`, `orbit_angle_combination_stable`,
  `orbit_angle_combination_unstable`), and again with the modal premise built from eigen-data of
  `A₀` alone (`orbit_angle_eig`, `orbit_angle_combination_eig`), so that a concrete field needs
  only its rotation invariance, its smoothness, the equilibrium and the modal data.
* **Row shares.** The pump coefficient `g = u A₁ r̄ = Σ_ik Γ_ik` (`Element.sum_contribution`)
  splits over any set `S` of rows and its complement (`rowPart_add_compl`); the share of `S` is
  `Re(part/g)`, and the shares of `S` and `Sᶜ` add to one (`rowShare_add_compl`).

Scope.
* `F : ℝ^X × W → ℝ^X` with finite `X` and a real normed input space `W` (`ℝ^{Fin 2}` for the grid
  phasor `(V, θ_g)` of `ForcedOrbit.gridSrc`); `C³` at an equilibrium `q₀`; drive
  `w₀ + ε d(t)`, harmonic to first order (`ForcedOrbit.harm_drive`, `ForcedOrbit.cos_drive`).
* Combination resonance: complex modal coordinates `Q A₀ P = modalForm α A_s`
  (`CombinationAveraging.modalForm`), exact resonance `α₁ − α₂ = ω`, non-resonance
  `e^{jα₁T} ≠ e^{−jα₁T}`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`; the sum resonance uses
  `α = (Ω_l, −Ω_m)`, the difference resonance `α = (Ω_l, Ω_m)` (`CombinationAveraging`).
* Eigen-data versions: principal resonance on `|X| = m + 2` with the pair `±jΩ` geometrically
  simple and the rest of the spectrum in the open left half plane
  (`ForcedOrbit.stable_modal_of_hurwitz`); combination resonance with the two pairs `±jα_i`
  geometrically simple and the rest stable (`CombinationDetuned.modal_of_eig`), the pump at the
  exact resonance and no detuning of `ω`.
* Row shares: any finite index type, any rows `u`, columns `r` and modulation `A₁`; the split
  applies to `g`, to `h = u A₁ r` (`Element.pumpBar`) and so to both factors of `K±`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05), §1.1 (the pump
`θ_g = ε cos ω_p t` as an additive input, `A₁ = Σ_l (∂A/∂x_l) z_l + ∂A/∂θ_g`,
`z = (jω_pI − A₀)⁻¹B`), §1.3 (the share of the GFM rows in the coupling coefficient), Appendix B
(`frame.py`: `analyse_pair`, `gfm_row_share`); "网络振子参数共振的通用形式表述"
(network_paper_general_form, 2026-12-05) §3–§4 for the combination slow flows, which restate
Chikmagalur & Bamieh, arXiv:2406.11117v1, Appendix A and Theorem 1.

Results.
* `phasor_of_shift` — a field invariant under the joint shift along `(e, uAng)` is
  `PortDisturbance.phasor` of its slice at `θ_g = 0`.
* `forced_angle` — with `jωI − A₀` invertible, `z = θ̂ (e − jω (jωI − A₀)⁻¹ e)` solves the forced
  equation of the angle source `gridSrc 0 θ̂`.
* `exists_minv_of_modalForm` — under the combination resonance `1 − e^{TA₀}` is invertible.
* `orbit_physJ` — the forced orbit of a `C³` field under a harmonic drive exists for small `ε`
  and its variational matrix has the form `physJ` (`A₀ + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R_ε`).
* `orbit_combination_stable`, `orbit_combination_unstable` — the combination resonance of the
  forced orbit of a `C³` field: the slow flow Hurwitz gives all Floquet multipliers of the forced
  orbit inside the unit circle; a slow-flow root with `Re μ_s > 0` gives Floquet instability.
* `angle_drive` — the grid-angle pump of a rotation-invariant field as a drive of the
  forced-orbit theorems: source, modulation, forced response `z + θ̂ e` from the relative response
  `z`, and `A₁ = D_x(∂ₓF) z`.
* `orbit_angle_stable`, `orbit_angle_unstable` — principal resonance of a rotation-invariant `C³`
  field under `θ_g = ε Re{θ̂ e^{j2Ωt}}` (`ForcedOrbit.smooth_orbit_floquet_stable_vec`,
  `smooth_orbit_floquet_unstable_vec`); `orbit_angle_combination_stable`,
  `orbit_angle_combination_unstable` — the combination resonance under the same pump.
* `orbit_angle_eig` — the principal resonance in eigen-data (`λ₁ = u A₀' r`, `g = u A₁ r̄`:
  `Re λ₁ < 0`, `|g/2| < |λ₁|` give a Floquet-stable forced orbit, `|λ₁| < |g/2|` an unstable one);
  `orbit_angle_combination_eig` — the combination resonance in eigen-data
  (`σ_l`, `σ_m`, `Δ` from `υ_i A₀' ρ_i`, `c₁ = υ₁ A₁ ρ₂`, `c₂ = υ₂ Ā₁ ρ₁`; Hurwitz slow flow:
  stable; a slow-flow root with `Re μ_s > 0`: unstable, with the Floquet eigenvector near
  `w₁ρ₁ + w₂ρ₂`; `CombinationDetuned.eig_detuned_stable`, `eig_detuned_unstable`).
* `contDiff_ofReal`, `contDiff_re`, `contDiff_im`, `contDiff_conj`, `contDiff_cexp` — complex
  phasor operations as smooth real maps, registered for `fun_prop`.
* `rowPart`, `rowPart_eq`, `rowPart_add_compl`, `rowPart_star_add_compl`, `rowShare`,
  `rowShare_add_compl`, `rowPart_eq_rowShare` — row parts and row shares.

Corrections.
* None: the source writes `z = (jω_pI − A₀)⁻¹B`, as `frame.py` computes it, and this holds.
  Precision added: with `B = −A₀ e` (`ForcedOrbit.fderivW_shift`) it is
  `z = e − jω_p (jω_pI − A₀)⁻¹ e` (`forced_angle`), with the limits `z → e` as `ω_p → 0` (the
  angles follow a slow grid angle) and `z → 0` as `ω_p → ∞`; the form `−e + jω_p(…)⁻¹e` has the
  wrong sign.

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs (forced response, Floquet multipliers of
the forced orbit) and on the element decomposition of the coupling coefficients.
-/

noncomputable section
namespace powerlib.ParametricResonance.AnglePump
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (expS physLeft physRight physJ)
open Transform (complexSymm)
open TwoToOne (modReal)
open Combination (slowMatrix charFun)
open CombinationAveraging (modalForm)
open ForcedOrbit (matX smDx smMwV smJV harm DxC ofv fderivWC gridSrc uAng uMag)

/-! ### Complex phasor arithmetic as smooth real maps

The fields of grid-connected converters are written with complex phasors. As maps of real
variables, `ofReal`, `re`, `im`, conjugation and `exp` are smooth (they are real-linear, or `exp`);
registered for `fun_prop`. -/

section Smooth

/-- `x ↦ (x : ℂ)` is smooth over `ℝ`. -/
@[fun_prop, tmio T, powerlib_foundation] theorem contDiff_ofReal {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff

/-- `Re` is smooth over `ℝ`. -/
@[fun_prop, tmio T, powerlib_foundation] theorem contDiff_re {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => z.re) := Complex.reCLM.contDiff

/-- `Im` is smooth over `ℝ`. -/
@[fun_prop, tmio T, powerlib_foundation] theorem contDiff_im {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => z.im) := Complex.imCLM.contDiff

/-- Conjugation is smooth over `ℝ`. -/
@[fun_prop, tmio T, powerlib_foundation] theorem contDiff_conj {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => starRingEnd ℂ z) := Complex.conjCLE.contDiff

/-- `exp` is smooth over `ℝ`. -/
@[fun_prop, tmio T, powerlib_foundation] theorem contDiff_cexp {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => Complex.exp z) := Complex.contDiff_exp (𝕜 := ℝ)

end Smooth

/-! ### Rotation invariance -/

section Shift

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- A field invariant under the joint shift of the angle states `e` and the grid angle is the
phasor form of its slice at `θ_g = 0`: `F(x, (V, θ_g)) = F(x − θ_g e, (V, 0))`. -/
@[tmio T, powerlib_foundation] theorem phasor_of_shift {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q) :
    F = PortDisturbance.phasor (fun p => F (p.1, ![p.2, 0])) e := by
  funext q
  rw [← hinv q (-q.2 1)]
  simp only [PortDisturbance.phasor]
  congr 1
  ext i
  · simp [sub_eq_add_neg]
  · fin_cases i <;> simp [uAng]

/-- The forced response to the grid-angle source `θ̂` in closed form: with `jωI − A₀` invertible,
`z = θ̂ (e − jω (jωI − A₀)⁻¹ e)` solves `(jωI − A₀) z = ∂_wF(0, θ̂)`. -/
@[tmio T, powerlib_foundation] theorem forced_angle {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : DifferentiableAt ℝ F q0) (θ : ℂ) (ω : ℝ)
    (hM : IsUnit (((ω : ℂ) * I) • (1 : Matrix X X ℂ) - (matX F q0).map (algebraMap ℝ ℂ)).det) :
    ((ω : ℂ) * I) • (θ • (ofv e - ((ω : ℂ) * I) • ((((ω : ℂ) * I) • (1 : Matrix X X ℂ) -
        (matX F q0).map (algebraMap ℝ ℂ))⁻¹ *ᵥ ofv e))) -
      (matX F q0).map (algebraMap ℝ ℂ) *ᵥ (θ • (ofv e - ((ω : ℂ) * I) •
        ((((ω : ℂ) * I) • (1 : Matrix X X ℂ) - (matX F q0).map (algebraMap ℝ ℂ))⁻¹ *ᵥ
          ofv e))) = fderivWC F q0 (gridSrc 0 θ) := by
  set M := ((ω : ℂ) * I) • (1 : Matrix X X ℂ) - (matX F q0).map (algebraMap ℝ ℂ) with hMdef
  set A := (matX F q0).map (algebraMap ℝ ℂ) with hA
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  refine (ForcedOrbit.forced_gridSrc hinv hF 0 θ ω _).2 ?_
  have hz : θ • (ofv e - ((ω : ℂ) * I) • (M⁻¹ *ᵥ ofv e)) - θ • ofv e =
      -(θ * ((ω : ℂ) * I)) • (M⁻¹ *ᵥ ofv e) := by
    rw [smul_sub, sub_sub_cancel_left, smul_smul, neg_smul]
  have hMv : M *ᵥ (M⁻¹ *ᵥ ofv e) = ofv e := by rw [mulVec_mulVec, hMM, one_mulVec]
  have hsplit : ∀ v : X → ℂ, ((ω : ℂ) * I) • v - A *ᵥ v = M *ᵥ v := fun v => by
    rw [hMdef, sub_mulVec, smul_mulVec, one_mulVec]
  rw [hz, hsplit, mulVec_smul, hMv, zero_smul, zero_sub, neg_smul, mul_comm]

end Shift

/-! ### The combination resonance of the forced orbit -/

section Combination

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Under the combination resonance (`e^{jα₁T} = e^{jα₂T} = c` with `c ≠ c̄`) and
`ρ(e^{TA_s}) < 1`, `1` is not a multiplier of `e^{TA₀}`: `1 − e^{TA₀}` is invertible. -/
@[tmio T, powerlib_foundation] theorem exists_minv_of_modalForm
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A : Matrix X X ℝ} {α : Fin 2 → ℝ}
    {As : Matrix Y Y ℝ} (hA : Q * A.map (algebraMap ℝ ℂ) * P = modalForm α As) {ω : ℝ}
    (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ Minv : Matrix X X ℝ, Minv * (1 - expS A (2 * Real.pi / ω)) = 1 ∧
      (1 - expS A (2 * Real.pi / ω)) * Minv = 1 := by
  set T := 2 * Real.pi / ω with hT
  set c := Complex.exp ((α 0 * T : ℝ) * I) with hc
  have hres := CombinationAveraging.exp_resonant hω.ne' (n := 1)
    (by rw [hα, Int.cast_one, one_mul])
  have hc1 : c ≠ 1 := by
    intro h1
    apply hcc
    rw [Complex.exp_neg, ← hc, h1, inv_one]
  have hcb1 : Complex.exp (-((α 0 * T : ℝ) * I)) ≠ 1 := by
    intro h1
    apply hc1
    rw [hc, ← inv_inv (Complex.exp _), ← Complex.exp_neg, h1, inv_one]
  have hdiag : IsUnit (1 - diagonal fun i : Fin 2 => Complex.exp ((α i * T : ℝ) * I)) := by
    rw [← diagonal_one, diagonal_sub, Matrix.isUnit_iff_isUnit_det, det_diagonal,
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [hres i, sub_ne_zero]
    exact hc1.symm
  have hdiag' : IsUnit (1 - diagonal fun i : Fin 2 => Complex.exp (-((α i * T : ℝ) * I))) := by
    rw [← diagonal_one, diagonal_sub, Matrix.isUnit_iff_isUnit_det, det_diagonal,
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have e : Complex.exp (-((α i * T : ℝ) * I)) = Complex.exp (-((α 0 * T : ℝ) * I)) := by
      rw [Complex.exp_neg, Complex.exp_neg, hres i]
    rw [e, sub_ne_zero]
    exact hcb1.symm
  have hmap1 : ∀ E : Matrix Y Y ℝ, (1 - E).map (algebraMap ℝ ℂ) = 1 - E.map (algebraMap ℝ ℂ) :=
    fun E => by rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
  have hs : IsUnit (1 - (expS As T).map (algebraMap ℝ ℂ)) := by
    rw [← hmap1]
    exact (LTI.isUnit_one_sub_of_spectralRadius_lt_one hρ).map (algebraMap ℝ ℂ).mapMatrix
  set D := NormedSpace.exp ((T : ℂ) • modalForm α As) with hDdef
  have hD : IsUnit (1 - D) := by
    have h2 : (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) - fromBlocks (diagonal fun i : Fin 2 =>
        Complex.exp (-((α i * T : ℝ) * I))) 0 0 ((expS As T).map (algebraMap ℝ ℂ)) =
        fromBlocks (1 - diagonal fun i : Fin 2 => Complex.exp (-((α i * T : ℝ) * I))) 0 0
          (1 - (expS As T).map (algebraMap ℝ ℂ)) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    have h1 : (1 : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ) -
        NormedSpace.exp ((T : ℂ) • modalForm α As) =
        fromBlocks (1 - diagonal fun i : Fin 2 => Complex.exp ((α i * T : ℝ) * I)) 0 0
          (1 - fromBlocks (diagonal fun i : Fin 2 => Complex.exp (-((α i * T : ℝ) * I))) 0 0
            ((expS As T).map (algebraMap ℝ ℂ))) := by
      rw [CombinationAveraging.exp_modalForm]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [hDdef, h1, h2]
    exact Matrix.isUnit_fromBlocks_zero₂₁.2
      ⟨hdiag, Matrix.isUnit_fromBlocks_zero₂₁.2 ⟨hdiag', hs⟩⟩
  have hE : (expS A T).map (algebraMap ℝ ℂ) = P * D * Q := by
    rw [hDdef, ← CombinationAveraging.modal_expS hPQ hQP hA T, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hmap : (1 - expS A T).map (algebraMap ℝ ℂ) = P * (1 - D) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ, ← hE, ← RingHom.mapMatrix_apply,
      map_sub, map_one, RingHom.mapMatrix_apply]
  have hDinv : (1 - D) * (1 - D)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hD)
  have hright : (1 - expS A T).map (algebraMap ℝ ℂ) * (P * (1 - D)⁻¹ * Q) = 1 := by
    rw [hmap, show P * (1 - D) * Q * (P * (1 - D)⁻¹ * Q) =
        P * (1 - D) * (Q * P) * (1 - D)⁻¹ * Q by simp only [Matrix.mul_assoc], hQP,
      Matrix.mul_one, Matrix.mul_assoc P, hDinv, Matrix.mul_one, hPQ]
  have hdet : IsUnit (1 - expS A T).det := by
    have hu := Matrix.isUnit_det_of_right_inverse hright
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
    rw [isUnit_iff_ne_zero] at hu ⊢
    exact fun h => hu (by rw [h, map_zero])
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  exact ⟨↑U⁻¹, by rw [← hU]; exact U.inv_mul, by rw [← hU]; exact U.mul_inv⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The variational matrix of the forced orbit.** A `C³` field `F` with an equilibrium `q₀`, a
drive `w₀ + ε d(t)` harmonic to first order at `ω` (`∂_wF d = Re{β e^{jωt}}`,
`D_w(∂ₓF) d = Re{G e^{jωt}}`), `1 − e^{TA₀}` invertible (`T = 2π/ω`) and the forced response
`(jωI − A₀) z = β`: for small `ε > 0` the forced orbit exists (unique in the ball of radius `cε`)
and its variational matrix is `A₀ + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R_ε(t)` (`physJ`) with
`A₁ = D_x(∂ₓF) z + G` and `R_ε` continuous and uniformly bounded
(`ForcedOrbit.orbit_variational` with `smooth_estimates_vec` and `smooth_link_vec`). -/
@[tmio T, powerlib_foundation] theorem orbit_physJ {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    {d : ℝ → W} (hd : Continuous d) (hdp : ∀ t, d (t + 2 * Real.pi / ω) = d t) {β : X → ℂ}
    {G : Matrix X X ℂ} (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β ω t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G ω t) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β) (A0' : Matrix X X ℝ) :
    ∃ c ε1 CR, 0 ≤ c ∧ 0 < ε1 ∧ ∃ Rm : ℝ → ℝ → Matrix X X ℝ,
      (∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → (∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
        ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
            (fun t => smJV F q0 d A0' ε t (y t)) =
              physJ (matX F q0) A0' (DxC (smDx F q0) z + G) Rm ω ε := by
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ0, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    ForcedOrbit.smooth_estimates_vec hF hF0 hd ha A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ :=
    ForcedOrbit.smooth_link_vec F q0 hω.ne' hd hdp hβ hG hz A0'
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ := ForcedOrbit.orbit_variational
    (by positivity) hL hR hb hbp hK hρ0 hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd A0' _
    hlink
  refine ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, fun ε h0 h1 => ⟨?_, fun y hy1 hy2 hy3 => ?_⟩⟩
  · simpa only [ForcedOrbit.smNV_rhs] using (hmain ε h0 h1).1
  · exact (hmain ε h0 h1).2 y hy1 hy2 (by simpa only [ForcedOrbit.smNV_rhs] using hy3)

/-- **Combination resonance of the forced orbit, stability.** A `C³` field `F` with an
equilibrium `q₀` and a drive `w₀ + ε d(t)` that is harmonic to first order at `ω`
(`∂_wF d = Re{β e^{jωt}}`, `D_w(∂ₓF) d = Re{G e^{jωt}}`), state perturbation `εA₀'`; complex modal
coordinates of `A₀ = ∂ₓF(q₀)` with the combination resonance `α₁ − α₂ = ω`, the non-resonance
`e^{jα₁T} ≠ e^{−jα₁T}` and `ρ(e^{TA_s}) < 1` (`CombinationAveraging.combination_stable`); `z` the
first-order forced response `(jωI − A₀) z = β`, and `A₁ = D_x(∂ₓF) z + G`. If the slow flow
`charFun σ_l σ_m Δ (c₁c₂/4)` is Hurwitz, then for all small `ε > 0` the forced orbit exists
(unique in the ball of radius `cε`) and every Floquet multiplier of its variational equation lies
inside the unit circle. -/
@[tmio T, powerlib_foundation] theorem orbit_combination_stable {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    {d : ℝ → W} (hd : Continuous d) (hdp : ∀ t, d (t + 2 * Real.pi / ω) = d t) {β : X → ℂ}
    {G : Matrix X X ℂ} (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β ω t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G ω t)
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * (matX F q0).map (algebraMap ℝ ℂ) * P = modalForm α As) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * (DxC (smDx F q0) z + G) * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * (DxC (smDx F q0) z + G).map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    (hH : ∀ μ, charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modalForm hPQ hQP hA hω hα hcc hρ
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ :=
    orbit_physJ hF hF0 hω hd hdp hβ hG hL hR hz A0'
  have h := CombinationAveraging.combination_stable hPQ hQP hA hω hα hcc hρ A0' _ Rm hε1 hRc hRb
    hσl hσm hΔ hc₁ hc₂ hH
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    exact hε

/-- **Combination resonance of the forced orbit, instability, with the unstable eigenvector.**
Under the hypotheses of `orbit_combination_stable`, a slow-flow root `μ_s` with `Re μ_s > 0` gives,
for all small `ε > 0` and the forced orbit `y`, a Floquet multiplier `|μ| > 1` of the variational
equation of `y` with eigenvector `P w`: `‖w_rest‖ ≤ C_v ε ‖w_cluster‖`, so up to `O(ε)` it lies in
the span of the two cluster columns of `P`, and its amplitudes satisfy
`‖(M − μ_s) w_cluster‖ ≤ C_v √ε ‖w_cluster‖` with `M = slowMatrix σ_l σ_m Δ 1 c₁ c₂`. -/
@[tmio T, powerlib_foundation] theorem orbit_combination_unstable {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    {d : ℝ → W} (hd : Continuous d) (hdp : ∀ t, d (t + 2 * Real.pi / ω) = d t) {β : X → ℂ}
    {G : Matrix X X ℂ} (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β ω t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G ω t)
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * (matX F q0).map (algebraMap ℝ ℂ) * P = modalForm α As) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * (DxC (smDx F q0) z + G) * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * (DxC (smDx F q0) z + G).map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    {μs : ℂ} (hμs : charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μs = 0)
    (hre : 0 < μs.re) :
    ∃ c Cv, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∃ (μ : ℂ) (w : Fin 2 ⊕ (Fin 2 ⊕ Y) → ℂ), 1 < ‖μ‖ ∧ w ∘ Sum.inl ≠ 0 ∧
          ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ ∧
          ‖(slowMatrix σl σm Δ 1 c₁ c₂ - μs • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
            (w ∘ Sum.inl)‖ ≤ Cv * √ε * ‖w ∘ Sum.inl‖ ∧
          (Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) := by
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modalForm hPQ hQP hA hω hα hcc hρ
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ :=
    orbit_physJ hF hF0 hω hd hdp hβ hG hL hR hz A0'
  obtain ⟨Cv, h⟩ := CombinationAveraging.combination_unstable hPQ hQP hA hω hα hcc
    (CombinationAveraging.nonres_of_spectralRadius hρ (Complex.norm_exp_ofReal_mul_I _)) A0' _ Rm
    hε1 hRc hRb hσl hσm hΔ hc₁ hc₂ hμs hre
  refine ⟨c, Cv, hc, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    exact hε

end Combination

/-! ### End to end under the grid-angle pump -/

section Angle

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The grid-angle pump as a drive.** For a field invariant under the joint shift of its angle
states `e` and `θ_g`, the pump `θ_g = ε Re{θ̂ e^{jωt}}` (`harm (gridSrc 0 θ̂) ω`) is a periodic
drive with source `∂_wF θ̂` and modulation `D_w(∂ₓF) θ̂` (`ForcedOrbit.harm_drive`); the relative
response `z` of `(jωI − A₀) z = −jωθ̂ e` gives the forced response `z + θ̂ e`
(`ForcedOrbit.forced_gridSrc`), and `A₁ = D_x(∂ₓF)(z + θ̂ e) + D_w(∂ₓF) θ̂ = D_x(∂ₓF) z`
(`ForcedOrbit.smA1V_gridSrc`). -/
@[tmio T, powerlib_foundation] theorem angle_drive {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 2 F q0) (θ : ℂ) {ω : ℝ} (hω : ω ≠ 0)
    {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = -((((ω : ℂ) * I) * θ) •
      ofv e)) :
    Continuous (harm (gridSrc 0 θ) ω) ∧
      (∀ t, harm (gridSrc 0 θ) ω (t + 2 * Real.pi / ω) = harm (gridSrc 0 θ) ω t) ∧
      (∀ t, fderiv ℝ F q0 (0, harm (gridSrc 0 θ) ω t) = harm (fderivWC F q0 (gridSrc 0 θ)) ω t) ∧
      (∀ t, smMwV F q0 (harm (gridSrc 0 θ) ω t) =
        modReal (DxC (smMwV F q0) (gridSrc 0 θ)) ω t) ∧
      ((ω : ℂ) * I) • (z + θ • ofv e) - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ (z + θ • ofv e) =
        fderivWC F q0 (gridSrc 0 θ) ∧
      DxC (smDx F q0) (z + θ • ofv e) + DxC (smMwV F q0) (gridSrc 0 θ) = DxC (smDx F q0) z := by
  obtain ⟨h1, h2, h3, h4⟩ := ForcedOrbit.harm_drive F q0 (gridSrc 0 θ) hω
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · refine (ForcedOrbit.forced_gridSrc hinv (hF.differentiableAt (by norm_num)) 0 θ ω _).2 ?_
    rw [add_sub_cancel_right, zero_smul, zero_sub]
    exact hz
  · have h := ForcedOrbit.smA1V_gridSrc hinv hF 0 θ z
    rw [zero_smul, add_zero] at h
    exact h

/-- **Principal resonance under the grid-angle pump, stability.** A `C³` field invariant under
the joint shift of its angle states `e` and `θ_g`, an equilibrium `q₀` with a critical pair `±jΩ`
(modal data as for `ForcedOrbit.smooth_orbit_floquet_stable_vec`), the pump
`θ_g = ε Re{θ̂ e^{j2Ωt}}`, the relative response `(j2ΩI − A₀) z = −j2Ωθ̂ e`, and
`A₁ = D_x(∂ₓF) z`: if `|u A₁ r̄/2| < |u A₀' r|` with `Re(u A₀' r) < 0`, then for all small `ε > 0`
the forced orbit exists and all its Floquet multipliers lie inside the unit circle. -/
@[tmio T, powerlib_foundation] theorem orbit_angle_stable {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {Ω : ℝ}
    (hΩ : 0 < Ω) (θ : ℂ) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -(((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ) (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (DxC (smDx F q0) z *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
            ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) (2 * Ω)) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨hd, hdp, hβ, hG, hz', hA⟩ :=
    angle_drive hinv (hF.of_le (by norm_num)) θ (by positivity : (2 * Ω : ℝ) ≠ 0) hz
  exact ForcedOrbit.smooth_orbit_floquet_stable_vec hF hF0 hΩ hd hdp hβ hG hmod hz' A0' hs
    (by rw [hA]; exact hg)

/-- **Principal resonance under the grid-angle pump, instability.** Under the hypotheses of
`orbit_angle_stable`, `|u A₀' r| < |u A₁ r̄/2|` with `A₁ = D_x(∂ₓF) z` gives, for all small
`ε > 0`, a Floquet-unstable forced orbit. -/
@[tmio T, powerlib_foundation] theorem orbit_angle_unstable {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {Ω : ℝ}
    (hΩ : 0 < Ω) (θ : ℂ) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -(((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ (DxC (smDx F q0) z *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
            ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJV F q0 (harm (gridSrc 0 θ) (2 * Ω)) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨hd, hdp, hβ, hG, hz', hA⟩ :=
    angle_drive hinv (hF.of_le (by norm_num)) θ (by positivity : (2 * Ω : ℝ) ≠ 0) hz
  exact ForcedOrbit.smooth_orbit_floquet_unstable_vec hF hF0 hΩ hd hdp hβ hG hmod hz' A0'
    (by rw [hA]; exact hg)

/-- **Combination resonance under the grid-angle pump, stability.** `orbit_combination_stable` for
a field invariant under the joint shift of its angle states `e` and `θ_g`, pumped by
`θ_g = ε Re{θ̂ e^{jωt}}`, with the relative response `(jωI − A₀) z = −jωθ̂ e` and
`A₁ = D_x(∂ₓF) z` in the coupling coefficients (`angle_drive`). -/
@[tmio T, powerlib_foundation] theorem orbit_angle_combination_stable
    {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {ω : ℝ}
    (hω : 0 < ω) (θ : ℂ)
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * (matX F q0).map (algebraMap ℝ ℂ) * P = modalForm α As) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -((((ω : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * DxC (smDx F q0) z * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * (DxC (smDx F q0) z).map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    (hH : ∀ μ, charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
            ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) ω) A0' ε t (y t))
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨hd, hdp, hβ, hG, hz', hA1⟩ := angle_drive hinv (hF.of_le (by norm_num)) θ hω.ne' hz
  exact orbit_combination_stable hF hF0 hω hd hdp hβ hG hPQ hQP hA hα hcc hρ hz' A0' hσl hσm hΔ
    (by rw [hA1]; exact hc₁) (by rw [hA1]; exact hc₂) hH

/-- **Combination resonance under the grid-angle pump, instability.** `orbit_combination_unstable`
for a field invariant under the joint shift of its angle states `e` and `θ_g` (`angle_drive`): a
slow-flow root `μ_s` with `Re μ_s > 0` gives, for all small `ε > 0`, a multiplier `|μ| > 1` with
an eigenvector `P w` close to the span of the two cluster columns. -/
@[tmio T, powerlib_foundation] theorem orbit_angle_combination_unstable
    {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {ω : ℝ}
    (hω : 0 < ω) (θ : ℂ)
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * (matX F q0).map (algebraMap ℝ ℂ) * P = modalForm α As) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -((((ω : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).re)
    (hσm : σm = -((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).re)
    (hΔ : Δ = ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 1) (Sum.inl 1)).im -
      ((Q * A0'.map (algebraMap ℝ ℂ) * P) (Sum.inl 0) (Sum.inl 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = (Q * DxC (smDx F q0) z * P) (Sum.inl 0) (Sum.inl 1))
    (hc₂ : c₂ = (Q * (DxC (smDx F q0) z).map (starRingEnd ℂ) * P) (Sum.inl 1) (Sum.inl 0))
    {μs : ℂ} (hμs : charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μs = 0)
    (hre : 0 < μs.re) :
    ∃ c Cv, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
            ε • (A0' *ᵥ y t)) t) →
        ∃ (μ : ℂ) (w : Fin 2 ⊕ (Fin 2 ⊕ Y) → ℂ), 1 < ‖μ‖ ∧ w ∘ Sum.inl ≠ 0 ∧
          ‖w ∘ Sum.inr‖ ≤ Cv * ε * ‖w ∘ Sum.inl‖ ∧
          ‖(slowMatrix σl σm Δ 1 c₁ c₂ - μs • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
            (w ∘ Sum.inl)‖ ≤ Cv * √ε * ‖w ∘ Sum.inl‖ ∧
          (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) ω) A0' ε t (y t))
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ (P *ᵥ w) = μ • (P *ᵥ w) := by
  obtain ⟨hd, hdp, hβ, hG, hz', hA1⟩ := angle_drive hinv (hF.of_le (by norm_num)) θ hω.ne' hz
  exact orbit_combination_unstable hF hF0 hω hd hdp hβ hG hPQ hQP hA hα hcc hρ hz' A0' hσl hσm
    hΔ (by rw [hA1]; exact hc₁) (by rw [hA1]; exact hc₂) hμs hre

/-- **Principal resonance under the grid-angle pump, in eigen-data.** `orbit_angle_stable` and
`orbit_angle_unstable` with the modal premise built from the spectrum of `A₀ = ∂ₓF(q₀)` alone
(`ForcedOrbit.stable_modal_of_hurwitz`, `|X| = m + 2`): the pair `±jΩ` with right and left
eigenvectors `r`, `u` (`u r = 1`), `jΩ` geometrically simple, and every other eigenvalue in the
open left half plane. With `λ₁ = u A₀' r` and `g = u A₁ r̄`, `A₁ = D_x(∂ₓF) z`: `Re λ₁ < 0` and
`|g/2| < |λ₁|` give, for all small `ε > 0`, a forced orbit with every Floquet multiplier inside
the unit circle; `|λ₁| < |g/2|` gives a Floquet-unstable forced orbit. -/
@[tmio T, powerlib_foundation] theorem orbit_angle_eig {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) {m : ℕ}
    (hm : Fintype.card X = m + 2) (hF0 : F q0 = 0) {Ω : ℝ} (hΩ : 0 < Ω) {r u : X → ℂ}
    (hr : (matX F q0).map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hsimple : ∀ v : X → ℂ, (matX F q0).map (algebraMap ℝ ℂ) *ᵥ v = ((Ω : ℂ) * I) • v →
      v = (u ⬝ᵥ v) • r)
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (matX F q0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (Ω : ℂ) * I → μ ≠ -((Ω : ℂ) * I) → μ.re < 0) (θ : ℂ) {z : X → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -(((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ) :
    ((u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0 →
      ‖u ⬝ᵥ (DxC (smDx F q0) z *ᵥ star r) / 2‖ ^ 2 <
        ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 →
      ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
          (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
            ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
              ε • (A0' *ᵥ y t)) t) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
            (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
              ε • (A0' *ᵥ y t)) t) →
          ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) (2 * Ω)) A0' ε t (y t))
              (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
        ‖u ⬝ᵥ (DxC (smDx F q0) z *ᵥ star r) / 2‖ ^ 2 →
      ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
          (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
            ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
              ε • (A0' *ᵥ y t)) t) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
            (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) (2 * Ω) t) +
              ε • (A0' *ᵥ y t)) t) →
          Periodic.FloquetUnstable
            (fun t => smJV F q0 (harm (gridSrc 0 θ) (2 * Ω)) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω))) := by
  have hmod := ForcedOrbit.stable_modal_of_hurwitz hm hΩ.ne' hr hu hur hsimple hstab
    (show 0 < 2 * Real.pi / (2 * Ω) by positivity)
  exact ⟨fun hs hg => orbit_angle_stable hinv hF hF0 hΩ θ hmod hz A0' hs hg,
    fun hg => orbit_angle_unstable hinv hF hF0 hΩ θ hmod hz A0' hg⟩

omit [DecidableEq X] in
/-- Under the combination resonance `α₁ − α₂ = ω` with `e^{jα₁T} ≠ e^{−jα₁T}` (`T = 2π/ω`), an
eigenvalue `μ ≠ jα₁, jα₂` of `A` is not resonant, `e^{μT} ≠ e^{jα₁T}`, when every eigenvalue off
`±jα₁, ±jα₂` lies in the open left half plane: `e^{−jα_iT} = e^{−jα₁T}` and `|e^{μT}| < 1`. -/
@[tmio T, powerlib_foundation] private theorem nonres_of_stab {A : Matrix X X ℝ}
    {α : Fin 2 → ℝ} {ω : ℝ} (hω : 0 < ω) (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I))
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      (∀ i, μ ≠ (α i : ℂ) * I ∧ μ ≠ -((α i : ℂ) * I)) → μ.re < 0) :
    ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (α 0 : ℂ) * I → μ ≠ (α 1 : ℂ) * I →
      Complex.exp (μ * ((2 * Real.pi / ω : ℝ) : ℂ)) ≠
        Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I) := by
  intro μ v hv hAv h0 h1 hexp
  have hres := CombinationAveraging.exp_resonant hω.ne' (n := 1) (α := α)
    (by rw [hα, Int.cast_one, one_mul])
  by_cases hneg : ∃ i, μ = -((α i : ℂ) * I)
  · obtain ⟨i, rfl⟩ := hneg
    apply hcc
    calc Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I))
        = Complex.exp (-(((α i * (2 * Real.pi / ω) : ℝ) : ℂ) * I)) := by
          rw [Complex.exp_neg, Complex.exp_neg, hres i]
      _ = Complex.exp (-((α i : ℂ) * I) * ((2 * Real.pi / ω : ℝ) : ℂ)) := by
          congr 1; push_cast; ring
      _ = _ := hexp
  · simp only [not_exists] at hneg
    have hne : ∀ i, μ ≠ (α i : ℂ) * I := Fin.forall_fin_two.2 ⟨h0, h1⟩
    have hre := hstab μ v hv hAv fun i => ⟨hne i, hneg i⟩
    have hn := congrArg norm hexp
    rw [Complex.norm_exp, Complex.norm_exp_ofReal_mul_I, Real.exp_eq_one_iff,
      Complex.re_mul_ofReal] at hn
    have hT : 0 < 2 * Real.pi / ω := by positivity
    nlinarith

/-- **Combination resonance under the grid-angle pump, in eigen-data.** The modal coordinates of
`orbit_angle_combination_stable` built from eigen-data of `A₀ = ∂ₓF(q₀)`
(`CombinationDetuned.modal_of_eig`): eigenpairs `(jα_i, ρ_i, υ_i)` with `υ_i ρ_i = 1`, `jα_i`
geometrically simple, every other eigenvalue in the open left half plane; the combination
resonance `α₁ − α₂ = ω` with `e^{jα₁T} ≠ e^{−jα₁T}`; the coefficients in eigen-data,
`σ_l = −Re(υ₁ A₀' ρ₁)`, `σ_m = −Re(υ₂ A₀' ρ₂)`, `Δ = Im(υ₂ A₀' ρ₂) − Im(υ₁ A₀' ρ₁)`,
`c₁ = υ₁ A₁ ρ₂`, `c₂ = υ₂ Ā₁ ρ₁` with `A₁ = D_x(∂ₓF) z`. For all small `ε > 0` the forced orbit
exists (`orbit_physJ`); if the slow flow `charFun σ_l σ_m Δ (c₁c₂/4)` is Hurwitz, all its Floquet
multipliers lie inside the unit circle (`CombinationDetuned.eig_detuned_stable`); a simple
slow-flow eigenvalue `μ_s` with `Re μ_s > 0` and eigenvector `w` gives a multiplier `|μ| > 1`
whose eigenvector `v` satisfies `‖v − γ(w₁ρ₁ + w₂ρ₂)‖ ≤ C√ε‖v‖`
(`CombinationDetuned.eig_detuned_unstable`). -/
@[tmio T, powerlib_foundation] theorem orbit_angle_combination_eig
    {F : (X → ℝ) × (Fin 2 → ℝ) → X → ℝ}
    {e : X → ℝ} (hinv : ∀ (q : (X → ℝ) × (Fin 2 → ℝ)) (s : ℝ), F (q + s • (e, uAng)) = F q)
    {q0 : (X → ℝ) × (Fin 2 → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {α : Fin 2 → ℝ}
    {ρ υ : Fin 2 → X → ℂ}
    (hr : ∀ i, (matX F q0).map (algebraMap ℝ ℂ) *ᵥ ρ i = ((α i : ℂ) * I) • ρ i)
    (hu : ∀ i, υ i ᵥ* (matX F q0).map (algebraMap ℝ ℂ) = ((α i : ℂ) * I) • υ i)
    (hur : ∀ i, υ i ⬝ᵥ ρ i = 1)
    (hsimple : ∀ i (v : X → ℂ), (matX F q0).map (algebraMap ℝ ℂ) *ᵥ v = ((α i : ℂ) * I) • v →
      v = (υ i ⬝ᵥ v) • ρ i)
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (matX F q0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      (∀ i, μ ≠ (α i : ℂ) * I ∧ μ ≠ -((α i : ℂ) * I)) → μ.re < 0) {ω : ℝ} (hω : 0 < ω)
    (hα : α 0 - α 1 = ω)
    (hcc : Complex.exp (-((α 0 * (2 * Real.pi / ω) : ℝ) * I)) ≠
      Complex.exp ((α 0 * (2 * Real.pi / ω) : ℝ) * I)) (θ : ℂ) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      -((((ω : ℂ) * I) * θ) • ofv e))
    (A0' : Matrix X X ℝ) {σl σm Δ : ℝ}
    (hσl : σl = -(υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).re)
    (hσm : σm = -(υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).re)
    (hΔ : Δ = (υ 1 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 1)).im -
      (υ 0 ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ ρ 0)).im) {c₁ c₂ : ℂ}
    (hc₁ : c₁ = υ 0 ⬝ᵥ (DxC (smDx F q0) z *ᵥ ρ 1))
    (hc₂ : c₂ = υ 1 ⬝ᵥ ((DxC (smDx F q0) z).map (starRingEnd ℂ) *ᵥ ρ 0)) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
            ε • (A0' *ᵥ y t)) t) ∧
      ((∀ μ, charFun σl σm Δ (((1 ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 → μ.re < 0) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
            (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
              ε • (A0' *ᵥ y t)) t) →
          ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) ω) A0' ε t (y t))
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      ∀ {μs : ℂ} {w : Fin 2 → ℂ}, 0 < μs.re → μs ≠ -((σl + σm : ℝ) : ℂ) - μs →
        slowMatrix σl σm Δ 1 c₁ c₂ *ᵥ w = μs • w → w ≠ 0 →
        ∃ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) →
            (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm (gridSrc 0 θ) ω t) +
              ε • (A0' *ᵥ y t)) t) →
          ∃ (μ : ℂ) (v : X → ℂ) (γ : ℂ), 1 < ‖μ‖ ∧ v ≠ 0 ∧
            (Periodic.monodromy (fun t => smJV F q0 (harm (gridSrc 0 θ) ω) A0' ε t (y t))
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
            ‖v - γ • (w 0 • ρ 0 + w 1 • ρ 1)‖ ≤ C * √ε * ‖v‖ := by
  obtain ⟨hd, hdp, hβ, hG, hz', hA1⟩ := angle_drive hinv (hF.of_le (by norm_num)) θ hω.ne' hz
  obtain ⟨h01, hs, hα0⟩ := CombinationDetuned.alpha_facts hω hα hcc
  obtain ⟨m, P, Q, As, hPQ, hQP, hA, -, -, htr⟩ :=
    CombinationDetuned.modal_of_eig h01 hs hα0 hr hu hur
  have hρ := ForcedOrbit.spectralRadius_expS_of_hurwitz
    (CombinationDetuned.hurwitz_of_eig htr hsimple hstab) (show 0 < 2 * Real.pi / ω by positivity)
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modalForm hPQ hQP hA hω hα hcc hρ
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ :=
    orbit_physJ hF hF0 hω hd hdp hβ hG hL hR hz' A0'
  rw [hA1] at hmain
  refine ⟨c, hc, ?_, fun hH => ?_, fun hre hsimp hw hw0 => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · have h := CombinationDetuned.eig_detuned_stable hr hu hur hsimple hstab hω hα hcc A0' _ Rm
      hε1 hRc hRb 0 hσl hσm hΔ hc₁ hc₂ (by simpa only [add_zero] using hH)
    filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    simpa only [mul_zero, add_zero] using hε
  · obtain ⟨C, h⟩ := CombinationDetuned.eig_detuned_unstable hr hu hur hsimple hω hα hcc
      (nonres_of_stab hω hα hcc hstab) A0' _ Rm hε1 hRc hRb 0 hσl hσm hΔ hc₁ hc₂ hre hsimp
      (by simpa only [add_zero] using hw) hw0
    refine ⟨C, ?_⟩
    filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    simpa only [mul_zero, add_zero] using hε

end Angle

/-! ### Row shares of a coupling coefficient -/

section Rows

open Element (contribution pump pumpBar)

variable {ι : Type*} [Fintype ι]

/-- The part of the coupling coefficient `g = u A₁ r̄` carried by the rows `S`:
`Σ_{i ∈ S} Σ_k Γ_ik`. -/
def rowPart (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) (S : Finset ι) : ℂ :=
  ∑ i ∈ S, ∑ k, contribution A₁ u r i k

/-- The row part is the sum of the row contributions `u_i (A₁ r̄)_i` over `S` (the vector
`Li[m] * (A1 @ rk)` of `frame.py`, summed over the rows `S`). -/
@[tmio T, powerlib_foundation] theorem rowPart_eq (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ)
    (S : Finset ι) : rowPart A₁ u r S = ∑ i ∈ S, u i * (A₁ *ᵥ star r) i := by
  simp only [rowPart, contribution, mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Row split.** The rows `S` and the rows `Sᶜ` carry `g` together:
`rowPart S + rowPart Sᶜ = g` (`Element.sum_contribution`). -/
@[tmio T, powerlib_foundation] theorem rowPart_add_compl [DecidableEq ι] (A₁ : Matrix ι ι ℂ)
    (u r : ι → ℂ) (S : Finset ι) : rowPart A₁ u r S + rowPart A₁ u r Sᶜ = pump A₁ u r := by
  rw [rowPart, rowPart, Finset.sum_add_sum_compl, Element.sum_contribution]

/-- The same split for the coefficient `h = u A₁ r` with the vector itself (`Element.pumpBar`, the
difference-type factors of `K⁻` and the `(Q A₁ P)` entries of `CombinationAveraging`). -/
@[tmio T, powerlib_foundation] theorem rowPart_star_add_compl [DecidableEq ι]
    (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) (S : Finset ι) :
    rowPart A₁ u (star r) S + rowPart A₁ u (star r) Sᶜ = pumpBar A₁ u r := by
  rw [rowPart_add_compl, Combination.pump_star]

/-- The share of the rows `S` in `g`: `Re(rowPart S / g)`. -/
def rowShare (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) (S : Finset ι) : ℝ :=
  (rowPart A₁ u r S / pump A₁ u r).re

/-- The shares of `S` and of `Sᶜ` add to one when `g ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem rowShare_add_compl [DecidableEq ι] {A₁ : Matrix ι ι ℂ}
    {u r : ι → ℂ} (hg : pump A₁ u r ≠ 0) (S : Finset ι) :
    rowShare A₁ u r S + rowShare A₁ u r Sᶜ = 1 := by
  rw [rowShare, rowShare, ← Complex.add_re, ← add_div, rowPart_add_compl, div_self hg,
    Complex.one_re]

/-- Where the ratio `rowPart S / g` is real, the share is the exact factor:
`rowPart S = rowShare S · g`. -/
@[tmio T, powerlib_foundation] theorem rowPart_eq_rowShare {A₁ : Matrix ι ι ℂ} {u r : ι → ℂ}
    (hg : pump A₁ u r ≠ 0) {S : Finset ι} (him : (rowPart A₁ u r S / pump A₁ u r).im = 0) :
    rowPart A₁ u r S = (rowShare A₁ u r S : ℂ) * pump A₁ u r := by
  have e : ((rowShare A₁ u r S : ℝ) : ℂ) = rowPart A₁ u r S / pump A₁ u r :=
    Complex.ext (by simp [rowShare]) (by simp [him])
  rw [e, div_mul_cancel₀ _ hg]

end Rows

end powerlib.ParametricResonance.AnglePump
