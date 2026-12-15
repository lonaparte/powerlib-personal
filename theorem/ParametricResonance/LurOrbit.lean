import theorem.ParametricResonance.SecondOrderOrbitTip

/-! # The second-order orbit coefficient for an additive pump and for a Lur'e field

`SecondOrderOrbit.orbit_simple` gives the second-order coefficient of a simple mode of the
variational equation along a forced orbit, `ν₂ = s₂(m) + δ(m) + (L N̄₂ R)_mm`. This module
evaluates it for the two structures of the five-types document.

* An additive pump (the drive enters only through `w`, `A₀' = 0`): the detuning shift `δ(m)`
  vanishes, `x̄₂`'s first harmonic `x2First` vanishes, so the `±1` harmonics of `N₂` vanish and
  the orbit adds to the `A₁`-only (LTP) system exactly the period mean `L N̄₂ R` on the diagonal
  of the resonant block (`orbit_simple_additive`, `orbit_Nhat_additive`). At a principal
  tongue tip the tip coefficient `κ₂` of the orbit is the LTP one plus the mean of the two
  diagonal entries (`orbit_tipCoeff_additive`), i.e. plus `Re (L N̄₂ R)_mm` for conjugate
  modes (`modal_conj_diag`).
* A Lur'e field `F(x, w) = A x + f₀ + P(c ⬝ x − d ⬝ w) b`, one nonlinearity `P` of the
  relative angle `ψ`: `A₀ = A + P'(ψ₀) b cᵀ`, `A₁ = P''(ψ₀) ζ b cᵀ` (`ζ = c ⬝ z − d ⬝ ŵ`),
  `h̄₂ = ¼ P''(ψ₀)|ζ|² b`, `N̄₂ = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)² κ₀) b cᵀ`, `κ₀ = c ⬝ A₀⁻¹ b`
  (`n2Mean_lur`), so `(L N̄₂ R)_mm = ¼|ζ|²(P''' − P''² κ₀) ρ_m` with the modal product
  `ρ_m = (L_m ⬝ b)(c ⬝ R_m)` (`modal_lur`). `ρ_m` is the residue of `c(sI − A₀)⁻¹b` at `λ_m`:
  `P'(ψ₀)(c ⬝ u) = 1` (the characteristic equation) and `P'(ψ₀)² ρ_m (c ⬝ u₂) = 1` with
  `u = (λ_m I − A)⁻¹ b`, `u₂ = (λ_m I − A)⁻¹ u` (`residue_lur`); for an angle that enters
  only through `ψ` (`A c = 0`, `c ⬝ c = 1`) `κ₀ = 1/P'(ψ₀)` (`kappa_lur`). The contribution of
  the orbit term to the tip ratio is `χ_N = σ(P''' − P''² κ₀) Re(1/ρ_m)/P''²`, independent of
  the drive amplitude (`tipRatio_lur`).

Model boundary.
* Additive pump: the hypotheses of `orbit_simple` with `A₀' = 0` (a field `C⁴` at an
  equilibrium, `I − e^{TA₀}` invertible, the phasor drive `ŵ` and its response `z`, complex
  modal coordinates with `m = inl ()` simple); for the tip, the standard first-order block of
  `tipCoeff_std` on the cluster `(inl 0, inl 1)` with `λ₀ − λ₁ = jω`.
* Lur'e field: `P` `C³` with derivatives `P₁`, `P₂`, `P₃` everywhere (`C⁴` for `orbit_simple`);
  `A₀` invertible for `κ₀`; `λ_m I − A` injective for the residue.
* Not claimed: `s₂(m)` of the `A₁` part in closed form (it needs the whole spectrum,
  `SecondOrderShift.s2`), and any numerical value.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`; "LTP 不含非线性轨迹带来的 A₂ 项"), §2 conclusion 4, §5 step 2.

Results.
* Additive pump: `pump_Nhat_split`, `tipCoeff_add`, `ForcedOrbit.x2First_zero`,
  `ForcedOrbit.n2Coef_one_zero`, `orbit_Nhat_additive`, `orbit_tipCoeff_additive`,
  `modal_conj_diag`, `orbit_simple_additive`.
* Lur'e field (`LurOrbit`): `ell_apply`, `linA_apply`, `hasFDerivAt_P_ell`, `hasFDerivAt_lur`,
  `fderiv_lur`, `hasFDerivAt_fderiv_lur`, `jacX_lur`, `hasFDerivAt_jacX_lur`, `fderiv_jacX_lur`,
  `contDiff_lur`, `fderiv_fderiv_jacX_lur`, `toMatrix_rankX`, `matX_lur`, `fderiv2_lur`,
  `smDx_lur`, `smMwV_lur`, `d2J_lur`, `re_dotC`, `im_dotC`, `ell_pairRe`, `ell_pairIm`,
  `fderivWC_lur`, `smA1V_lur`, `h2Mean_lur`, `x2Mean_lur`, `n2Mean_lur`.
* Modal form and residue: `modal_rankOne`, `modal_eig`, `rankOne_residue`, `map_smul_real`,
  `modal_lur`, `kappa_lur`, `modal_n2_of_kappa`, `residue_lur`, `norm_dot_conj`,
  `tipRatio_lur`.

Corrections.
* Five-types §1.3, conclusion 4 and §5 step 2: the Floquet ratio `ε_F/ε₁` of the source is
  computed for the LTP `A₀ + ε Re{A₁e^{jωt}}`, which the source says excludes the `A₂` terms
  of the orbit. For the forced orbit of an additive pump the second-order coefficient differs
  from the LTP one by exactly `(L N̄₂ R)_mm` (`δ(m) = 0`), and the tip coefficient by
  `Re (L N̄₂ R)_mm` (`orbit_tipCoeff_additive`); for a Lur'e field this is
  `¼|ζ|²(P''' − P''² κ₀) Re ρ_m`, generally nonzero, so `ε_F/ε₁` is the LTP ratio, not the
  ratio of the orbit's variational equation.

Family and connection conclusions.
* None: generic statements about forced orbits of smooth fields and Lur'e fields; the
  five-types models are instantiated in `GFM.FiveTypesSecondOrder`. `LineOrbit` removes the
  Lur'e structure (derivatives along lines, eigenvector form of `(L M R)_mm`) for the
  five-types loops that are not Lur'e fields (`GFM.FiveTypesPortOrbit`).
-/

noncomputable section
namespace powerlib.ParametricResonance.SecondOrderAveraging
open Matrix Complex
open ForcedOrbit (matX smDx DxC x2First n2Coef n2Mean n2Second)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*}

/-- The second-order harmonics enter `N̂` additively: `N̂(n) = N̂(∅) + Σ_b (n_b)_res`. -/
@[tmio T, powerlib_foundation]
theorem pump_Nhat_split (lam : ι → ℂ) (A' At Bt : Matrix ι ι ℂ) (ω : ℝ) (K₂ : Finset β)
    (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ) :
    (pump lam A' At Bt ω K₂ f₂ n).Nhat =
      (pump lam A' At Bt ω ∅ f₂ n).Nhat + secular lam K₂ f₂ n ω := by
  simp only [Data.Nhat, secular, Data.idx₂, Finset.sum_disjSum]
  simp [pump, Data.f₂', Data.n₂]
  rfl

/-- `tipCoeff` is additive in the second-order block. -/
@[tmio T, powerlib_foundation]
theorem tipCoeff_add (S₁ S₂ D : Matrix (Fin 2) (Fin 2) ℂ) :
    tipCoeff S₁ (S₂ + D) = tipCoeff S₁ S₂ + tipCoeff S₁ D := by
  simp only [tipCoeff, trace_add, Matrix.mul_add, add_div]; ring

end powerlib.ParametricResonance.SecondOrderAveraging

namespace powerlib.ParametricResonance.ForcedOrbit
open Matrix Complex

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U]

/-- Without a state perturbation (`A₀' = 0`, an additive pump) the first harmonic of the
second-order orbit vanishes. -/
@[tmio T, powerlib_foundation]
theorem x2First_zero (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (ω : ℝ) : x2First F q0 0 z ω = 0 := by
  simp [x2First]

/-- … and so do the harmonics `±1` of `N₂`. -/
@[tmio T, powerlib_foundation]
theorem n2Coef_one_zero (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ)
    (w : U → ℂ) (ω : ℝ) : n2Coef F q0 0 z w ω 1 = 0 ∧ n2Coef F q0 0 z w ω 2 = 0 := by
  have h : DxC (smDx F q0) (x2First F q0 0 z ω) = 0 := by
    ext i j
    rw [x2First_zero]
    simp only [DxC, Pi.zero_apply, Complex.zero_re, Complex.zero_im]
    rw [show (fun _ : X => (0 : ℝ)) = 0 from rfl, map_zero]
    rfl
  simp [n2Coef, SecondOrderAveraging.twoHarmCoef, h]

end powerlib.ParametricResonance.ForcedOrbit

namespace powerlib.ParametricResonance.SecondOrderAveraging
open Matrix Complex
open ForcedOrbit (matX smDx DxC x2First n2Coef n2Mean n2Second)

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **The orbit's second-order coefficient for an additive pump.** For `A₀' = 0` and two modes
with `λ_i − λ_j = j h₀ ω`, `h₀ ∈ {0, ±1}`: the entry `N̂_ij` of the forced orbit is the one of the
`A₁`-only system `A₀ + ε Re{A₁e^{jωt}}` (`K₂ = ∅`) plus `(L N̄₂ R)_ij` if `h₀ = 0` and plus nothing
if `h₀ = ±1` (`n2Coef_one_zero`). -/
@[tmio T, powerlib_foundation]
theorem orbit_Nhat_additive (L : Matrix ι X ℂ) (R : Matrix X ι ℂ) (lam : ι → ℂ)
    (A1 : Matrix X X ℂ) {ω : ℝ} (hω : ω ≠ 0) (F : (X → ℝ) × (U → ℝ) → X → ℝ)
    (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ) {i j : ι} {h₀ : ℤ}
    (hij : lam i - lam j = ((h₀ * ω : ℝ) : ℂ) * I) (hh : h₀ = 0 ∨ h₀ = 1 ∨ h₀ = -1) :
    (modalPump L R lam 0 A1 ω Finset.univ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat i j =
      (modalPump L R lam 0 A1 ω ∅ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat i j +
        if h₀ = 0 then (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) i j else 0 := by
  obtain ⟨h1, h2⟩ := ForcedOrbit.n2Coef_one_zero F q0 z w ω
  have h0 : n2Coef F q0 0 z w ω 0 = (n2Mean F q0 z w).map (algebraMap ℝ ℂ) := by
    simp [n2Coef, twoHarmCoef]
  rw [modalPump, pump_Nhat_split, Matrix.add_apply, ← modalPump]
  congr 1
  rw [secular_apply _ _ _ hω hij]
  rcases hh with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_five, twoHarmFreq, h0, h1, h2]

end powerlib.ParametricResonance.SecondOrderAveraging

namespace powerlib.ParametricResonance.SecondOrderAveraging
open Matrix Complex
open ForcedOrbit (n2Coef n2Mean)

variable {X U Z : Type*} [Fintype X] [DecidableEq X] [Fintype U] [Fintype Z] [DecidableEq Z]

/-- **The orbit's tip coefficient for an additive pump.** At a principal tongue tip of the cluster
`(m, m̄) = (inl 0, inl 1)`, `λ_m − λ_m̄ = jω`, with the standard first-order block
(`tipCoeff_std`), the tip coefficient `κ₂` of the forced orbit with `A₀' = 0` is the one of the
`A₁`-only system plus the mean of the two diagonal entries of `L N̄₂ R` on the cluster
(`orbit_Nhat_additive`): only the period mean `N̄₂` of the second-order Jacobian enters. -/
@[tmio T, powerlib_foundation]
theorem orbit_tipCoeff_additive (L : Matrix (Fin 2 ⊕ Z) X ℂ) (R : Matrix X (Fin 2 ⊕ Z) ℂ)
    (lam : Fin 2 ⊕ Z → ℂ) (A1 : Matrix X X ℂ) {ω : ℝ} (hω : ω ≠ 0)
    (h01 : lam (Sum.inl 0) - lam (Sum.inl 1) = (ω : ℂ) * I)
    (F : (X → ℝ) × (U → ℝ) → X → ℝ) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ)
    {G : ℝ} {g : ℂ} (hG : 0 < G) (hg : ‖g‖ = G) :
    tipCoeff !![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]
        (modalPump L R lam 0 A1 ω Finset.univ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat.toBlocks₁₁ =
      tipCoeff !![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]
        (modalPump L R lam 0 A1 ω ∅ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat.toBlocks₁₁ +
      ((L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl 0) (Sum.inl 0) +
        (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl 1) (Sum.inl 1)) / 2 := by
  set N := L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R
  have hd : ∀ k : Fin 2, lam (Sum.inl k) - lam (Sum.inl k) = (((0 : ℤ) * ω : ℝ) : ℂ) * I :=
    fun k => by simp
  have h10 : lam (Sum.inl 1) - lam (Sum.inl 0) = (((-1 : ℤ) * ω : ℝ) : ℂ) * I := by
    push_cast; linear_combination -h01
  have h01' : lam (Sum.inl 0) - lam (Sum.inl 1) = (((1 : ℤ) * ω : ℝ) : ℂ) * I := by
    push_cast; linear_combination h01
  have hblk :
      (modalPump L R lam 0 A1 ω Finset.univ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat.toBlocks₁₁ =
      (modalPump L R lam 0 A1 ω ∅ twoHarmFreq (n2Coef F q0 0 z w ω)).Nhat.toBlocks₁₁ +
        !![N (Sum.inl 0) (Sum.inl 0), 0; 0, N (Sum.inl 1) (Sum.inl 1)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [toBlocks₁₁, orbit_Nhat_additive L R lam A1 hω F q0 z w (hd _) (Or.inl rfl),
        orbit_Nhat_additive L R lam A1 hω F q0 z w h01' (Or.inr (Or.inl rfl)),
        orbit_Nhat_additive L R lam A1 hω F q0 z w h10 (Or.inr (Or.inr rfl)), N]
  rw [hblk, tipCoeff_add,
    (tipCoeff_std hG hg !![N (Sum.inl 0) (Sum.inl 0), 0; 0, N (Sum.inl 1) (Sum.inl 1)]).2.2]
  simp

omit [DecidableEq X] in
/-- For conjugate modal vectors (`R_m̄ = R̄_m`, `L_m̄ = L̄_m`) and a real matrix `N`,
`(L N R)_m̄m̄ = conj (L N R)_mm`. -/
@[tmio T, powerlib_foundation]
theorem modal_conj_diag {ι : Type*} [Fintype ι] (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    (N : Matrix X X ℝ) {m mb : ι} (hR : ∀ k, R k mb = starRingEnd ℂ (R k m))
    (hL : ∀ k, L mb k = starRingEnd ℂ (L m k)) :
    (L * N.map (algebraMap ℝ ℂ) * R) mb mb =
      starRingEnd ℂ ((L * N.map (algebraMap ℝ ℂ) * R) m m) := by
  simp [Matrix.mul_apply, hR, hL, map_sum]

end powerlib.ParametricResonance.SecondOrderAveraging

namespace powerlib.ParametricResonance.SecondOrderAveraging
open Matrix Complex Filter Topology
open BlockAveraging (expS)
open ForcedOrbit (matX smJV smA1V fderivWC n2Mean harm)

variable {X U Z : Type*} [Fintype X] [DecidableEq X] [Fintype U] [Fintype Z] [DecidableEq Z]

/-- **A simple mode of the forced orbit of an additive pump.** `orbit_simple` with `A₀' = 0`
(the drive enters only through `w`): the first-order term `ε A'_mm` and the detuning shift `δ(m)`
vanish, and the multiplier is within `K_μ ε³` of `e^{T(λ_m + ε²(s₂(m) + (L N̄₂ R)_mm))}`. -/
@[tmio T, powerlib_foundation]
theorem orbit_simple_additive {F : (X → ℝ) × (U → ℝ) → X → ℝ}
    {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {ω : ℝ} (hω : 0 < ω)
    (w : U → ℂ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = fderivWC F q0 w)
    (L : Matrix (Unit ⊕ Z) X ℂ) (R : Matrix X (Unit ⊕ Z) ℂ)
    (hLR : L * R = 1) (hRL : R * L = 1) {lam : Unit ⊕ Z → ℂ}
    (hΛ : L * (matX F q0).map (algebraMap ℝ ℂ) * R = diagonal lam)
    (hnr : ∀ k, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr k)) ≠
      cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))) :
    ∃ c ε1 Kμ r : ℝ, 0 < ε1 ∧ 0 < r ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • harm w ω t)) t) ∧
      ∀ y : ℝ → ℝ → X → ℝ, (∀ ε, 0 < ε → ε ≤ ε1 →
        (∀ t, y ε (t + 2 * Real.pi / ω) = y ε t) ∧ (∀ t, ‖y ε t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt (y ε) (F (q0.1 + y ε t, q0.2 + ε • harm w ω t)) t) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) 0 ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * smA1V F q0 w z * R)
            (L * (smA1V F q0 w z).map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()))))‖ ≤
          Kμ * ε ^ 3) ∧
      ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (fun t => smJV F q0 (harm w ω) 0 ε t (y ε t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))‖ ≤ r →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) + ε ^ 2 *
          (SecondOrderShift.s2 lam (L * smA1V F q0 w z * R)
            (L * (smA1V F q0 w z).map (starRingEnd ℂ) * R) ω
            (resSet lam ((ω : ℂ) * I)) (Sum.inl ()) +
            (L * (n2Mean F q0 z w).map (algebraMap ℝ ℂ) * R) (Sum.inl ()) (Sum.inl ()))))‖ ≤
          Kμ * ε ^ 3 := by
  obtain ⟨c, ε1, Kμ, r, hε1, hr, hex, hfam⟩ :=
    orbit_simple hF hF0 hω w hL hR hz 0 L R hLR hRL hΛ hnr
  have hA : (L * (0 : Matrix X X ℝ).map (algebraMap ℝ ℂ) * R) = 0 := by simp
  have hd : detuneShift lam 0 (Sum.inl ()) = 0 := by simp [detuneShift]
  simp only [hA, hd, zero_mulVec, smul_zero, add_zero, Matrix.zero_apply, mul_zero] at hex hfam
  exact ⟨c, ε1, Kμ, r, hε1, hr, hex, hfam⟩

end powerlib.ParametricResonance.SecondOrderAveraging


namespace powerlib.ParametricResonance.LurOrbit
open Matrix Complex
open ForcedOrbit (matX jacX smDx smMwV smA1V fderivWC DxC ofv h2Mean x2Mean n2Mean d2J pairRe
  pairIm)

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U]

/-- The relative-angle functional `ψ(x, w) = c ⬝ x − d ⬝ w`. -/
def ell (c : X → ℝ) (d : U → ℝ) : (X → ℝ) × (U → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => c ⬝ᵥ u.1 - d ⬝ᵥ u.2
      map_add' := fun u v => by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun s u => by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }

omit [DecidableEq X] in
/-- `ψ(x, w) = c ⬝ x − d ⬝ w`. -/
@[tmio T, powerlib_foundation]
theorem ell_apply (c : X → ℝ) (d : U → ℝ) (u : (X → ℝ) × (U → ℝ)) :
    ell c d u = c ⬝ᵥ u.1 - d ⬝ᵥ u.2 := rfl

/-- The Lur'e field `A x + f₀ + P(c ⬝ x − d ⬝ w) b`. -/
def lurField (A : Matrix X X ℝ) (f0 b c : X → ℝ) (d : U → ℝ) (P : ℝ → ℝ) :
    (X → ℝ) × (U → ℝ) → X → ℝ :=
  fun q => A *ᵥ q.1 + f0 + P (ell c d q) • b

/-- The linear part `(u, a) ↦ A u`. -/
def linA (A : Matrix X X ℝ) : (X → ℝ) × (U → ℝ) →L[ℝ] (X → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.toLin' A).comp (LinearMap.fst ℝ _ _))

/-- `linA A (x, w) = A x`. -/
@[tmio T, powerlib_foundation]
theorem linA_apply (A : Matrix X X ℝ) (u : (X → ℝ) × (U → ℝ)) :
    linA (U := U) A u = A *ᵥ u.1 := rfl

variable {A : Matrix X X ℝ} {f0 b c : X → ℝ} {d : U → ℝ} {P P₁ P₂ P₃ : ℝ → ℝ}

omit [DecidableEq X] in
/-- The chain rule for `Q ∘ ψ`. -/
@[tmio T, powerlib_foundation]
theorem hasFDerivAt_P_ell {Q Q₁ : ℝ → ℝ} (hQ : ∀ x, HasDerivAt Q (Q₁ x) x)
    (q : (X → ℝ) × (U → ℝ)) :
    HasFDerivAt (fun q => Q (ell c d q)) (Q₁ (ell c d q) • ell c d) q := by
  refine ((hQ (ell c d q)).hasFDerivAt.comp q (ell c d).hasFDerivAt).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ?_
  simp [mul_comm]

/-- The derivative of a Lur'e field: `DF(q) = A ∘ π₁ + P'(ψ(q)) b ψ`. -/
@[tmio T, powerlib_foundation]
theorem hasFDerivAt_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (q : (X → ℝ) × (U → ℝ)) :
    HasFDerivAt (lurField A f0 b c d P)
      (linA A + P₁ (ell c d q) • (ell c d).smulRight b) q := by
  have h0 : HasFDerivAt (fun q : (X → ℝ) × (U → ℝ) => A *ᵥ q.1 + f0) (linA (U := U) A) q :=
    (linA A).hasFDerivAt.add_const f0
  refine (h0.add ((hasFDerivAt_P_ell hP q).smul_const b)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ?_
  funext i; simp [mul_assoc]

/-- `fderiv` of a Lur'e field. -/
@[tmio T, powerlib_foundation]
theorem fderiv_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) :
    fderiv ℝ (lurField A f0 b c d P) =
      fun q => linA A + P₁ (ell c d q) • (ell c d).smulRight b :=
  funext fun q => (hasFDerivAt_lur hP q).fderiv

/-- The second derivative of a Lur'e field: `D²F(q) = P''(ψ(q)) b ψ ⊗ ψ`. -/
@[tmio T, powerlib_foundation]
theorem hasFDerivAt_fderiv_lur (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (q : (X → ℝ) × (U → ℝ)) :
    HasFDerivAt (fderiv ℝ (lurField A f0 b c d P))
      ((P₂ (ell c d q) • ell c d).smulRight ((ell c d).smulRight b)) q := by
  rw [fderiv_lur hP]
  exact ((hasFDerivAt_P_ell hP₁ q).smul_const ((ell c d).smulRight b)).const_add _

/-- The `x`-part `u ↦ (c ⬝ u) b` of the rank-one term. -/
def rankX (b c : X → ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.toLin' (vecMulVec b c)))

/-- The state Jacobian `∂ₓF(q) = A + P'(ψ(q)) b cᵀ` as a linear map. -/
@[tmio T, powerlib_foundation]
theorem jacX_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) :
    jacX (lurField A f0 b c d P) = fun q =>
      (linA A).comp (ContinuousLinearMap.inl ℝ (X → ℝ) (U → ℝ)) + P₁ (ell c d q) • rankX b c := by
  funext q
  rw [jacX, fderiv_lur hP]
  ext u i
  simp [rankX, ell_apply, vecMulVec_mulVec, mul_comm]

/-- The derivative of the state Jacobian: `D(∂ₓF)(q) = P''(ψ(q)) ψ ⊗ b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem hasFDerivAt_jacX_lur (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (q : (X → ℝ) × (U → ℝ)) :
    HasFDerivAt (jacX (lurField A f0 b c d P))
      ((P₂ (ell c d q) • ell c d).smulRight (rankX b c)) q := by
  rw [jacX_lur hP]
  exact ((hasFDerivAt_P_ell hP₁ q).smul_const (rankX b c)).const_add _

/-- `fderiv` of the state Jacobian of a Lur'e field. -/
@[tmio T, powerlib_foundation]
theorem fderiv_jacX_lur (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) :
    fderiv ℝ (jacX (lurField A f0 b c d P)) =
      fun q => P₂ (ell c d q) • (ell c d).smulRight (rankX b c) := by
  funext q
  rw [(hasFDerivAt_jacX_lur hP hP₁ q).fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  refine ContinuousLinearMap.ext fun v => ?_
  funext i; simp [mul_assoc]

/-- A Lur'e field is `Cⁿ` when `P` is. -/
@[tmio T, powerlib_foundation]
theorem contDiff_lur {n : WithTop ℕ∞} (hP : ContDiff ℝ n P) :
    ContDiff ℝ n (lurField A f0 b c d P) := by
  have h1 : ContDiff ℝ n fun q : (X → ℝ) × (U → ℝ) => A *ᵥ q.1 + f0 :=
    ((linA (U := U) A).contDiff).add contDiff_const
  exact h1.add ((hP.comp (ell c d).contDiff).smul contDiff_const)

/-- The second derivative of the state Jacobian: `D²(∂ₓF)(q)[u, v] = P'''(ψ(q)) ψ(u) ψ(v) b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem fderiv_fderiv_jacX_lur (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x)
    (q u v : (X → ℝ) × (U → ℝ)) :
    fderiv ℝ (fderiv ℝ (jacX (lurField A f0 b c d P))) q u v =
      (P₃ (ell c d q) * ell c d u * ell c d v) • rankX b c := by
  have hJ : ContDiff ℝ 2 (jacX (lurField A f0 b c d P)) :=
    ((contDiff_lur (A := A) (f0 := f0) (b := b) (c := c) (d := d) hPc).fderiv_right
      (m := 2) (by norm_num)).clm_comp contDiff_const
  have hd : DifferentiableAt ℝ (fderiv ℝ (jacX (lurField A f0 b c d P))) q :=
    ((hJ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) q
  have e1 : fderiv ℝ (fun p => fderiv ℝ (jacX (lurField A f0 b c d P)) p v) q u =
      fderiv ℝ (fderiv ℝ (jacX (lurField A f0 b c d P))) q u v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  rw [← e1, fderiv_jacX_lur hP hP₁]
  have h2 : HasFDerivAt (fun p => (P₂ (ell c d p) * ell c d v) • rankX b c)
      (((P₃ (ell c d q) * ell c d v) • ell c d).smulRight (rankX b c)) q := by
    refine ((((hasFDerivAt_P_ell hP₂ q).mul_const (ell c d v))).smul_const
      (rankX b c)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp [mul_comm, mul_left_comm]
  have e2 : (fun p => (P₂ (ell c d p) • (ell c d).smulRight (rankX b c)) v) =
      fun p => (P₂ (ell c d p) * ell c d v) • rankX b c := by
    funext p; simp [smul_smul]
  rw [e2, h2.fderiv]
  simp [mul_comm, mul_left_comm]

/-- The matrix of `rankX b c` is `b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem toMatrix_rankX (b c : X → ℝ) :
    LinearMap.toMatrix' (rankX b c : (X → ℝ) →ₗ[ℝ] (X → ℝ)) = vecMulVec b c := by
  simp [rankX]

/-- `A₀ = matX F q = A + P'(ψ(q)) b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem matX_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (q : (X → ℝ) × (U → ℝ)) :
    matX (lurField A f0 b c d P) q = A + P₁ (ell c d q) • vecMulVec b c := by
  rw [matX, jacX_lur hP]
  ext i j
  simp [rankX, linA, LinearMap.toMatrix'_apply, vecMulVec_apply]


/-- `D²F(q)[u, v] = P''(ψ(q)) ψ(u) ψ(v) b`. -/
@[tmio T, powerlib_foundation]
theorem fderiv2_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q u v : (X → ℝ) × (U → ℝ)) :
    fderiv ℝ (fderiv ℝ (lurField A f0 b c d P)) q u v =
      (P₂ (ell c d q) * ell c d u * ell c d v) • b := by
  rw [(hasFDerivAt_fderiv_lur hP hP₁ q).fderiv]
  funext i; simp [mul_assoc]

/-- `D(∂ₓF)(q)[(x, 0)] = P''(ψ(q)) (c ⬝ x) b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem smDx_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (y : X → ℝ) :
    smDx (lurField A f0 b c d P) q0 y = (P₂ (ell c d q0) * (c ⬝ᵥ y)) • vecMulVec b c := by
  change LinearMap.toMatrix' _ = _
  rw [fderiv_jacX_lur hP hP₁]
  simp [ell_apply, toMatrix_rankX, smul_smul]

/-- `D(∂ₓF)(q)[(0, a)] = −P''(ψ(q)) (d ⬝ a) b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem smMwV_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (a : U → ℝ) :
    smMwV (lurField A f0 b c d P) q0 a = (-(P₂ (ell c d q0) * (d ⬝ᵥ a))) • vecMulVec b c := by
  change LinearMap.toMatrix' _ = _
  rw [fderiv_jacX_lur hP hP₁]
  simp [ell_apply, toMatrix_rankX, smul_smul]

/-- `D²(∂ₓF)(q)[u, v]` as a matrix: `P'''(ψ(q)) ψ(u) ψ(v) b cᵀ`. -/
@[tmio T, powerlib_foundation]
theorem d2J_lur (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) (q0 u v : (X → ℝ) × (U → ℝ)) :
    d2J (lurField A f0 b c d P) q0 u v =
      (P₃ (ell c d q0) * ell c d u * ell c d v) • vecMulVec b c := by
  rw [d2J, fderiv_fderiv_jacX_lur hPc hP hP₁ hP₂]
  simp [toMatrix_rankX, mul_assoc]


/-- `c ⬝ z` for a real `c` and a complex `z`. -/
def dotC {Y : Type*} [Fintype Y] (c : Y → ℝ) (z : Y → ℂ) : ℂ := ∑ i, (c i : ℂ) * z i

omit [Fintype X] in
/-- `Re (c ⬝ z) = c ⬝ Re z`. -/
@[tmio T, powerlib_foundation]
theorem re_dotC {Y : Type*} [Fintype Y] (c : Y → ℝ) (z : Y → ℂ) :
    (dotC c z).re = c ⬝ᵥ fun i => (z i).re := by
  simp [dotC, dotProduct, Complex.re_sum]

omit [Fintype X] in
/-- `Im (c ⬝ z) = c ⬝ Im z`. -/
@[tmio T, powerlib_foundation]
theorem im_dotC {Y : Type*} [Fintype Y] (c : Y → ℝ) (z : Y → ℂ) :
    (dotC c z).im = c ⬝ᵥ fun i => (z i).im := by
  simp [dotC, dotProduct, Complex.im_sum]

/-- The complex relative-angle amplitude `c ⬝ z − d ⬝ ŵ`. -/
def ellC (c : X → ℝ) (d : U → ℝ) (z : X → ℂ) (w : U → ℂ) : ℂ := dotC c z - dotC d w

omit [DecidableEq X] in
/-- `ψ(Re(z, ŵ)) = Re ζ`. -/
@[tmio T, powerlib_foundation]
theorem ell_pairRe (c : X → ℝ) (d : U → ℝ) (z : X → ℂ) (w : U → ℂ) :
    ell c d (pairRe z w) = (ellC c d z w).re := by
  simp [ell_apply, pairRe, ellC, re_dotC]

omit [DecidableEq X] in
/-- `ψ(Im(z, ŵ)) = Im ζ`. -/
@[tmio T, powerlib_foundation]
theorem ell_pairIm (c : X → ℝ) (d : U → ℝ) (z : X → ℂ) (w : U → ℂ) :
    ell c d (pairIm z w) = (ellC c d z w).im := by
  simp [ell_apply, pairIm, ellC, im_dotC]

/-- The drive vector `∂_wF ŵ = −P'(ψ₀)(d ⬝ ŵ) b`. -/
@[tmio T, powerlib_foundation]
theorem fderivWC_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (q0 : (X → ℝ) × (U → ℝ)) (w : U → ℂ) :
    fderivWC (lurField A f0 b c d P) q0 w = (-((P₁ (ell c d q0) : ℂ) * dotC d w)) • ofv b := by
  funext i
  simp only [fderivWC, ForcedOrbit.linCV, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, fderiv_lur hP]
  apply Complex.ext <;> simp [linA_apply, ell_apply, ofv, re_dotC, im_dotC] <;> ring

/-- **The first-order pump of a Lur'e field:** `A₁ = P''(ψ₀) ζ b cᵀ`, `ζ = c ⬝ z − d ⬝ ŵ`. -/
@[tmio T, powerlib_foundation]
theorem smA1V_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (w : U → ℂ) (z : X → ℂ) :
    smA1V (lurField A f0 b c d P) q0 w z =
      ((P₂ (ell c d q0) : ℂ) * ellC c d z w) • (vecMulVec b c).map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [smA1V, DxC, Matrix.add_apply, smDx_lur hP hP₁, smMwV_lur hP hP₁]
  apply Complex.ext <;> simp [ellC, re_dotC, im_dotC] <;> ring

/-- The mean second-order forcing `h̄₂ = ¼ P''(ψ₀)|ζ|² b`. -/
@[tmio T, powerlib_foundation]
theorem h2Mean_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ) :
    h2Mean (lurField A f0 b c d P) q0 z w = (P₂ (ell c d q0) * ‖ellC c d z w‖ ^ 2 / 4) • b := by
  rw [h2Mean, fderiv2_lur hP hP₁, fderiv2_lur hP hP₁, ell_pairRe, ell_pairIm,
    Complex.sq_norm, Complex.normSq_apply, ← add_smul, smul_smul]
  congr 1; ring

/-- The mean second-order shift `x̄₂ = −¼ P''(ψ₀)|ζ|² A₀⁻¹ b`. -/
@[tmio T, powerlib_foundation]
theorem x2Mean_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ) :
    x2Mean (lurField A f0 b c d P) q0 z w =
      -((P₂ (ell c d q0) * ‖ellC c d z w‖ ^ 2 / 4) •
        ((matX (lurField A f0 b c d P) q0)⁻¹ *ᵥ b)) := by
  rw [x2Mean, h2Mean_lur hP hP₁, mulVec_smul]

/-- **The mean second-order coefficient of a Lur'e field.** `N̄₂ = ¼|ζ|²(P''' − P''² κ₀) b cᵀ` with
`ζ = c ⬝ z − d ⬝ ŵ` and `κ₀ = c ⬝ A₀⁻¹ b`. -/
@[tmio T, powerlib_foundation]
theorem n2Mean_lur (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ) :
    n2Mean (lurField A f0 b c d P) q0 z w =
      (‖ellC c d z w‖ ^ 2 / 4 * (P₃ (ell c d q0) - P₂ (ell c d q0) ^ 2 *
        (c ⬝ᵥ ((matX (lurField A f0 b c d P) q0)⁻¹ *ᵥ b)))) • vecMulVec b c := by
  rw [n2Mean, smDx_lur hP hP₁, x2Mean_lur hP hP₁, d2J_lur hPc hP hP₁ hP₂,
    d2J_lur hPc hP hP₁ hP₂, ell_pairRe, ell_pairIm, dotProduct_neg, dotProduct_smul,
    ← add_smul, smul_smul, ← add_smul, Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp only [smul_eq_mul]
  ring


/-! ### Modal form -/

omit [DecidableEq X] in
/-- A real rank-one matrix in complex modal coordinates:
`(L (b cᵀ) R)_ij = (L_i ⬝ b)(c ⬝ R_j)`. -/
@[tmio T, powerlib_foundation]
theorem modal_rankOne {ι : Type*} [Fintype ι] (L : Matrix ι X ℂ) (R : Matrix X ι ℂ)
    (b c : X → ℝ) (s : ℂ) (i j : ι) :
    (L * (s • (vecMulVec b c).map (algebraMap ℝ ℂ)) * R) i j =
      s * ((fun k => L i k) ⬝ᵥ ofv b * (ofv c ⬝ᵥ fun k => R k j)) := by
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, vecMulVec_apply, dotProduct,
    ofv, Finset.sum_mul, Finset.mul_sum, smul_eq_mul, Complex.coe_algebraMap]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

/-- The rows of `L` and the columns of `R` of a modal decomposition `L A R = diag λ`,
`L R = I`, `R L = I` are left and right eigenvectors with `L_m ⬝ R_m = 1`. -/
@[tmio T, powerlib_foundation]
theorem modal_eig {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι X ℂ} {R : Matrix X ι ℂ}
    {A : Matrix X X ℂ} {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * A * R = diagonal lam) (m : ι) :
    A *ᵥ (fun k => R k m) = lam m • (fun k => R k m) ∧
      (fun k => L m k) ᵥ* A = lam m • (fun k => L m k) ∧
      (fun k => L m k) ⬝ᵥ (fun k => R k m) = 1 := by
  have hAR : A * R = R * diagonal lam := by
    rw [← hΛ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
  have hLA : L * A = diagonal lam * L := by
    rw [← hΛ, Matrix.mul_assoc _ R L, hRL, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    have h := congrFun (congrFun hAR k) m
    rw [Matrix.mul_apply, mul_diagonal] at h
    simpa [mulVec, dotProduct, mul_comm] using h
  · funext k
    have h := congrFun (congrFun hLA m) k
    rw [Matrix.mul_apply, diagonal_mul] at h
    simpa [vecMul, dotProduct] using h
  · have h := congrFun (congrFun hLR m) m
    simpa [Matrix.mul_apply, dotProduct] using h

omit [DecidableEq X] in
/-- **The residue of a rank-one closed loop.** Let `A₀ = A + p b cᵀ` have the right and left
eigenvectors `r`, `l` at `μ` with `l ⬝ r = 1`, let `μI − A` be injective and
`u = (μI − A)⁻¹ b`, `u₂ = (μI − A)⁻¹ u`. Then `p (c ⬝ u) = 1` (the characteristic equation
`1 = p c(μI − A)⁻¹b`) and `p²(l ⬝ b)(c ⬝ r)(c ⬝ u₂) = 1`: the modal product
`ρ = (l ⬝ b)(c ⬝ r)` (the residue of `c(sI − A₀)⁻¹b` at `μ`) is `1/(p² c(μI − A)⁻²b)`. -/
@[tmio T, powerlib_foundation]
theorem rankOne_residue {A : Matrix X X ℂ} {b c l r u u₂ : X → ℂ} {p μ : ℂ}
    (hr : (A + p • vecMulVec b c) *ᵥ r = μ • r) (hl : l ᵥ* (A + p • vecMulVec b c) = μ • l)
    (hlr : l ⬝ᵥ r = 1) (hu : μ • u - A *ᵥ u = b) (hu₂ : μ • u₂ - A *ᵥ u₂ = u)
    (hinj : ∀ v, μ • v - A *ᵥ v = 0 → v = 0) :
    p * (c ⬝ᵥ u) = 1 ∧ p ^ 2 * (l ⬝ᵥ b * (c ⬝ᵥ r)) * (c ⬝ᵥ u₂) = 1 := by
  have hr' : μ • r - A *ᵥ r = (p * (c ⬝ᵥ r)) • b := by
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec] at hr
    rw [← hr]
    funext k; simp; ring
  have hrr : r = (p * (c ⬝ᵥ r)) • u := by
    have h := hinj (r - (p * (c ⬝ᵥ r)) • u) (by
      rw [mulVec_sub, mulVec_smul, smul_sub, smul_comm μ (p * (c ⬝ᵥ r)) u]
      rw [show μ • r - (p * (c ⬝ᵥ r)) • μ • u - (A *ᵥ r - (p * (c ⬝ᵥ r)) • A *ᵥ u) =
        (μ • r - A *ᵥ r) - (p * (c ⬝ᵥ r)) • (μ • u - A *ᵥ u) by module, hr', hu, sub_self])
    exact sub_eq_zero.1 h
  have key : ∀ v, l ⬝ᵥ (μ • v - A *ᵥ v) = p * (l ⬝ᵥ b) * (c ⬝ᵥ v) := by
    intro v
    rw [vecMul_add, vecMul_smul, vecMul_vecMulVec] at hl
    have hlA : l ᵥ* A = μ • l - (p * (l ⬝ᵥ b)) • c := by
      rw [← hl]; funext k; simp; ring
    rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, hlA, sub_dotProduct, smul_dotProduct,
      smul_dotProduct]
    simp
  have hlu : l ⬝ᵥ u = p * (l ⬝ᵥ b) * (c ⬝ᵥ u₂) := by rw [← hu₂, key]
  have h1 : l ⬝ᵥ r = p * (c ⬝ᵥ r) * (p * (l ⬝ᵥ b) * (c ⬝ᵥ u₂)) := by
    conv_lhs => rw [hrr]
    rw [dotProduct_smul, smul_eq_mul, hlu]
  rw [hlr] at h1
  refine ⟨?_, by linear_combination -h1⟩
  have hcr : c ⬝ᵥ r ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_smul] at hrr
    rw [hrr, dotProduct_zero] at hlr
    exact zero_ne_one hlr
  have h2 : c ⬝ᵥ r = p * (c ⬝ᵥ r) * (c ⬝ᵥ u) := by
    conv_lhs => rw [hrr]
    rw [dotProduct_smul, smul_eq_mul]
  have h3 : (c ⬝ᵥ r) * (p * (c ⬝ᵥ u) - 1) = 0 := by linear_combination -h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hcr)


omit [Fintype X] [DecidableEq X] in
/-- The complexification of `s • M`. -/
@[tmio T, powerlib_foundation]
theorem map_smul_real (s : ℝ) (M : Matrix X X ℝ) :
    (s • M).map (algebraMap ℝ ℂ) = (s : ℂ) • M.map (algebraMap ℝ ℂ) := by
  ext i j; simp

/-- **The Lur'e coefficients in modal coordinates.** With `ζ = c ⬝ z − d ⬝ ŵ`,
`κ₀ = c ⬝ A₀⁻¹ b` and `ψ₀ = ψ(q₀)`: `(L A₁ R)_ij = P''(ψ₀) ζ (L_i ⬝ b)(c ⬝ R_j)` and
`(L N̄₂ R)_ij = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)² κ₀)(L_i ⬝ b)(c ⬝ R_j)`. -/
@[tmio T, powerlib_foundation]
theorem modal_lur {ι : Type*} [Fintype ι] (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) (q0 : (X → ℝ) × (U → ℝ)) (z : X → ℂ) (w : U → ℂ)
    (L : Matrix ι X ℂ) (R : Matrix X ι ℂ) (i j : ι) :
    (L * smA1V (lurField A f0 b c d P) q0 w z * R) i j =
        (P₂ (ell c d q0) : ℂ) * ellC c d z w *
          ((fun k => L i k) ⬝ᵥ ofv b * (ofv c ⬝ᵥ fun k => R k j)) ∧
      (L * (n2Mean (lurField A f0 b c d P) q0 z w).map (algebraMap ℝ ℂ) * R) i j =
        ((‖ellC c d z w‖ ^ 2 / 4 * (P₃ (ell c d q0) - P₂ (ell c d q0) ^ 2 *
          (c ⬝ᵥ ((matX (lurField A f0 b c d P) q0)⁻¹ *ᵥ b))) : ℝ) : ℂ) *
          ((fun k => L i k) ⬝ᵥ ofv b * (ofv c ⬝ᵥ fun k => R k j)) :=
  ⟨by rw [smA1V_lur hP hP₁, modal_rankOne],
    by rw [n2Mean_lur hPc hP hP₁ hP₂, map_smul_real, modal_rankOne]⟩

/-- **`κ₀` for an angle that enters only through `ψ`.** If `A c = 0`, `c ⬝ c = 1` and
`p = P'(ψ₀) ≠ 0`, then `A₀ c = p b` and `κ₀ = c ⬝ A₀⁻¹ b = 1/p`. -/
@[tmio T, powerlib_foundation]
theorem kappa_lur (hP : ∀ x, HasDerivAt P (P₁ x) x) (q0 : (X → ℝ) × (U → ℝ))
    (hAc : A *ᵥ c = 0) (hcc : c ⬝ᵥ c = 1) (hp : P₁ (ell c d q0) ≠ 0)
    (hM : IsUnit (matX (lurField A f0 b c d P) q0).det) :
    c ⬝ᵥ ((matX (lurField A f0 b c d P) q0)⁻¹ *ᵥ b) = 1 / P₁ (ell c d q0) := by
  have hc : matX (lurField A f0 b c d P) q0 *ᵥ c = P₁ (ell c d q0) • b := by
    rw [matX_lur hP, add_mulVec, hAc, smul_mulVec, vecMulVec_mulVec]
    funext k; simp [hcc]
  generalize matX (lurField A f0 b c d P) q0 = M at hc hM ⊢
  generalize P₁ (ell c d q0) = p at hc hp ⊢
  have h := congrArg (M⁻¹ *ᵥ ·) hc
  simp only [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, mulVec_smul] at h
  have h' : M⁻¹ *ᵥ b = p⁻¹ • c := by
    rw [h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [h', dotProduct_smul, hcc, smul_eq_mul]; simp

/-- **`(L N̄₂ R)_ij` for an angle that enters only through `ψ`.** If `A c = 0`, `c ⬝ c = 1`,
`p = P'(ψ₀) ≠ 0` and `A₀` is invertible:
`(L N̄₂ R)_ij = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)²/p)(L_i ⬝ b)(c ⬝ R_j)` (`modal_lur` with `κ₀ = 1/p`,
`kappa_lur`). -/
@[tmio T, powerlib_foundation]
theorem modal_n2_of_kappa {ι : Type*} [Fintype ι] (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) (q0 : (X → ℝ) × (U → ℝ)) (hAc : A *ᵥ c = 0)
    (hcc : c ⬝ᵥ c = 1) (hp : P₁ (ell c d q0) ≠ 0)
    (hM : IsUnit (matX (lurField A f0 b c d P) q0).det) (z : X → ℂ) (w : U → ℂ)
    (L : Matrix ι X ℂ) (R : Matrix X ι ℂ) (i j : ι) :
    (L * (n2Mean (lurField A f0 b c d P) q0 z w).map (algebraMap ℝ ℂ) * R) i j =
      ((‖ellC c d z w‖ ^ 2 / 4 *
          (P₃ (ell c d q0) - P₂ (ell c d q0) ^ 2 / P₁ (ell c d q0)) : ℝ) : ℂ) *
        ((fun k => L i k) ⬝ᵥ ofv b * (ofv c ⬝ᵥ fun k => R k j)) := by
  rw [(modal_lur hPc hP hP₁ hP₂ q0 z w L R i j).2, kappa_lur hP q0 hAc hcc hp hM, mul_one_div]

/-- **The residue of a Lur'e mode.** For a simple mode `m` of `A₀ = A + P'(ψ₀) b cᵀ` in modal
coordinates and `u = (λ_m I − A)⁻¹ b`, `u₂ = (λ_m I − A)⁻¹ u` (`λ_m I − A` injective):
`P'(ψ₀)(c ⬝ u) = 1` and `P'(ψ₀)² ρ_m (c ⬝ u₂) = 1`, `ρ_m = (L_m ⬝ b)(c ⬝ R_m)`
(`rankOne_residue`, `modal_eig`). -/
@[tmio T, powerlib_foundation]
theorem residue_lur {ι : Type*} [Fintype ι] [DecidableEq ι] (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (q0 : (X → ℝ) × (U → ℝ)) {L : Matrix ι X ℂ} {R : Matrix X ι ℂ} {lam : ι → ℂ}
    (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (lurField A f0 b c d P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam)
    (m : ι) {u u₂ : X → ℂ} (hu : lam m • u - A.map (algebraMap ℝ ℂ) *ᵥ u = ofv b)
    (hu₂ : lam m • u₂ - A.map (algebraMap ℝ ℂ) *ᵥ u₂ = u)
    (hinj : ∀ v, lam m • v - A.map (algebraMap ℝ ℂ) *ᵥ v = 0 → v = 0) :
    (P₁ (ell c d q0) : ℂ) * (ofv c ⬝ᵥ u) = 1 ∧ (P₁ (ell c d q0) : ℂ) ^ 2 *
      ((fun k => L m k) ⬝ᵥ ofv b * (ofv c ⬝ᵥ fun k => R k m)) * (ofv c ⬝ᵥ u₂) = 1 := by
  obtain ⟨hr, hl, hlr⟩ := modal_eig hLR hRL hΛ m
  have hM : (matX (lurField A f0 b c d P) q0).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + (P₁ (ell c d q0) : ℂ) • vecMulVec (ofv b) (ofv c) := by
    rw [matX_lur hP]; ext i j; simp [ofv, vecMulVec_apply]
  rw [hM] at hr hl
  exact rankOne_residue hr hl hlr hu hu₂ hinj

omit [DecidableEq X] in
/-- `‖c ⬝ r̄‖ = ‖c ⬝ r‖` for a real `c`. -/
@[tmio T, powerlib_foundation]
theorem norm_dot_conj (c : X → ℝ) (r : X → ℂ) :
    ‖ofv c ⬝ᵥ fun k => starRingEnd ℂ (r k)‖ = ‖ofv c ⬝ᵥ r‖ := by
  rw [← Complex.norm_conj (ofv c ⬝ᵥ r)]
  congr 1
  simp [dotProduct, ofv, map_sum]

/-- **The tip ratio of the orbit term of a Lur'e mode.** With the pump `G = |P''| |ζ| |ρ|`
(`|(L A₁ R)_{m m̄}|` for conjugate modes, `modal_lur`, `norm_dot_conj`), `ε₁ = 2σ/G` and the
orbit term `Re (L N̄₂ R)_mm = ¼|ζ|² K Re ρ`: `χ_N = ε₁² Re (L N̄₂ R)_mm / σ = σ K Re(1/ρ)/P''²`,
independent of the drive amplitude `|ζ|`. -/
@[tmio T, powerlib_foundation]
theorem tipRatio_lur {σ P₂ K : ℝ} {ζ ρ : ℂ} (hσ : σ ≠ 0) (hP₂ : P₂ ≠ 0) (hζ : ζ ≠ 0)
    (hρ : ρ ≠ 0) :
    (2 * σ / (|P₂| * ‖ζ‖ * ‖ρ‖)) ^ 2 * (((‖ζ‖ ^ 2 / 4 * K : ℝ) : ℂ) * ρ).re / σ =
      σ * K * (ρ⁻¹).re / P₂ ^ 2 := by
  have h1 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have h2 : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  have h3 : 0 < |P₂| := abs_pos.2 hP₂
  rw [Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, ← sq_abs P₂]
  field_simp
  ring

end powerlib.ParametricResonance.LurOrbit
