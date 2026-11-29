import theorem.ParametricResonance.SmoothForcedOrbitThird
import theorem.ParametricResonance.ForcedOrbitCriticalMultipliers
import theorem.ParametricResonance.CriticalMultiplierExpansion

/-! # The critical multiplier of the forced orbit on `Δ = 0`, to third order

`ForcedOrbitThird.orbit_boundary_third` and `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`
decide the forced orbit on the degenerate first-order boundary (`|λ₁| = |g/2|`, `Re λ₁ < 0`,
`Δ = 0`) by the sign of `Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ A₂ A₃`; only the side of
the unit circle was stated. This file locates the critical multiplier:
`μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴)`, `σ = −Re λ₁ > 0`, `T = 2π/ω`, at every level of the chain:

* frame monodromies `diag(−I, E) Φ_z(T)` of `ż = (εF + ε²G + ε³H + ε⁴W_ε) z`
  (`frame_critical_multiplier_thirdR`: `μ_c = −1 − (frameThirdR F G H T E/(T tr F̄₁₁)) ε³ + O(ε⁴)`,
  `CriticalExpansion.critical_multiplier_third` with the blocks of
  `RemainderThird.frame_blocks_third`);
* physical coordinates `BlockAveraging.physJR` (`physicalR3_critical_multiplier`; the frame form
  `RemainderThird.physical_monodromy_frame3`, conjugate monodromies have one spectrum,
  `ForcedOrbitCritical.spectrum_conj_eq`);
* the forced orbit of `ẏ = A y + ε b(t) + N_ε(t, y)` (`orbit_critical_multiplier_third`, level
  L1; its variational matrix is `physJR` with `R₂ = A₂`, `R₃ = D_x y₃ + B₃`,
  `ForcedOrbitThird.orbit_variational_third`);
* the forced orbit of a `C⁵` field (`smooth_orbit_critical_multiplier_third`, the variational
  equation of the actual nonlinear orbit: level L0 data, the estimates of
  `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`).

The sign convention is that of `ThirdOrderIdentification.core_critical_multiplier_third`
(`μ_c = −1 − (T thirdK/(2 Re a₁)) ε³`): the coefficient of `Δ₃` is `−1/(T tr M) = 1/(2σT) > 0`,
so `Δ₃ > 0` puts `μ_c` inside the unit circle (`μ_c > −1`) and `Δ₃ < 0` outside, the verdict of
`orbit_boundary_third`; `|μ_c + 1|/ε³ → |Δ₃|/(2σT)` measures the distance at third order, and the
critical Floquet exponent is `ln|μ_c|/T = −(Δ₃/(2σT²)) ε³ + O(ε⁴)`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm; the frame,
  physical, forced-orbit and smooth statements under the hypotheses of
  `RemainderThird.frame_boundary_thirdR`, `RemainderThird.physicalR3_boundary_third`,
  `ForcedOrbitThird.orbit_boundary_third` and `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`
  (`F : ℝ^X × ℝ → ℝ^X` of class `C⁵` at `q₀`, `F(q₀) = 0`, scalar drive `w₀ + εV̂ cos ωt`, state
  perturbation `εA₀'`, deviation coordinates). Statements for all sufficiently small `ε > 0`,
  constants existential; `μ_c` is a real eigenvalue of the monodromy (complex spectrum).
* That `μ_c` is the only multiplier near `−1` other than `μ_o = −1 + 2σTε + O(ε²)`, and a simple
  one, is the second-order cluster statement
  (`theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean`,
  `theorem/ParametricResonance/ForcedOrbitClusterMultiplicity.lean`), unchanged on `Δ = 0`.
* Generic mathematics; no model family.

Source: the open item of the wave-10 report of this library (the location of the critical
multiplier at third order) and of `theorem/ParametricResonance/ForcedOrbitCriticalMultipliers.lean`
(Scope: "the location of the multipliers at third order is not derived");
`CriticalExpansion.critical_multiplier_third`, `RemainderThird.frame_blocks_third`,
`RemainderThird.secondData_eff`, `RemainderThird.physical_monodromy_frame3`,
`ForcedOrbitThird.orbit_variational_third`, `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`;
the reduction of a block monodromy to its critical factor (Kato, *Perturbation Theory for Linear
Operators*, Ch. II); third-order perturbation of a forced periodic orbit (Nayfeh–Mook,
*Nonlinear Oscillations*, Ch. 5).

Results.
* `frame_critical_multiplier_thirdR` — frame monodromies with second- and third-order data.
* `physicalR3_critical_multiplier` — physical coordinates.
* `orbit_critical_multiplier_third` — the forced orbit (level L1), general nonlinearity.
* `smooth_orbit_critical_multiplier_third` — the forced orbit of a `C⁵` field.

Corrections.
* The coefficient of `Δ₃` in `μ_c + 1` is positive: `μ_c = −1 + c Δ₃ ε³ + O(ε⁴)` with
  `c = 1/(2σT) = −1/(T tr M) > 0` (as in `ThirdOrderIdentification.core_critical_multiplier_third`,
  written there as `−1 − (T thirdK/(2 Re a₁)) ε³` with `Re a₁ < 0`); a form `−1 − c Δ₃ ε³` with
  `c > 0` would put the multiplier of a stable orbit (`Δ₃ > 0`) outside the unit circle.

Family and connection conclusions.
None: static evidence on linear periodic systems and periodically forced ODEs (Floquet
multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThirdMultiplier

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open BlockBoundary (effSecond)
open RemainderSecond (critIntegral frameConj)
open RemainderThird (secondData thirdData frameThirdR effThirdR expansionConst physThird)

/-! ## Frame monodromies with second- and third-order data -/

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A real root of `det(ν I − Φ)` is a complex eigenvalue of `Φ`. -/
@[tmio T, powerlib_foundation] private theorem mem_spectrum_of_det₃
    {Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {ν : ℝ}
    (h : (ν • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - Φ).det = 0) :
    (ν : ℂ) ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hmap : (ν : ℂ) • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) - Φ.map (algebraMap ℝ ℂ) =
      (ν • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) - Φ).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  exact not_isUnit_zero

set_option maxHeartbeats 2000000 in
/-- **The critical multiplier of a frame monodromy with second- and third-order data.** Let a
family of matrices be, for `0 < ε ≤ ε₁`, the frame monodromy `Φ(ε) = diag(−I, E) Φ_z(T)` with
`Φ_z` the transition matrix of `ż = (εF + ε²G + ε³H + ε⁴W_ε) z` (`F`, `G`, `H` continuous and
bounded, `W_ε` continuous and bounded uniformly in `ε`, `T > 0`), `ρ(E) < 1`, the critical block of
the mean on the first-order boundary (`det F̄₁₁ = 0 > tr F̄₁₁`) and the second-order quantity void,
`mixedDet(F̄₁₁, effSecond F T E + (∫₀ᵀ G)₁₁) = 0`. Then there is `K` such that for all small
`ε > 0` the matrix `Φ(ε)` has a real eigenvalue
`μ_c = −1 − (frameThirdR F G H T E/(T tr F̄₁₁)) ε³ + O(ε⁴)` (error `≤ Kε⁴`): the quantity deciding
`RemainderThird.frame_boundary_thirdR` is the `ε³` coefficient of the critical multiplier. -/
@[tmio T, powerlib_foundation] theorem frame_critical_multiplier_thirdR
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {W : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH MW : ℝ} (hT : 0 < T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) (hW : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (W ε)) (hMF0 : 0 ≤ MF)
    (hMG0 : 0 ≤ MG) (hMH0 : 0 ≤ MH) (hMW0 : 0 ≤ MW) (hMF : ∀ t, ‖F t‖ ≤ MF)
    (hMG : ∀ t, ‖G t‖ ≤ MG) (hMH : ∀ t, ‖H t‖ ≤ MH)
    (hMW : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖W ε t‖ ≤ MW) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Φ ε =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H t + ε ^ 4 • W ε t) T
          0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0)
    (hmix : mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
      (effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      |μ - (-1 - frameThirdR F G H T E /
          (T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace) * ε ^ 3)| ≤ K * ε ^ 4 := by
  set C := (1 + ‖E‖) * (‖secondData F G T‖ + ‖thirdData F G H T‖ +
    expansionConst (Fin 2 ⊕ Y) MF MG MH MW T) with hC
  have hC0 : 0 ≤ C := by
    have := RemainderThird.expansionConst_nonneg (X := Fin 2 ⊕ Y) hMF0 hMG0 hMH0 hMW0 hT.le
    positivity
  have heq := RemainderThird.secondData_eff F G T E
  obtain ⟨K, hK, h⟩ := CriticalExpansion.critical_multiplier_third
    (N := (secondData F G T).toBlocks₁₁) (N₃ := (thirdData F G H T).toBlocks₁₁)
    (Q₁ := -(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂))
    (Q₂ := -(secondData F G T).toBlocks₁₂)
    (R₁ := T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁))
    (R₂ := E * (secondData F G T).toBlocks₂₁)
    (S₁ := T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂)) hT hρ hdet htr
    (by rw [heq]; exact hmix) hC0
  refine ⟨K, hK, ?_⟩
  have hmin : 0 < min ε₁ 1 := lt_min hε₁ one_pos
  filter_upwards [h, BlockAveraging.eventually_lt_nhdsGT hmin] with ε hε ⟨hε0, hε1⟩
  have hεa : ε ≤ ε₁ := hε1.le.trans (min_le_left _ _)
  have hεb : ε ≤ 1 := hε1.le.trans (min_le_right _ _)
  obtain ⟨hP, hQ, hR, hS⟩ := RemainderThird.frame_blocks_third hT hF hG hH (hW ε hε0 hεa) hMF hMG
    hMH (hMW ε hε0 hεa) hMF0 hMG0 hMH0 hMW0 E hε0 hεb
  obtain ⟨μ, hμ, hbd⟩ := hε _ _ _ _ hP hQ hR hS
  refine ⟨μ, ?_, ?_⟩
  · rw [hmono ε hε0 hεa]
    exact mem_spectrum_of_det₃ hμ
  · rw [heq] at hbd
    exact hbd

end Frame

/-! ## Physical coordinates -/

section Physical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open TwoToOne (base left right)
open BlockAveraging (fullR FzcB expS physJR physLeft physRight shiftRe shiftIm)

set_option maxHeartbeats 4000000 in
/-- **Physical coordinates: the critical multiplier at third order.** For the variational matrix
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²(R₂(t) + ε R₃(t) + ε² R₄,ε(t))` (`BlockAveraging.physJR`;
`R₂`, `R₃` continuous, `R₄,ε` continuous and bounded uniformly in small `ε`) with real modal
coordinates `Q A₀c P = diag(base(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, on the first-order
boundary `|λ₁| = |g/2|`, `Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`), where the second-order
quantity of `RemainderSecond.physicalR2_boundary` vanishes: with `σ = −Re λ₁ > 0` and
`Δ₃ = physThird P Q A_s ω A₀' A₁ R₂ R₃` there is `K` such that for all small `ε > 0` the monodromy
has a real Floquet multiplier `μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴)` (error `≤ Kε⁴`). -/
@[tmio T, powerlib_foundation] theorem physicalR3_critical_multiplier {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {R₂ R₃ : ℝ → Matrix X X ℝ} {R₄ : ℝ → ℝ → Matrix X X ℝ} {ε₁ CR : ℝ}
    (hε₁ : 0 < ε₁) (hR₂ : Continuous R₂) (hR₃ : Continuous R₃)
    (hR₄c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₄ ε))
    (hR₄b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₄ ε t‖ ≤ CR)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hmix : mixedDet (slowFlowMatrix (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
          (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im)
          (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2))
        (effSecond (FzcB 0 0 ω (2 * Real.pi / ω) As
            (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P))
          (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) +
          critIntegral ω (2 * Real.pi / ω) (fun t => Q * R₂ t * P)) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ,
      (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy
        (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
      |μ - (-1 + physThird P Q As ω A0' A1 R₂ R₃ /
          (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re *
            (2 * Real.pi / ω)) * ε ^ 3)| ≤ K * ε ^ 4 := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  set B := Q * A0' * P with hBd
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj P Q A0'
  have hpump := BlockAveraging.pump_conj P Q A1
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hre : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re = shiftRe B := by
    rw [hshift]; simp
  have him : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im = shiftIm B := by
    rw [hshift]; simp
  have hn : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      shiftRe B ^ 2 + shiftIm B ^ 2 := by
    rw [hshift, Complex.sq_norm, Complex.normSq_add_mul_I]
  -- the frame data
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_FzcB 0 0 ω hT.le As Am B
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  have hR₂' : Continuous (fun t => Q * R₂ t * P) :=
    (continuous_const.matrix_mul hR₂).matrix_mul continuous_const
  have hR₃' : Continuous (fun t => Q * R₃ t * P) :=
    (continuous_const.matrix_mul hR₃).matrix_mul continuous_const
  obtain ⟨hR₄c', hR₄b'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hR₄c hR₄b
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hR₂'.continuousOn
  obtain ⟨C3, hC3⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hR₃'.continuousOn
  have hG : ∀ t, ‖frameConj ω T As (fun t => Q * R₂ t * P) t‖ ≤ CP * max C2 0 * CP := fun t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t ht => (hC2 t ht).trans (le_max_left _ _)) t
  have hH : ∀ t, ‖frameConj ω T As (fun t => Q * R₃ t * P) t‖ ≤ CP * max C3 0 * CP := fun t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t ht => (hC3 t ht).trans (le_max_left _ _)) t
  have hW : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖frameConj ω T As (fun t => Q * R₄ ε t * P) t‖ ≤
      CP * max (‖Q‖ * CR * ‖P‖) 0 * CP := fun ε h0 h1 t =>
    RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP
      (fun t _ => (hR₄b' ε h0 h1 t).trans (le_max_left _ _)) t
  have hF11 := BlockAveraging.average_toBlocks₁₁_B 0 0 hω As Am B
  have hdet : (slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
      (Element.pump Am.toBlocks₁₁ left right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, hpump, ← hb, hn]; ring
  have htr' : (slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
      (Element.pump Am.toBlocks₁₁ left right / 2)).trace =
        -2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re := by
    rw [trace_slowFlowMatrix, hre]; ring
  have htr : (slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
      (Element.pump Am.toBlocks₁₁ left right / 2)).trace < 0 := by
    rw [htr']; linarith
  have hMeq : slowFlowMatrix (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
      (-(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im)
      (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2) =
      slowFlowMatrix (0 - shiftRe B) (0 - shiftIm B)
        (Element.pump Am.toBlocks₁₁ left right / 2) := by
    rw [hre, him, hpump, zero_sub, zero_sub]
  have hG11 := RemainderSecond.integral_frameConj_toBlocks₁₁ ω hT.le As hR₂'
  rw [hMeq, ← hF11, ← hG11] at hmix
  rw [← hF11] at hdet htr htr'
  obtain ⟨K, hK, h⟩ := frame_critical_multiplier_thirdR
    (Φ := fun ε => Q * Periodic.monodromy
      (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε) T 0 * P)
    (W := fun ε t => frameConj ω T As (fun t => Q * R₄ ε t * P) t) hT hε₁
    (BlockAveraging.continuous_FzcB 0 0 ω T As Am B)
    (RemainderSecond.continuous_frameConj ω T As hR₂')
    (RemainderSecond.continuous_frameConj ω T As hR₃')
    (fun ε h0 h1 => RemainderSecond.continuous_frameConj ω T As (hR₄c' ε h0 h1))
    hMF0 (by positivity) (by positivity) (by positivity) hMF hG hH hW hρ
    (fun ε h0 h1 => RemainderThird.physical_monodromy_frame3 hω hPQ hQP As hA0 A0' A1 hR₂ hR₃ R₄ ε
      (hR₄c ε h0 h1)) hdet htr hmix
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨μ, hμ, hbd⟩ := hε
  refine ⟨μ, ?_, ?_⟩
  · have hc := ForcedOrbitCritical.spectrum_conj_eq hPQ hQP
      (Q * Periodic.monodromy
        (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε) T 0 * P)
    have hPQM : P * (Q * Periodic.monodromy
        (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε) T 0 * P) * Q =
        Periodic.monodromy
          (physJR A0c A0' A1 (fun ε t => R₂ t + ε • R₃ t + ε ^ 2 • R₄ ε t) ω ε) T 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
        Matrix.mul_one]
    rw [hPQM] at hc
    rw [hc]
    exact hμ
  · have hfr : physThird P Q As ω A0' A1 R₂ R₃ = frameThirdR (FzcB 0 0 ω T As Am B)
        (frameConj ω T As (fun t => Q * R₂ t * P)) (frameConj ω T As (fun t => Q * R₃ t * P)) T
        (expS As T) := rfl
    have hco : -1 - frameThirdR (FzcB 0 0 ω T As Am B)
        (frameConj ω T As (fun t => Q * R₂ t * P)) (frameConj ω T As (fun t => Q * R₃ t * P)) T
        (expS As T) / (T * (T⁻¹ • ∫ t in (0 : ℝ)..T, FzcB 0 0 ω T As Am B t).toBlocks₁₁.trace) *
          ε ^ 3 =
        -1 + physThird P Q As ω A0' A1 R₂ R₃ /
          (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re * T) * ε ^ 3 := by
      rw [htr', hfr]
      have hσ0 : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re ≠ 0 := hs.ne
      field_simp
      ring
    rw [hco] at hbd
    exact hbd

end Physical

/-! ## The forced orbit, level L1 -/

section Orbit

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open TwoToOne (base)
open BlockAveraging (expS modX physJR physLeft physRight)
open ForcedOrbitSecond (orbitMixed)

set_option maxHeartbeats 2000000 in
/-- **The critical multiplier of the forced orbit on `Δ = 0`, level L1.** Under the hypotheses of
`ForcedOrbitThird.orbit_boundary_third` (forced system `ẏ = A y + ε b(t) + N_ε(t, y)`, orbit data
`h₂`, `y₂`, `h₃`, `y₃`, Jacobian data `D_x`, `A₁`, `A₂`, `B₃`, real modal coordinates of `A` with
`ρ(e^{TA_s}) < 1`, `T = 2π/ω`, the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0`, and
`Δ = orbitMixed P Q A_s ω A₀' A₁ᶜ A₂ = 0`): for all small `ε > 0` the forced orbit exists (unique
in the ball of radius `cε`), and with `σ = −Re λ₁ > 0`,
`Δ₃ = physThird P Q A_s ω A₀' A₁ᶜ A₂ (D_x y₃ + B₃)` there is `K` such that for all small `ε > 0`
the variational equation along the orbit has a real Floquet multiplier
`μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴)` (error `≤ Kε⁴`). -/
@[tmio T, powerlib_foundation] theorem orbit_critical_multiplier_third {A Minv : Matrix X X ℝ}
    {T : ℝ} (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {h₃ : ℝ → X → ℝ} (h₃c : Continuous h₃) (h₃p : ∀ t, h₃ (t + T) = h₃ t) {K₃ : ℝ}
    (hN₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖N ε t (ε • y₁ t + ε ^ 2 • y₂ t) - ε ^ 2 • h₂ t - ε ^ 3 • h₃ t‖ ≤ K₃ * ε ^ 4)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + T) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (A *ᵥ y₃ t + h₃ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ A₂ B₃ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hB₃ : Continuous B₃)
    (hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t + ε ^ 2 • y₂ t) - A - ε • A₁ t - ε ^ 2 • A₂ t - ε ^ 3 • B₃ t‖ ≤
        KJ * ε ^ 4)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (hlink : ∀ t, A₁ t = A0' + modX A1 ω t)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' A1 A₂ = 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
            (algebraMap ℝ ℂ)) ∧
          |μ - (-1 + physThird P Q As ω A0' A1 A₂ (fun t => Dx (y₃ t) + B₃ t) /
              (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re * T) * ε ^ 3)| ≤
            K' * ε ^ 4 := by
  obtain ⟨c, ε1, CR, hc, hε1, R₄, hR₄c, hR₄b, hmain⟩ :=
    ForcedOrbitThird.orbit_variational_third hT hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d
      h₂c h₂p hN₂ h₂yp h₂d h₃c h₃p hN₃ h₃yp h₃d hKJ hKD hDx hJc hJL hA₁ hA₂ hB₃ hJ₃
  have hy₃c : Continuous y₃ := continuous_iff_continuousAt.2 fun t => (h₃d t).continuousAt
  have hA₃c : Continuous (fun t => Dx (y₃ t) + B₃ t) :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₃c).add hB₃
  obtain ⟨K', hK', hph⟩ := physicalR3_critical_multiplier hω hPQ hQP As hA0 A0' A1 hε1 hA₂ hA₃c
    hR₄c hR₄b hs hbd hsr hΔ
  have hJeq : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) →
      (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
      (fun t => Jf ε t (y t)) =
        physJR A A0' A1 (fun ε t => A₂ t + ε • (Dx (y₃ t) + B₃ t) + ε ^ 2 • R₄ ε t) ω ε := by
    intro ε h0 h1 y hy1 hy2 hy3
    rw [(hmain ε h0 h1).2 y hy1 hy2 hy3]
    funext t
    simp only [physJR, BlockAveraging.physJ, hlink, smul_add, smul_smul]
    module
  refine ⟨c, hc, ?_, K', hK', ?_⟩
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [hph, BlockAveraging.eventually_lt_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [hJeq ε h0 h1.le y hy1 hy2 hy3, hTω]
    exact hε

end Orbit

/-! ## The forced orbit of a smooth field -/

section Smooth

variable {X : Type*} [Fintype X] [DecidableEq X]

open Metric
open TwoToOne (base)
open BlockAveraging (expS modX physJR physLeft physRight)
open ForcedOrbit (taylor_sub exists_taylor_ball jacX matX matX_mulVec smDx smM1 smB smN smJ smDu
  smA1 smooth_estimates smooth_link harm norm_prod_zero continuous_toMatrix exists_minv_of_modal
  exists_lipschitz_ball quad_remainder smN_rhs exists_bound_of_periodic_vec)
open ForcedOrbitSecond (taylor_two smK smH2 smB2 smooth_h2_bound smooth_jac_lip continuous_smK
  smK_periodic smK_smul continuous_smH2 continuous_smB2 smH2_periodic orbitMixed smooth_orbit_L0)
open ForcedOrbitThird (smH3 smB3 smooth_h3_bound smooth_B3_bound continuous_smH3 smH3_periodic
  continuous_smB3)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem exists_bound_smK₄ (z : X → ℂ) (Vh : ℝ) {ω : ℝ}
    (hω : 0 < ω) : ∃ B, 0 ≤ B ∧ ∀ t, ‖smK z Vh ω t‖ ≤ B := by
  obtain ⟨Bh, hBh⟩ := exists_bound_of_periodic_vec (ForcedOrbit.continuous_harm z ω)
    (ForcedOrbit.harm_periodic z hω.ne') (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
  refine ⟨max (max Bh |Vh|) 0, le_max_right _ _, fun t => ?_⟩
  rw [smK, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ((hBh t).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    ((le_max_right _ _).trans (le_max_left _ _))


set_option maxHeartbeats 8000000 in
/-- **The critical multiplier of the forced orbit of a `C⁵` field on `Δ = 0`.** `F(x₀, w₀) = 0`,
drive `w₀ + εV̂ cos ωt`, state perturbation `εA₀'`; real modal coordinates of `∂ₓF(q₀)` with the
pair `±jω/2` and `ρ(e^{TA_s}) < 1` (`T = 2π/ω`); `z` the first-order forced response, `y₂`, `y₃`
`T`-periodic second- and third-order forced responses (`ForcedOrbitSecond.smH2`,
`ForcedOrbitThird.smH3`); the first-order boundary `|λ₁| = |g/2|`, `Re λ₁ < 0` with `Δ = 0`.
With `σ = −Re λ₁ > 0` and `Δ₃ = physThird P Q A_s ω A₀' A₁ A₂ A₃` (the quantity deciding
`ForcedOrbitThird.smooth_orbit_boundary_third_floquet`): for all small `ε > 0` the forced orbit
exists (unique in the ball of radius `cε`), and there is `K` such that for all small `ε > 0` the
variational equation `ξ̇ = smJ(t, y(t)) ξ` along it has a real Floquet multiplier
`μ_c = −1 + (Δ₃/(2σT)) ε³ + O(ε⁴)` (error `≤ Kε⁴`); the critical Floquet exponent is
`ln|μ_c|/T = −(Δ₃/(2σT²)) ε³ + O(ε⁴)`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_critical_multiplier_third {Y : Type*}
    [Fintype Y] [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 5 F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    {y₃ : ℝ → X → ℝ} (h₃yp : ∀ t, y₃ (t + 2 * Real.pi / ω) = y₃ t)
    (h₃d : ∀ t, HasDerivAt y₃ (matX F q0 *ᵥ y₃ t + smH3 F q0 Vh ω A0' z y₂ t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) = 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (F (q0.1 + y t,
          q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy
            (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
          |μ - (-1 + physThird P Q As ω A0' (smA1 F q0 Vh z)
              (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t)
              (fun t => smDx F q0 (y₃ t) + smB3 F q0 Vh ω z y₂ t) /
              (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re *
                (2 * Real.pi / ω)) * ε ^ 3)| ≤ K' * ε ^ 4 := by
  have hF3 : ContDiffAt ℝ 3 F q0 := hF.of_le (by norm_num)
  have hF4 : ContDiffAt ℝ 4 F q0 := hF.of_le (by norm_num)
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  obtain ⟨K, ρ, ε0, -, KD, hK, hρ, hε0, -, hKD, hNc, hN0, hNL, hDx, hJc, -⟩ :=
    smooth_estimates hF3 hF0 Vh ω A0'
  obtain ⟨Minv, hL, hR⟩ := exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  obtain ⟨r1, L1, hr1, hL1, hN2b⟩ := smooth_h2_bound hF3 hF0 Vh ω A0' z
  obtain ⟨r3, L3, hr3, hL3, hJLb⟩ := smooth_jac_lip hF3 Vh ω A0'
  obtain ⟨r4, L4, hr4, hL4, hN3b⟩ := smooth_h3_bound hF4 hF0 Vh ω A0' z y₂
  obtain ⟨r5, L5, hr5, hL5, hJ3b⟩ := smooth_B3_bound hF Vh ω A0' z y₂
  obtain ⟨Bk, hBk0, hBk⟩ := exists_bound_smK₄ z Vh hω
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  obtain ⟨E0, hE0⟩ := exists_bound_of_periodic_vec hy₂c h₂yp hT
  set B2 := max E0 0 with hB2
  have hB2b : ∀ t, ‖y₂ t‖ ≤ B2 := fun t => (hE0 t).trans (le_max_left _ _)
  have hB20 : 0 ≤ B2 := le_max_right _ _
  set a := |Vh| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  set ρ' := min ρ (r3 / 3) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'3 : ρ' ≤ r3 / 3 := min_le_right _ _
  set ε0' := min (min ε0 1) (min (r1 / (Bk + 1)) (min (r3 / (3 * (a + 1)))
    (min (r4 / (Bk + B2 + 1)) (r5 / (Bk + B2 + 1))))) with hε0'
  have hε0'p : 0 < ε0' := lt_min (lt_min hε0 one_pos)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε0'a : ε0' ≤ ε0 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0'b : ε0' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε0'1 : ε0' ≤ r1 / (Bk + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε0'3 : ε0' ≤ r3 / (3 * (a + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε0'4 : ε0' ≤ r4 / (Bk + B2 + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε0'5 : ε0' ≤ r5 / (Bk + B2 + 1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hkn : ∀ ε t, 0 ≤ ε → ‖ε • smK z Vh ω t‖ ≤ ε * Bk := fun ε t hε => by
    rw [norm_smul, Real.norm_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (hBk t) hε
  have hk2n : ∀ ε t, 0 ≤ ε → ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ ε ^ 2 * B2 :=
    fun ε t hε => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_prod_zero]
      exact mul_le_mul_of_nonneg_left (hB2b t) (by positivity)
  have hεBk : ∀ ε r, 0 ≤ ε → 0 < r → ε ≤ r / (Bk + 1) → ε * Bk ≤ r := fun ε r hε hr h => by
    rw [le_div_iff₀ (by positivity)] at h; nlinarith
  have hsum : ∀ ε t r, 0 ≤ ε → ε ≤ 1 → 0 < r → ε ≤ r / (Bk + B2 + 1) →
      ‖ε • smK z Vh ω t‖ + ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤ r := by
    intro ε t r hε hε1 hr h
    rw [le_div_iff₀ (by positivity)] at h
    have h1 := hkn ε t hε
    have h2 := hk2n ε t hε
    have : ε ^ 2 * B2 ≤ ε * B2 := mul_le_mul_of_nonneg_right (by nlinarith) hB20
    nlinarith
  have hcube : ∀ ε t (L : ℝ), 0 ≤ ε → 0 ≤ L → L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * Bk ^ 3 * ε ^ 3 :=
    fun ε t L hε hL0 => by
      have h1 := hkn ε t hε
      have h2 : ‖ε • smK z Vh ω t‖ ^ 3 ≤ (ε * Bk) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 3
      calc L * ‖ε • smK z Vh ω t‖ ^ 3 ≤ L * (ε * Bk) ^ 3 := mul_le_mul_of_nonneg_left h2 hL0
        _ = L * Bk ^ 3 * ε ^ 3 := by ring
  set Q4 := Bk ^ 4 + Bk ^ 2 * B2 + B2 ^ 2 with hQ4
  have hquart : ∀ ε t (L : ℝ), 0 ≤ ε → 0 ≤ L →
      L * (‖ε • smK z Vh ω t‖ ^ 4 + ‖ε • smK z Vh ω t‖ ^ 2 *
        ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ +
        ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2) ≤ L * Q4 * ε ^ 4 := by
    intro ε t L hε hL0
    have h1 := hkn ε t hε
    have h2 := hk2n ε t hε
    have n1 := norm_nonneg (ε • smK z Vh ω t)
    have n2 := norm_nonneg (ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ))
    have a1 : ‖ε • smK z Vh ω t‖ ^ 4 ≤ (ε * Bk) ^ 4 := pow_le_pow_left₀ n1 h1 4
    have a2 : ‖ε • smK z Vh ω t‖ ^ 2 ≤ (ε * Bk) ^ 2 := pow_le_pow_left₀ n1 h1 2
    have a3 : ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ^ 2 ≤ (ε ^ 2 * B2) ^ 2 :=
      pow_le_pow_left₀ n2 h2 2
    have a4 : ‖ε • smK z Vh ω t‖ ^ 2 * ‖ε ^ 2 • ((y₂ t, (0 : ℝ)) : (X → ℝ) × ℝ)‖ ≤
        (ε * Bk) ^ 2 * (ε ^ 2 * B2) := mul_le_mul a2 h2 n2 (by positivity)
    calc _ ≤ L * ((ε * Bk) ^ 4 + (ε * Bk) ^ 2 * (ε ^ 2 * B2) + (ε ^ 2 * B2) ^ 2) := by
          gcongr
      _ = L * Q4 * ε ^ 4 := by rw [hQ4]; ring
  -- the restricted hypotheses
  have hNc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smN F q0 Vh ω A0' ε p.1 p.2) (Set.univ ×ˢ closedBall 0 ρ') :=
    fun ε h0 h1 => (hNc ε h0 (h1.trans hε0'a)).mono
      (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN0' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t 0‖ ≤ K * ε ^ 2 :=
    fun ε h0 h1 => hN0 ε h0 (h1.trans hε0'a)
  have hNL' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t y1 y2, ‖y1‖ ≤ ρ' → ‖y2‖ ≤ ρ' →
      ‖smN F q0 Vh ω A0' ε t y1 - smN F q0 Vh ω A0' ε t y2‖ ≤
        K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖ := fun ε h0 h1 t y1 y2 hy1 hy2 =>
    hNL ε h0 (h1.trans hε0'a) t y1 y2 (hy1.trans hρ'ρ) (hy2.trans hρ'ρ)
  have hJc' : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smJ F q0 Vh ω A0' ε p.1 p.2) (Set.univ ×ˢ closedBall 0 ρ') :=
    fun ε h0 h1 => (hJc ε h0 (h1.trans hε0'a)).mono
      (Set.prod_mono le_rfl (closedBall_subset_closedBall hρ'ρ))
  have hN₂ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t, ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t) -
      ε ^ 2 • smH2 F q0 Vh ω A0' z t‖ ≤ (L1 * Bk ^ 3) * ε ^ 3 := fun ε h0 h1 t =>
    (hN2b ε t ((hkn ε t h0.le).trans (hεBk ε r1 h0.le hr1 (h1.trans hε0'1)))).trans
      (hcube ε t L1 h0.le hL1)
  have hN₃ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t,
      ‖smN F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - ε ^ 2 • smH2 F q0 Vh ω A0' z t -
        ε ^ 3 • smH3 F q0 Vh ω A0' z y₂ t‖ ≤ (L4 * Q4) * ε ^ 4 := fun ε h0 h1 t =>
    (hN3b ε t (hsum ε t r4 h0.le (h1.trans hε0'b) hr4 (h1.trans hε0'4))).trans
      (hquart ε t L4 h0.le hL4)
  set KJ := L3 * (1 + a) + L5 * Q4 with hKJ
  have hQ40 : 0 ≤ Q4 := by positivity
  have hKJ0 : 0 ≤ KJ := by positivity
  have hJ₃ : ∀ ε, 0 < ε → ε ≤ ε0' → ∀ t,
      ‖smJ F q0 Vh ω A0' ε t (ε • harm z ω t + ε ^ 2 • y₂ t) - matX F q0 -
        ε • (smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) -
        ε ^ 2 • (smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) - ε ^ 3 • smB3 F q0 Vh ω z y₂ t‖ ≤
        KJ * ε ^ 4 := fun ε h0 h1 t => by
    refine (hJ3b ε t (hsum ε t r5 h0.le (h1.trans hε0'b) hr5 (h1.trans hε0'5))).trans
      ((hquart ε t L5 h0.le hL5).trans ?_)
    have : L5 * Q4 ≤ KJ := by rw [hKJ]; nlinarith [mul_nonneg hL3 (by linarith : (0:ℝ) ≤ 1 + a)]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0' → ∀ t (y y' : X → ℝ), ‖y‖ ≤ ρ' → ‖y'‖ ≤ ρ' →
      ‖smJ F q0 Vh ω A0' ε t y - smJ F q0 Vh ω A0' ε t y' - smDx F q0 (y - y')‖ ≤
        KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖ := fun ε h0 h1 t y y' hy hy' => by
    have hεa : ε * a ≤ r3 / 3 := by
      have h := h1.trans hε0'3
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have hm : ‖y‖ + ‖y'‖ + ε * a ≤ r3 := by linarith
    refine (hJLb ε t y y' h0 hm).trans ?_
    have hd0 := norm_nonneg (y - y')
    have hk : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ KJ * (‖y‖ + ‖y'‖ + ε) := by
      have hy0 := norm_nonneg y
      have hy'0 := norm_nonneg y'
      have h2 : L3 * (‖y‖ + ‖y'‖ + ε * a) ≤ L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) := by
        nlinarith [mul_nonneg hL3 ha0, mul_nonneg (mul_nonneg hL3 ha0) (add_nonneg hy0 hy'0)]
      have h3 : L3 * (1 + a) * (‖y‖ + ‖y'‖ + ε) ≤ KJ * (‖y‖ + ‖y'‖ + ε) :=
        mul_le_mul_of_nonneg_right (by rw [hKJ]; nlinarith [mul_nonneg hL5 hQ40]) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hk hd0
  have hA₁ : Continuous (fun t => smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) :=
    ((LinearMap.continuous_of_finiteDimensional (smDx F q0)).comp
      (ForcedOrbit.continuous_harm z ω)).add hDu
  have hA₂ : Continuous (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) :=
    ((LinearMap.continuous_of_finiteDimensional (smDx F q0)).comp hy₂c).add
      (continuous_smB2 F q0 Vh ω z)
  have h := orbit_critical_multiplier_third hT hL hR hb hbp hK hρ'0 hε0'p hNc' hNp hN0' hNL' hpp hpd
    (continuous_smH2 F q0 Vh ω A0' z) (smH2_periodic F q0 Vh hω.ne' A0' z) hN₂ h₂yp h₂d
    (continuous_smH3 F q0 Vh ω A0' z hy₂c) (smH3_periodic F q0 Vh hω.ne' A0' z h₂yp) hN₃ h₃yp h₃d
    hKJ0 hKD hDx hJc' hJL hA₁ hA₂ (continuous_smB3 F q0 Vh ω z hy₂c) hJ₃ hω rfl hPQ hQP As hA0 A0'
    (smA1 F q0 Vh z) hlink hsr hs hbd hΔ
  simp only [smN_rhs] at h
  exact h

end Smooth

end powerlib.ParametricResonance.ThirdMultiplier
