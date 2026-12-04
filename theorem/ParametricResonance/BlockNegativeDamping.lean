import theorem.ParametricResonance.BlockDecoupling
import theorem.ParametricResonance.PeriodicAveraging
import theorem.ParametricResonance.BlockAllOrders

/-! # Negative first-order damping: Floquet instability at every pump depth

The first-order 2:1 criterion of `theorem/ParametricResonance/BlockAveragingPhysical.lean` decides
a core `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` for positive first-order damping (`Re λ₁ < 0`,
`λ₁ = u A₀' r`): stable below the threshold `|g/2| < |λ₁|`, unstable above it. With negative
first-order damping (`Re λ₁ > 0`) the averaged slow flow `M_slow(−Re λ₁, −Im λ₁, g/2)` has trace
`2 Re λ₁ > 0`, so one of its eigenvalues has positive real part whatever the pump `g`: below the
threshold a source, on it a zero and a positive eigenvalue, above it a saddle. This file proves
the corresponding Floquet statement: the core is Floquet unstable for all small `ε > 0`, for every
pump depth and detuning.

* The block monodromy (`block_unstable_trace`). For `Φ = [[P, Q], [R, S]]` on `Fin 2 ⊕ Y` with
  `‖P + I + εT M‖ ≤ Cε²`, `‖Q‖, ‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε`, `ρ(E) < 1` and `tr M > 0`: the exact
  Riccati decoupling (`BlockDecoupling.riccati_eventually`, `BlockDecoupling.spectrum_decoupled`)
  gives a critical block `P − QX = −(I + εT M) + O(ε²)` whose eigenvalues are multipliers, and
  `det(P − QX) = 1 + εT tr M + O(ε²) > 1` (`one_add_trace_le_det`), so one of them lies outside
  the unit circle (`Averaging.exists_eig_gt_of_det`). This complements
  `BlockAveraging.block_unstable` (`det M < 0`): together, `tr M > 0` or `det M < 0` gives
  instability, the block counterpart of `Averaging.averaging_floquetUnstable` for two states.
* Cores (`averagingN_unstable_damping`), physical coordinates (`physical_unstable_damping`) and
  three-state cores with a real stable pole (`three_unstable_damping`): `Re λ₁ > 0` gives Floquet
  instability for all small `ε > 0`, no condition on `A₁`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm, `T > 0`,
  `ρ(E) < 1` for the complexified `E`; the cores `BlockAveraging.fullN s d ω A_s A₁ B R ε` and the
  physical systems `BlockAveraging.physJ A₀c A₀' A₁ R ω ε` (remainder `ε² R_ε(t)`) of
  `theorem/ParametricResonance/BlockAveragingPhysical.lean` (`ω > 0`, `T = 2π/ω`,
  `ρ(e^{TA_s}) < 1`, real modal coordinates as hypotheses, or the eigen-data of a three-state core
  with a real pole `λ₃ < 0`); statements for all sufficiently small `ε > 0`.
* The case `Re λ₁ = 0` (zero first-order damping) is not treated: the slow flow is then a centre
  or a saddle, decided by `|g/2| ≶ |Im λ₁|` at first order only off `|g/2| = |Im λ₁|`.
* Generic mathematics; no model family.

Source: first-order averaging at the 2:1 resonance (the slow flow of
`theorem/ParametricResonance/BlockAveragingPhysical.lean`, `BlockAveraging.monodromy_blocks`,
`BlockAveraging.shift_conj`, `BlockAveraging.physJ_eq`, `BlockAveraging.modal_three`); the
Riccati decoupling of `theorem/ParametricResonance/BlockDecoupling.lean`; the open item of
`theorem/PowerSystem/Synchronous/FluxDecayPumped.lean` (Model boundary: "negative first-order
damping below the threshold (no verdict of the data models)"); the oscillatory small-signal
instability of the wave-3 picture (mean damping `< 0`: unstable at every level, for every
modulation).

Results.
* `one_add_trace_le_det` — `det(I + Z) ≥ 1 + tr Z − 2‖Z‖²` for `2 × 2` matrices.
* `block_unstable_trace` — a block monodromy with `tr M > 0` has a multiplier outside the unit
  circle for all small `ε > 0`.
* `averagingN_unstable_damping`, `physical_unstable_damping`, `three_unstable_damping` — negative
  first-order damping gives Floquet instability, at every pump depth.

Corrections.
None: an extension (the first-order criterion with `Re λ₁ > 0`, which the threshold theorems do
not cover below the threshold).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.NegativeDamping

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (fullN shiftRe shiftIm expS physJ physLeft physRight modalP modalQ)
open TwoToOne (left right)
open Transform (complexSymm)

/-! ## Two by two determinants -/

/-- **A lower bound for `det(I + Z)`.** For a real `2 × 2` matrix `Z`,
`det(I + Z) = 1 + tr Z + det Z ≥ 1 + tr Z − 2‖Z‖²` (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem one_add_trace_le_det (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    1 + Z.trace - 2 * ‖Z‖ ^ 2 ≤ (1 + Z).det := by
  have e : (1 + Z).det = 1 + Z.trace + (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    simp [Matrix.add_apply]
    ring
  have hb : ∀ i j k l : Fin 2, |Z i j * Z k l| ≤ ‖Z‖ ^ 2 := fun i j k l => by
    rw [abs_mul, sq]
    exact mul_le_mul (LTI.abs_entry_le_norm Z i j)
      (LTI.abs_entry_le_norm Z k l) (abs_nonneg _) (norm_nonneg _)
  have h1 := neg_abs_le (Z 0 0 * Z 1 1)
  have h2 := le_abs_self (Z 0 1 * Z 1 0)
  rw [e]
  linarith [hb 0 0 1 1, hb 0 1 1 0]

/-- The trace of a `2 × 2` matrix is at most `2‖W‖`. -/
@[tmio T, powerlib_foundation] private theorem trace_le_two_norm
    (W : Matrix (Fin 2) (Fin 2) ℝ) : W.trace ≤ 2 * ‖W‖ := by
  rw [Matrix.trace_fin_two]
  have h0 := (abs_le.mp (LTI.abs_entry_le_norm W 0 0)).2
  have h1 := (abs_le.mp (LTI.abs_entry_le_norm W 1 1)).2
  linarith

/-! ## The block monodromy -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A block monodromy with a positive first-order trace is unstable.** Let `ρ(E) < 1`, `T > 0`
and `tr M > 0`. For all small `ε > 0`, every block matrix `[[P, Q], [R, S]]` with
`‖P + I + εT M‖ ≤ Cε²`, `‖Q‖ ≤ Cε`, `‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε` has an eigenvalue of modulus
`> 1`: the decoupled critical block `P − QX` (`BlockDecoupling.riccati_eventually`) is
`−(I + εT M) + O(ε²)`, its determinant `1 + εT tr M + O(ε²)` exceeds `1`, and its eigenvalues are
eigenvalues of the block matrix (`BlockDecoupling.spectrum_decoupled`). -/
@[tmio T, powerlib_foundation] theorem block_unstable_trace {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (htr : 0 < Ms.trace) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∃ ρ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖ρ‖ := by
  set m := ‖Ms‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := T * m + C) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  set K := C + C * (2 * κ * C) with hK
  have hK0 : 0 ≤ K := by positivity
  set L := T * m + K with hL
  have hL0 : 0 ≤ L := by positivity
  set c := T * Ms.trace with hc
  have hc0 : 0 < c := mul_pos hT htr
  set ε₁ := min (min 1 ε₀) (c / (2 * K + 2 * L ^ 2 + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min one_pos hε₀) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₁0] with ε ⟨hε0, hεlt⟩
  intro P Q R S hP hQ hR hS
  have hε1 : ε ≤ 1 := (hεlt.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ := (hεlt.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεc : ε < c / (2 * K + 2 * L ^ 2 + 1) := hεlt.trans_le (min_le_right _ _)
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hnM : ‖(ε * T) • Ms‖ = ε * T * m := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hP1 : ‖P + 1‖ ≤ (T * m + C) * ε := by
    have h := norm_sub_le (P + 1 + (ε * T) • Ms) ((ε * T) • Ms)
    rw [add_sub_cancel_right, hnM] at h
    nlinarith
  obtain ⟨-, -, X, hX, hXb⟩ := hric ε hε0 hεε₀ P Q R S hP1 hQ hR hS
  have hQX : ‖Q * X‖ ≤ C * (2 * κ * C) * ε ^ 2 :=
    calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.linfty_opNorm_mul Q X
      _ ≤ (C * ε) * (2 * κ * C * ε) := mul_le_mul hQ hXb (norm_nonneg _) (by positivity)
      _ = C * (2 * κ * C) * ε ^ 2 := by ring
  set W := (P - Q * X) + 1 + (ε * T) • Ms with hW
  have hWb : ‖W‖ ≤ K * ε ^ 2 := by
    have e : W = (P + 1 + (ε * T) • Ms) - Q * X := by rw [hW]; abel
    have h := norm_sub_le (P + 1 + (ε * T) • Ms) (Q * X)
    rw [← e] at h
    rw [hK]
    nlinarith
  set Z := (ε * T) • Ms - W with hZ
  have hneg : -(P - Q * X) = 1 + Z := by rw [hZ, hW]; abel
  have hZb : ‖Z‖ ≤ L * ε := by
    have h := norm_sub_le ((ε * T) • Ms) W
    rw [← hZ, hnM] at h
    have h2 : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hεsq hK0
    rw [hL]
    nlinarith
  have htrZ : ε * c - 2 * (K * ε ^ 2) ≤ Z.trace := by
    have e : Z.trace = ε * c - W.trace := by
      rw [hZ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hc]; ring
    rw [e]
    have := trace_le_two_norm W
    linarith
  have hdet : 1 < (P - Q * X).det := by
    have e : (P - Q * X).det = (1 + Z).det := by
      rw [← hneg, Matrix.det_neg]; simp
    rw [e]
    have h1 := one_add_trace_le_det Z
    have h2 : ‖Z‖ ^ 2 ≤ (L * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZb 2
    have h3 : ε * (2 * K + 2 * L ^ 2 + 1) < c := by
      rw [lt_div_iff₀ (by positivity)] at hεc; exact hεc
    nlinarith
  obtain ⟨μ, hμ, h1⟩ := Averaging.exists_eig_gt_of_det hdet
  refine ⟨μ, ?_, h1⟩
  rw [BlockDecoupling.spectrum_decoupled P Q R S hX]
  exact Or.inl hμ

/-! ## Cores and physical coordinates -/

/-- **Negative first-order damping destabilizes a core at every pump depth.** For
`BlockAveraging.fullN s d ω A_s A₁ B R ε` (`T = 2π/ω`; a remainder `ε² R_ε(t)`, `R_ε` continuous
and bounded uniformly for small `ε`, `R = 0` for the plain core) with `s − shiftRe B < 0` and
`ρ(e^{TA_s}) < 1`: Floquet unstable for all
small `ε > 0`, whatever the pump. -/
@[tmio T, powerlib_foundation] theorem averagingN_unstable_damping {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (hs : s - shiftRe B < 0)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) := by
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks s d hω As A B Rm hRc hRb
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have h := block_unstable_trace (Y := Y) hT
    (Ms := slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
      (Element.pump A.toBlocks₁₁ left right / 2))
    (by rw [trace_slowFlowMatrix]; linarith) hρ hC
  filter_upwards [h, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  obtain ⟨ρ, hρm, hρ1⟩ := hε P Q R S hP hQ hR hS
  exact ⟨ρ, by rw [heq]; exact hρm, hρ1⟩

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Negative first-order damping in physical coordinates.** With real modal coordinates `P`,
`Q = P⁻¹` of the critical matrix (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`),
for `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)`, `R_ε` continuous and
bounded uniformly for small `ε`: `Re λ₁ > 0` gives Floquet instability for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_unstable_damping {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hs : 0 < (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) := by
  rw [BlockAveraging.shift_conj P Q A0'] at hs
  have hs' : 0 - shiftRe (Q * A0' * P) < 0 := by simp at hs; linarith
  obtain ⟨hRc', hRb'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hRc hRb
  have h := averagingN_unstable_damping (d := 0) hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
    (fun ε t => Q * Rm ε t * P) hε1 hRc' hRb' hs' hρ
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεe⟩
  obtain ⟨ρ, hρ, hn1⟩ := hε
  refine ⟨ρ, ?_, hn1⟩
  have hfun : physJ A0c A0' A1 Rm ω ε = fun t => P * fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
      (fun ε t => Q * Rm ε t * P) ε t * Q :=
    funext fun t => BlockAveraging.physJ_eq hPQ hA0 A0' A1 Rm ε t
  rw [hfun, Periodic.monodromy, zero_add, BlockAveraging.transition_conj
    (BlockAveraging.continuous_fullN _ _ _ _ _ _ _ _ (hRc' ε hε0 hεe.le)) hPQ hQP hT]
  rw [Periodic.monodromy, zero_add] at hρ
  exact (Set.ext_iff.1 (BlockAveraging.spectrum_conj hPQ hQP _) _).2 hρ

end Physical

/-- **Negative first-order damping of a three-state core.** A core with the pair `±jΩ`
(eigenvectors `r`, `u`, `u r = 1`) and a real pole `λ₃ < 0` (eigenvectors `r₃`, `u₃`,
`u₃ r₃ = 1`), driven at `ω = 2Ω`: `Re λ₁ > 0`, `λ₁ = u A₀' r`, makes
`A₀c + ε(A₀' + Re{A₁ e^{2jΩt}})` Floquet unstable for all small `ε > 0`, for every `A₁`. -/
@[tmio T, powerlib_foundation] theorem three_unstable_damping {Ω l3 : ℝ} (hΩ : 0 < Ω)
    (hl3 : l3 < 0) {A0c : Matrix (Fin 3) (Fin 3) ℝ} {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A0c.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A0c.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A0c *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A0c = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ) (A1 : Matrix (Fin 3) (Fin 3) ℂ)
    (hs : 0 < (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 0 (2 * Ω) ε) (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := BlockAveraging.modal_three hΩ.ne' hr hu hur hr3 hu3 hur3
  have hω : 0 < 2 * Ω := by linarith
  have hA0 : modalQ u u3 * A0c * modalP r r3 = fromBlocks (complexSymm 0 (2 * Ω / 2)) 0 0 !![l3] :=
      by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hq : ‖expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / (2 * Ω))‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl3
  exact physical_unstable_damping hω hPQ hQP _ hA0 A0' A1 0 (CR := 0) one_pos
    (fun _ _ _ => continuous_const) (fun _ _ _ _ => by simp) (by rw [hL, hR]; exact hs)
    (BlockAveraging.spectralRadius_lt_one_of_norm _ hq)

end powerlib.ParametricResonance.NegativeDamping
