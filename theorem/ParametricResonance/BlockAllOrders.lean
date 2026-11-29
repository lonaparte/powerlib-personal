import theorem.ParametricResonance.CriticalBranch
import theorem.ParametricResonance.BlockThirdOrder

/-! # Frame monodromies and block cores at every order

`theorem/ParametricResonance/CriticalBranch.lean` decides the first-order boundary of a block
monodromy whose entries are analytic in `ε`, at every order, by the Taylor coefficients of its
critical exponent. This file supplies the analyticity for the frame monodromies of
`BlockThirdOrder` and the block cores of `BlockAveraging`, identifies the first coefficients with
the named quantities of the second- and third-order theorems, and gives the fourth order.

* The Picard series is a power series in `ε` (`monodromy_analytic`): the transition matrix is
  LeanForControl's Peano–Baker series, whose terms for `εF` are `εᵏ Nₖ` (`peanoBakerTerm_smul`)
  with `‖Nₖ(T)‖ ≤ ‖I‖ (M_F T)ᵏ/k!`; every entry of `Φ_ε(T)` is an entire function of `ε` with
  Taylor coefficients the entries of `Nₖ(T)`, `N₁ = ∫₀ᵀ F`, `N₂ = Boundary.secondTerm`,
  `N₃ = ThirdOrder.thirdTerm`, `N₄ = fourthTerm` (`peanoBakerTerm_low`).
* Frames: `diag(−I, E) Φ_ε(T)` is analytic with coefficients `frameCoeff F T E n =
  diag(−I, E) Nₙ(T)` (`frame_family`). Its effective coefficients are `F₀ = T F̄₁₁`
  (`frame_effCoeff_zero`), `F₁ = BlockBoundary.effSecond`, `F₂ = BlockThirdOrder.effThirdFrame`,
  `F₃ = effFourthFrame` (`frame_effCoeff_low`); the coefficients of `det F` are
  `δ₀ = T² det F̄₁₁`, `δ₁ = T mixedDet(F̄₁₁, N_eff)`, `δ₂ = BlockThirdOrder.frameThird`,
  `δ₃ = frameFourth` (`frame_detCoeff_low`); hence, with `κₖ = frameKappa F T E k`,
  `κ₁ = mixedDet(F̄₁₁, N_eff)/tr F̄₁₁`, `κ₂ = frameThird/(T tr F̄₁₁)` if `κ₁ = 0`, and
  `κ₃ = frameFourth/(T tr F̄₁₁)` if `κ₁ = κ₂ = 0` (`frameKappa_low`), where
  `frameFourth = mixedDet(N_eff, N_eff3) + T mixedDet(F̄₁₁, N_eff4)` (the fourth order, the first
  beyond `BlockThirdOrder`).
* The verdict at every order: the first nonvanishing `κₖ` decides, `κₖ < 0` all multipliers
  inside the unit circle, `κₖ > 0` a multiplier outside (`frame_all_orders`); if every `κₖ`
  vanishes, `−1` is an exact multiplier and none exceeds `1` in modulus (`frame_flat`). For the
  cores `BlockAveraging.fullB s d ω A_s A₁ B ε` on the first-order boundary: `core_all_orders`,
  `core_flat` (a real Floquet solution with `x(nT) = (−1)ⁿ x(0)`; `fullB_periodic`).

Scope.
* Generic: `ż = εF(t) z` on `ℝ^X` (finite `X`), `F` bounded (operator `L∞` norm), `T ≥ 0`;
  frame monodromies `diag(−I, E) Φ_ε(T)` on `Fin 2 ⊕ Y` with `ρ(E) < 1`, `T > 0`, on the
  first-order boundary `det F̄₁₁ = 0 > tr F̄₁₁`; statements for all sufficiently small `ε > 0`.
* Cores: `BlockAveraging.fullB s d ω A_s A₁ B ε`, `ω > 0`, `T = 2π/ω`, on the first-order boundary
  with positive first-order damping, `ρ(e^{TA_s}) < 1`.
* `frameFourth` is a function of the Picard terms `N₁ … N₄` of the standard form and of `E`; its
  closed form free of `e^{TA_s}` is `FourthOrderIdentification.frameFourth_closed_form`, and every
  `frameKappa F T E k` is harmonic (`AllOrdersIdentification.frameKappa_eq_harmonic`; on the
  `k`-th order boundary `κₖ = T harmK D k/(2 Re a₁)`, `AllOrdersIdentification.frameKappa_harmonic`;
  `theorem/ParametricResonance/AllOrdersIdentification.lean`).
* If every harmonic decisive quantity vanishes (`AllOrdersIdentification.harmK D k = 0` for all
  `k`), `core_flat` holds (`AllOrdersIdentification.core_flat_harmonic`).
* Generic mathematics; no model family.

Source: the wave-10 question of this library (the degenerate boundaries `mixedDet = 0`,
`frameThird = 0` of `theorem/ParametricResonance/BlockBoundary.lean`,
`theorem/ParametricResonance/BlockThirdOrder.lean`); the Peano–Baker series (Hespanha, *Linear
Systems Theory*, Ch. 5; LeanForControl `LinearSystems.stateTransitionMatrix`,
`LinearSystems.norm_peanoBakerTerm_le`, `LinearSystems.summable_peanoBakerTerm`); analytic
dependence of the monodromy on a parameter (Yakubovich–Starzhinskii, *Linear Differential
Equations with Periodic Coefficients*); `CriticalBranch.branch_verdict`,
`CriticalBranch.branch_flat`, `CriticalBranch.effCoeff_one` … `effCoeff_three`,
`BlockThirdOrder.monodromy_fullB_frame`, `BlockAveraging.average_toBlocks₁₁_B`.

Results.
* Picard series: `fourthTerm`, `peanoBakerTerm_smul`, `peanoBakerTerm_low`, `abs_entry_le_norm`,
  `abs_det_sub_le`, `monodromy_analytic`.
* Frames: `frameCoeff`, `frameKappa`, `frame_family`, `frame_effCoeff_zero`, `effFourthFrame`,
  `frameFourth`, `frame_effCoeff_low`, `frame_detCoeff_low`, `frameKappa_low`,
  `frame_all_orders`, `frame_flat`.
* Cores: `fullB_periodic`, `core_all_orders`, `core_flat`.

Corrections.
None: an extension (every order of `BlockBoundary.frame_boundary` /
`BlockThirdOrder.frame_boundary_third` and `BlockThirdOrder.averagingB_boundary_third`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAllOrders

open Matrix Filter Topology Set Finset
open scoped Matrix.Norms.Operator
open Boundary (mixedDet secondTerm)
open ThirdOrder (thirdTerm)
open CriticalBranch

/-! ## The Picard series of the monodromy is a power series in `ε` -/

section Picard

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The fourth Picard term over `[0, t]`: `∫₀ᵗ A(r) N₃(r) dr`, `N₃ = ThirdOrder.thirdTerm`. -/
def fourthTerm (A : ℝ → Matrix X X ℝ) (t : ℝ) : Matrix X X ℝ :=
  ∫ r in (0 : ℝ)..t, A r * thirdTerm A r

/-- The Peano–Baker terms of `ε F` are `εᵏ` times those of `F`. -/
@[tmio T, powerlib_foundation] theorem peanoBakerTerm_smul (F : ℝ → Matrix X X ℝ) (ε : ℝ)
    (k : ℕ) (t s : ℝ) :
    LinearSystems.peanoBakerTerm (fun r => ε • F r) k t s =
      ε ^ k • LinearSystems.peanoBakerTerm F k t s := by
  induction k generalizing t with
  | zero => simp [LinearSystems.peanoBakerTerm]
  | succ k ih =>
    simp only [LinearSystems.peanoBakerTerm]
    simp_rw [ih]
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext r
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm]

/-- The first four Peano–Baker terms from `0` are the Picard terms `∫₀ᵗ A`, `N₂`, `N₃`, `N₄`. -/
@[tmio T, powerlib_foundation] theorem peanoBakerTerm_low (A : ℝ → Matrix X X ℝ) (t : ℝ) :
    LinearSystems.peanoBakerTerm A 1 t 0 = ∫ r in (0 : ℝ)..t, A r ∧
      LinearSystems.peanoBakerTerm A 2 t 0 = secondTerm A t ∧
      LinearSystems.peanoBakerTerm A 3 t 0 = thirdTerm A t ∧
      LinearSystems.peanoBakerTerm A 4 t 0 = fourthTerm A t := by
  have h1 : ∀ t, LinearSystems.peanoBakerTerm A 1 t 0 = ∫ r in (0 : ℝ)..t, A r := fun t => by
    simp [LinearSystems.peanoBakerTerm]
  have h2 : ∀ t, LinearSystems.peanoBakerTerm A 2 t 0 = secondTerm A t := fun t => by
    rw [LinearSystems.peanoBakerTerm, secondTerm]
    simp_rw [h1]
  have h3 : ∀ t, LinearSystems.peanoBakerTerm A 3 t 0 = thirdTerm A t := fun t => by
    rw [LinearSystems.peanoBakerTerm, thirdTerm]
    simp_rw [h2]
  refine ⟨h1 t, h2 t, h3 t, ?_⟩
  rw [LinearSystems.peanoBakerTerm, fourthTerm]
  simp_rw [h3]

omit [DecidableEq X] in
/-- An entry is bounded by the operator `L∞` norm. -/
@[tmio T, powerlib_foundation] theorem abs_entry_le_norm {Z : Type*} [Fintype Z]
    (A : Matrix X Z ℝ) (i : X) (j : Z) : |A i j| ≤ ‖A‖ := by
  classical
  have h1 : A i j = (A *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h1, ← Real.norm_eq_abs]
  have hs : ‖(Pi.single j (1 : ℝ) : Z → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  calc ‖(A *ᵥ Pi.single j 1) i‖ ≤ ‖A *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
    _ ≤ ‖A‖ * ‖(Pi.single j (1 : ℝ) : Z → ℝ)‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖A‖ := mul_one _

/-- `|det A − det B| ≤ 2‖A − B‖(‖A‖ + ‖B‖)` for real `2 × 2` matrices (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem abs_det_sub_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    |A.det - B.det| ≤ 2 * ‖A - B‖ * (‖A‖ + ‖B‖) := by
  have e : ∀ i j : Fin 2, |A i j - B i j| ≤ ‖A - B‖ := fun i j => by
    have := abs_entry_le_norm (A - B) i j
    simpa using this
  have a : ∀ i j : Fin 2, |A i j| ≤ ‖A‖ := abs_entry_le_norm A
  have b : ∀ i j : Fin 2, |B i j| ≤ ‖B‖ := abs_entry_le_norm B
  have key : ∀ x y u w : ℝ, |x * y - u * w| ≤ |x - u| * |y| + |u| * |y - w| := fun x y u w => by
    have : x * y - u * w = (x - u) * y + u * (y - w) := by ring
    rw [this]
    calc |(x - u) * y + u * (y - w)| ≤ |(x - u) * y| + |u * (y - w)| := abs_add_le _ _
      _ = |x - u| * |y| + |u| * |y - w| := by rw [abs_mul, abs_mul]
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  have h1 := key (A 0 0) (A 1 1) (B 0 0) (B 1 1)
  have h2 := key (A 0 1) (A 1 0) (B 0 1) (B 1 0)
  have hsplit : |A 0 0 * A 1 1 - A 0 1 * A 1 0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0)| ≤
      |A 0 0 * A 1 1 - B 0 0 * B 1 1| + |A 0 1 * A 1 0 - B 0 1 * B 1 0| := by
    have : A 0 0 * A 1 1 - A 0 1 * A 1 0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0) =
        (A 0 0 * A 1 1 - B 0 0 * B 1 1) - (A 0 1 * A 1 0 - B 0 1 * B 1 0) := by ring
    rw [this]; exact abs_sub _ _
  have hn : 0 ≤ ‖A - B‖ := norm_nonneg _
  have m1 : |A 0 0 - B 0 0| * |A 1 1| ≤ ‖A - B‖ * ‖A‖ :=
    mul_le_mul (e 0 0) (a 1 1) (abs_nonneg _) hn
  have m2 : |B 0 0| * |A 1 1 - B 1 1| ≤ ‖B‖ * ‖A - B‖ :=
    mul_le_mul (b 0 0) (e 1 1) (abs_nonneg _) (norm_nonneg _)
  have m3 : |A 0 1 - B 0 1| * |A 1 0| ≤ ‖A - B‖ * ‖A‖ :=
    mul_le_mul (e 0 1) (a 1 0) (abs_nonneg _) hn
  have m4 : |B 0 1| * |A 1 0 - B 1 0| ≤ ‖B‖ * ‖A - B‖ :=
    mul_le_mul (b 0 1) (e 1 0) (abs_nonneg _) (norm_nonneg _)
  nlinarith

/-- **The monodromy is a power series in `ε`.** For `ż = εF(t) z` (`‖F‖ ≤ M_F`, `T ≥ 0`) every
entry of the monodromy `Φ_ε(T)` is analytic at `ε = 0` with Taylor coefficients the entries of
the Peano–Baker (Picard) terms `Nₖ(T)`: `Φ_ε(T) = ∑ₖ εᵏ Nₖ(T)` for every `ε`, with
`‖Nₖ(T)‖ ≤ ‖I‖ (M_F T)ᵏ/k!` (a series of infinite radius). -/
@[tmio T, powerlib_foundation] theorem monodromy_analytic {F : ℝ → Matrix X X ℝ}
    {MF : ℝ} (hM : ∀ t, ‖F t‖ ≤ MF) {T : ℝ} (hT : 0 ≤ T) (i j : X) :
    AnalyticAt ℝ (fun ε : ℝ => Periodic.monodromy (fun t => ε • F t) T 0 i j) 0 ∧
      ∀ n, tc (fun ε => Periodic.monodromy (fun t => ε • F t) T 0 i j) n =
        LinearSystems.peanoBakerTerm F n T 0 i j := by
  have hM0 : 0 ≤ MF := (norm_nonneg _).trans (hM 0)
  have hT' : (0 : ℝ) + T = T := zero_add T
  -- the entry series
  have hser : ∀ ε, Periodic.monodromy (fun t => ε • F t) T 0 i j =
      ∑' n, LinearSystems.peanoBakerTerm F n T 0 i j * ε ^ n := by
    intro ε
    have hle : ∀ s ∈ Set.uIcc (0 : ℝ) T, ‖ε • F s‖ ≤ |ε| * MF := fun s _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM s) (abs_nonneg _)
    have hsum := LinearSystems.summable_peanoBakerTerm (A := fun r => ε • F r) hle
    rw [Periodic.monodromy, hT', Periodic.transition, LinearSystems.stateTransitionMatrix]
    have h2 : HasSum (fun k => LinearSystems.peanoBakerTerm (fun r => ε • F r) k T 0 i j)
        ((∑' k, LinearSystems.peanoBakerTerm (fun r => ε • F r) k T 0) i j) :=
      Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum i) j
    rw [← h2.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [peanoBakerTerm_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  -- the coefficient bound
  have hbd : ∀ n, |LinearSystems.peanoBakerTerm F n T 0 i j| ≤
      ‖(1 : Matrix X X ℝ)‖ * (MF * T) ^ n / n.factorial := by
    intro n
    refine (abs_entry_le_norm _ i j).trans ?_
    have := LinearSystems.norm_peanoBakerTerm_le (A := F) (t₀ := 0) (t₁ := T)
      (fun s _ => hM s) n T Set.right_mem_uIcc
    rwa [sub_zero, abs_of_nonneg hT] at this
  have hsumm : ∀ r : ℝ, 0 ≤ r → Summable fun n =>
      |LinearSystems.peanoBakerTerm F n T 0 i j| * r ^ n := by
    intro r hr
    have hexp := (Real.summable_pow_div_factorial (MF * T * r)).mul_left ‖(1 : Matrix X X ℝ)‖
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hexp
    calc |LinearSystems.peanoBakerTerm F n T 0 i j| * r ^ n
        ≤ ‖(1 : Matrix X X ℝ)‖ * (MF * T) ^ n / n.factorial * r ^ n :=
          mul_le_mul_of_nonneg_right (hbd n) (by positivity)
      _ = ‖(1 : Matrix X X ℝ)‖ * ((MF * T * r) ^ n / n.factorial) := by
          rw [mul_pow]; ring
  exact tc_of_tsum hsumm hser

end Picard

/-! ## Frame monodromies -/

section Frame

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The Taylor coefficients `diag(−I, E) Nₙ(T)` of a frame monodromy `diag(−I, E) Φ_ε(T)`
(`Nₙ` the Peano–Baker terms of `F`). -/
def frameCoeff (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) (n : ℕ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks (-1) 0 0 E * LinearSystems.peanoBakerTerm F n T 0

/-- The Taylor coefficients `κₖ` of the critical exponent of a frame monodromy
(`CriticalBranch.kappaCoeff` of the effective coefficients of `frameCoeff`). -/
def frameKappa (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) (k : ℕ) :
    ℝ :=
  kappaCoeff (fun k => (effCoeff (frameCoeff F T E) k).trace)
    (detCoeff (effCoeff (frameCoeff F T E))) k

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem diag_mul_blocks (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-1) 0 0 E * Φ = fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁)
      (E * Φ.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

/-- **The frame family is analytic.** `ε ↦ diag(−I, E) Φ_ε(T)` has entries analytic at `0`,
Taylor coefficients `frameCoeff F T E`, and value `diag(−I, E)` at `ε = 0`. -/
@[tmio T, powerlib_foundation] theorem frame_family {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {MF : ℝ} (hM : ∀ t, ‖F t‖ ≤ MF) {T : ℝ} (hT : 0 ≤ T) (E : Matrix Y Y ℝ) :
    (∀ i j, AnalyticAt ℝ (fun ε : ℝ => (fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) i j) 0) ∧
    (∀ n, mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) n =
      frameCoeff F T E n) ∧
    fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => (0 : ℝ) • F t) T 0 =
      fromBlocks (-1) 0 0 E := by
  have hz := fun i j => (monodromy_analytic hM hT i j).1
  have hD : ∀ i j, AnalyticAt ℝ (fun _ : ℝ => (fromBlocks (-1) 0 0 E :
      Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) i j) 0 := fun i j => analyticAt_const
  have hmz : ∀ n, mtc (fun ε => Periodic.monodromy (fun t => ε • F t) T 0) n =
      LinearSystems.peanoBakerTerm F n T 0 := fun n => by
    ext i j; exact (monodromy_analytic hM hT i j).2 n
  have hmtc : ∀ n, mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0) n = frameCoeff F T E n := by
    intro n
    rw [mtc_mul (f := fun _ => fromBlocks (-1) 0 0 E) hD hz, Finset.sum_eq_single 0]
    · rw [mtc_const, ite_eq_left rfl, Nat.sub_zero, hmz, frameCoeff]
    · intro i _ hi
      rw [mtc_const, ite_eq_right hi, Matrix.zero_mul]
    · intro h; simp at h
  refine ⟨analyticAt_mul_entry (f := fun _ => fromBlocks (-1) 0 0 E) hD hz, hmtc, ?_⟩
  have h := hmtc 0
  rw [mtc_zero, frameCoeff] at h
  rw [h]
  simp [LinearSystems.peanoBakerTerm]

@[tmio T, powerlib_foundation] private theorem frameCoeff_blocks
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) (n : ℕ) :
    (frameCoeff F T E n).toBlocks₁₁ = -(LinearSystems.peanoBakerTerm F n T 0).toBlocks₁₁ ∧
    (frameCoeff F T E n).toBlocks₁₂ = -(LinearSystems.peanoBakerTerm F n T 0).toBlocks₁₂ ∧
    (frameCoeff F T E n).toBlocks₂₁ = E * (LinearSystems.peanoBakerTerm F n T 0).toBlocks₂₁ ∧
    (frameCoeff F T E n).toBlocks₂₂ = E * (LinearSystems.peanoBakerTerm F n T 0).toBlocks₂₂ := by
  rw [frameCoeff, diag_mul_blocks]
  simp

@[tmio T, powerlib_foundation] private theorem frameCoeff_zero
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) :
    frameCoeff F T E 0 = fromBlocks (-1) 0 0 E := by
  simp [frameCoeff, LinearSystems.peanoBakerTerm]

/-- The first-order effective matrix of a frame: `F₀ = T F̄₁₁` (`F̄ = (1/T)∫₀ᵀ F`). -/
@[tmio T, powerlib_foundation] theorem frame_effCoeff_zero
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ) :
    effCoeff (frameCoeff F T E) 0 = T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ := by
  have h0 : (frameCoeff F T E 0).toBlocks₂₁ = 0 := by rw [frameCoeff_zero]; simp
  rw [effCoeff_zero _ h0, (frameCoeff_blocks F T E 1).1, neg_neg,
    (peanoBakerTerm_low F T).1]
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- The fourth-order effective matrix of a frame monodromy `diag(−I, E) Φ_z(T)`:
`CriticalBranch.effFourth` of the frame blocks `Pₙ = −(Nₙ)₁₁`, `Qₙ = −(Nₙ)₁₂`, `Rₙ = E (Nₙ)₂₁`,
`Sₙ = E (Nₙ)₂₂` with `N₁ = T F̄`, `N₂ = Boundary.secondTerm F T`, `N₃ = ThirdOrder.thirdTerm F T`,
`N₄ = fourthTerm F T`. -/
def effFourthFrame (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  effFourth (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁)) (-(secondTerm F T).toBlocks₁₁)
    (-(fourthTerm F T).toBlocks₁₁) (-(T • (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₂))
    (-(secondTerm F T).toBlocks₁₂) (-(thirdTerm F T).toBlocks₁₂)
    (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₁)) (E * (secondTerm F T).toBlocks₂₁)
    (E * (thirdTerm F T).toBlocks₂₁) E (T • (E * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂))
    (E * (secondTerm F T).toBlocks₂₂)

/-- The decisive fourth-order quantity of a frame monodromy (the coefficient `δ₃` of
`det F(ε)`): `mixedDet(N_eff, N_eff3) + T mixedDet(F̄₁₁, N_eff4)` with
`N_eff = BlockBoundary.effSecond F T E`, `N_eff3 = BlockThirdOrder.effThirdFrame F T E`,
`N_eff4 = effFourthFrame F T E`. -/
def frameFourth (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (T : ℝ) (E : Matrix Y Y ℝ) : ℝ :=
  mixedDet (BlockBoundary.effSecond F T E) (BlockThirdOrder.effThirdFrame F T E) +
    T * mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (effFourthFrame F T E)

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem toBlocks_smul (c : ℝ)
    (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ ∧ (c • M).toBlocks₁₂ = c • M.toBlocks₁₂ ∧
      (c • M).toBlocks₂₁ = c • M.toBlocks₂₁ ∧ (c • M).toBlocks₂₂ = c • M.toBlocks₂₂ :=
  ⟨by ext; rfl, by ext; rfl, by ext; rfl, by ext; rfl⟩

@[tmio T, powerlib_foundation] private theorem mixedDet_smul_left (c : ℝ)
    (M N : Matrix (Fin 2) (Fin 2) ℝ) : mixedDet (c • M) N = c * mixedDet M N := by
  simp only [Boundary.mixedDet, Matrix.trace_smul, Matrix.smul_mul, smul_eq_mul]
  ring

/-- **The effective coefficients of a frame are the named effective matrices**:
`F₁ = BlockBoundary.effSecond F T E`, `F₂ = BlockThirdOrder.effThirdFrame F T E`,
`F₃ = effFourthFrame F T E` (`F₀ = T F̄₁₁` is `frame_effCoeff_zero`). -/
@[tmio T, powerlib_foundation] theorem frame_effCoeff_low
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ) :
    effCoeff (frameCoeff F T E) 1 = BlockBoundary.effSecond F T E ∧
      effCoeff (frameCoeff F T E) 2 = BlockThirdOrder.effThirdFrame F T E ∧
      effCoeff (frameCoeff F T E) 3 = effFourthFrame F T E := by
  have h0 : (frameCoeff F T E 0).toBlocks₂₁ = 0 := by rw [frameCoeff_zero]; simp
  have hE0 : (frameCoeff F T E 0).toBlocks₂₂ = E := by rw [frameCoeff_zero]; simp
  set Fb := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFb
  have hint : ∫ t in (0 : ℝ)..T, F t = T • Fb := by
    rw [hFb, smul_smul, mul_inv_cancel₀ hT, one_smul]
  obtain ⟨p1, q1, r1, s1⟩ := frameCoeff_blocks F T E 1
  obtain ⟨p2, q2, r2, s2⟩ := frameCoeff_blocks F T E 2
  obtain ⟨p3, q3, r3, s3⟩ := frameCoeff_blocks F T E 3
  obtain ⟨p4, q4, r4, s4⟩ := frameCoeff_blocks F T E 4
  obtain ⟨n1, n2, n3, n4⟩ := peanoBakerTerm_low F T
  rw [n1, hint] at p1 q1 r1 s1
  rw [n2] at p2 q2 r2 s2
  rw [n3] at p3 q3 r3 s3
  rw [n4] at p4 q4 r4 s4
  obtain ⟨b11, b12, b21, b22⟩ := toBlocks_smul T Fb
  refine ⟨?_, ?_, ?_⟩
  · rw [effCoeff_one _ h0, p2, q1, r1, hE0, BlockBoundary.effSecond, ← hFb, b12, b21]
    simp only [neg_neg, Matrix.mul_smul]
  · rw [effCoeff_two _ h0, p1, p3, q1, q2, r1, r2, hE0, s1, BlockThirdOrder.effThirdFrame,
      ← hFb, b11, b12, b21, b22]
    simp only [BlockDecoupling.effThird, neg_neg, Matrix.mul_smul, one_smul]
  · rw [effCoeff_three _ h0, p1, p2, p4, q1, q2, q3, r1, r2, r3, hE0, s1, s2, effFourthFrame,
      ← hFb, b11, b12, b21, b22]
    simp only [Matrix.mul_smul]

/-- **The coefficients of `det F(ε)` of a frame in the named quantities**: `δ₀ = T² det F̄₁₁`,
`δ₁ = T mixedDet(F̄₁₁, effSecond F T E)` (the second-order quantity of
`BlockBoundary.frame_boundary`), `δ₂ = BlockThirdOrder.frameThird F T E` (the third-order quantity
of `BlockThirdOrder.frame_boundary_third`), `δ₃ = frameFourth F T E`. -/
@[tmio T, powerlib_foundation] theorem frame_detCoeff_low
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ) :
    detCoeff (effCoeff (frameCoeff F T E)) 0 =
      T ^ 2 * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det ∧
    detCoeff (effCoeff (frameCoeff F T E)) 1 =
      T * mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (BlockBoundary.effSecond F T E) ∧
    detCoeff (effCoeff (frameCoeff F T E)) 2 = BlockThirdOrder.frameThird F T E ∧
    detCoeff (effCoeff (frameCoeff F T E)) 3 = frameFourth F T E := by
  obtain ⟨d0, d1, d2, d3⟩ := detCoeff_low (effCoeff (frameCoeff F T E))
  obtain ⟨e1, e2, e3⟩ := frame_effCoeff_low F hT E
  have e0 := frame_effCoeff_zero F hT E
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d0, e0, Matrix.det_smul, Fintype.card_fin]
  · rw [d1, e0, e1, mixedDet_smul_left]
  · rw [d2, e0, e1, e2, mixedDet_smul_left, BlockThirdOrder.frameThird]
  · rw [d3, e0, e1, e2, e3, mixedDet_smul_left, frameFourth]

/-- **The first coefficients of the critical exponent of a frame**:
`κ₁ = mixedDet(F̄₁₁, N_eff)/tr F̄₁₁`; if that vanishes, `κ₂ = frameThird/(T tr F̄₁₁)`; if
`frameThird` also vanishes, `κ₃ = frameFourth/(T tr F̄₁₁)`. -/
@[tmio T, powerlib_foundation] theorem frameKappa_low
    (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace ≠ 0) :
    frameKappa F T E 1 = mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
      (BlockBoundary.effSecond F T E) / (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace ∧
    (mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (BlockBoundary.effSecond F T E) = 0 →
      frameKappa F T E 2 = BlockThirdOrder.frameThird F T E /
        (T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace)) ∧
    (mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ (BlockBoundary.effSecond F T E) = 0 →
      BlockThirdOrder.frameThird F T E = 0 →
      frameKappa F T E 3 = frameFourth F T E /
        (T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace)) := by
  have hτ : (effCoeff (frameCoeff F T E) 0).trace =
      T * (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace := by
    rw [frame_effCoeff_zero F hT E, Matrix.trace_smul, smul_eq_mul]
  have hτ0 : (effCoeff (frameCoeff F T E) 0).trace ≠ 0 := by rw [hτ]; exact mul_ne_zero hT htr
  obtain ⟨k1, k2, k3⟩ := kappaCoeff_low (fun k => (effCoeff (frameCoeff F T E) k).trace)
    (detCoeff (effCoeff (frameCoeff F T E))) hτ0
  obtain ⟨-, d1, d2, d3⟩ := frame_detCoeff_low F hT E
  refine ⟨?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · rw [frameKappa, k1, d1, hτ, mul_div_mul_left _ _ hT]
  · rw [frameKappa, k2 (by rw [d1, h1, mul_zero]), d2, hτ]
  · rw [frameKappa, k3 (by rw [d1, h1, mul_zero]) (by rw [d2, h2]), d3, hτ]

/-- **A frame monodromy at every order.** If, for `0 < ε ≤ 1`, the monodromy of a system is
`diag(−I, E) Φ_z(T)` (`Φ_z` the transition matrix of `ż = εF(t)z`, `‖F‖ ≤ M_F`, `T > 0`),
`ρ(E) < 1` and the mean critical block lies on the first-order boundary
(`det F̄₁₁ = 0 > tr F̄₁₁`), then the first nonvanishing coefficient `κₖ = frameKappa F T E k` of
the critical exponent decides for all small `ε > 0`: `κₖ < 0` every multiplier inside the unit
circle, `κₖ > 0` a multiplier outside (`CriticalBranch.branch_verdict` for the analytic family
`diag(−I, E) Φ_ε(T)`, `frame_family`). -/
@[tmio T, powerlib_foundation] theorem frame_all_orders
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T : ℝ} (hT : 0 < T) {MF : ℝ}
    (hM : ∀ t, ‖F t‖ ≤ MF) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0) {k : ℕ}
    (hk : ∀ j < k, frameKappa F T E j = 0) :
    (frameKappa F T E k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < frameKappa F T E k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map
        (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  obtain ⟨hΨ, hmtc, hΨ0⟩ := frame_family hM hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      frameCoeff F T E := funext hmtc
  have hdet' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).det = 0 := by
    rw [hφ, frame_effCoeff_zero F hT.ne' E, Matrix.det_smul, hdet, mul_zero]
  have htr' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).trace < 0 := by
    rw [hφ, frame_effCoeff_zero F hT.ne' E, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hT htr
  have hv := branch_verdict hΨ hΨ0 hρ hdet' htr' (k := k) (by rw [hφ]; exact hk)
  rw [hφ] at hv
  have hfr : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0 := fun ε h0 h1 => by
    rw [hmono ε h0 h1, diag_mul_blocks]
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · filter_upwards [hv.1 hneg, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    rw [hfr ε h0 h1.le]
    exact hε
  · filter_upwards [hv.2 hpos, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
    rw [hfr ε h0 h1.le]
    exact hε

/-- **A frame monodromy whose critical exponent is flat.** Under the hypotheses of
`frame_all_orders`, if every `frameKappa F T E k` vanishes, then for all small `ε > 0` the
multiplier `−1` is exact (`Φ(ε) v = −v` for a real `v ≠ 0`) and every multiplier has modulus
`≤ 1`. -/
@[tmio T, powerlib_foundation] theorem frame_flat
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T : ℝ} (hT : 0 < T) {MF : ℝ}
    (hM : ∀ t, ‖F t‖ ≤ MF) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0)
    (hflat : ∀ k, frameKappa F T E k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ v : Fin 2 ⊕ Y → ℝ, v ≠ 0 ∧ Periodic.monodromy (X ε) T 0 *ᵥ v = -v) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  obtain ⟨hΨ, hmtc, hΨ0⟩ := frame_family hM hT.le E
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      frameCoeff F T E := funext hmtc
  have hdet' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).det = 0 := by
    rw [hφ, frame_effCoeff_zero F hT.ne' E, Matrix.det_smul, hdet, mul_zero]
  have htr' : (effCoeff (mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).trace < 0 := by
    rw [hφ, frame_effCoeff_zero F hT.ne' E, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hT htr
  have hv := branch_flat hΨ hΨ0 hρ hdet' htr' (by rw [hφ]; exact hflat)
  filter_upwards [hv, BlockAveraging.eventually_lt_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
  rw [hmono ε h0 h1.le, ← diag_mul_blocks]
  exact hε

end Frame

/-! ## The block cores of `BlockAveraging` -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
/-- The core `BlockAveraging.fullB s d ω A_s A₁ B ε` is `2π/ω`-periodic in time. -/
@[tmio T, powerlib_foundation] theorem fullB_periodic (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    Function.Periodic (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) := by
  intro t
  have h : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
  have hm : BlockAveraging.modN A ω (t + 2 * Real.pi / ω) = BlockAveraging.modN A ω t := by
    unfold BlockAveraging.modN
    rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp only [BlockAveraging.fullB, BlockAveraging.fullN, hm]

/-- **The `n`-state core at every order.** For `BlockAveraging.fullB s d ω A_s A₁ B ε` on the
first-order boundary `(s − a)² + (d − b)² = |g/2|²`, `s − a > 0` (`a + jb` the first-order shift
of `B`, `g` the pump), with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), let `κₖ` be the first nonvanishing
coefficient of the critical exponent, `κₖ = frameKappa F_z T e^{TA_s} k` for the standard form
`F_z = BlockAveraging.FzcB`. For all small `ε > 0`: `κₖ < 0` puts every Floquet multiplier inside
the unit circle, `κₖ > 0` gives Floquet instability. (`κ₁ = mixedDet(M, N_eff)/tr M`, `κ₂`,
`κ₃`: `frameKappa_low`; `BlockThirdOrder.averagingB_boundary_third` is the order `k = 2`.) -/
@[tmio T, powerlib_foundation] theorem core_all_orders {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (hs : 0 < s - BlockAveraging.shiftRe B)
    (hb : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {k : ℕ} (hk : ∀ j < k, frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) j = 0) :
    (frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.fullB s d ω As A B ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  have hF11 := BlockAveraging.average_toBlocks₁₁_B s d hω As A B
  have hdet : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb]; ring
  have htr : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  rw [← hF11] at hdet htr
  exact frame_all_orders hT hM hρ
    (fun ε _ _ => BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε) hdet htr hk

/-- **The flat core.** Under the hypotheses of `core_all_orders`, if every coefficient
`frameKappa F_z T e^{TA_s} k` vanishes, then for all small `ε > 0` the core has a real Floquet
solution with multiplier exactly `−1`: `x(nT) = (−1)ⁿ x(0)`, `x(0) = v ≠ 0` (bounded, not
decaying), and no multiplier of modulus `> 1` — neither Schur stable nor Floquet unstable. -/
@[tmio T, powerlib_foundation] theorem core_flat {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (hs : 0 < s - BlockAveraging.shiftRe B)
    (hb : (s - BlockAveraging.shiftRe B) ^ 2 + (d - BlockAveraging.shiftIm B) ^ 2 =
      ‖Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hflat : ∀ k, frameKappa (BlockAveraging.FzcB s d ω (2 * Real.pi / ω) As A B)
      (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω)) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ v : Fin 2 ⊕ Y → ℝ, v ≠ 0 ∧ ∀ n : ℕ,
        Periodic.transition (BlockAveraging.fullB s d ω As A B ε) (n * (2 * Real.pi / ω)) 0 *ᵥ v =
          (-1 : ℝ) ^ n • v) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1 := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  have hF11 := BlockAveraging.average_toBlocks₁₁_B s d hω As A B
  have hdet : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb]; ring
  have htr : (slowFlowMatrix (s - BlockAveraging.shiftRe B) (d - BlockAveraging.shiftIm B)
      (Element.pump A.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  rw [← hF11] at hdet htr
  have h := frame_flat hT hM hρ
    (fun ε _ _ => BlockThirdOrder.monodromy_fullB_frame s d hω As A B ε) hdet htr hflat
  filter_upwards [h] with ε hε
  obtain ⟨⟨v, hv, hMv⟩, -, hle⟩ := hε
  refine ⟨⟨v, hv, fun n => ?_⟩, hle⟩
  have hc := BlockAveraging.continuous_fullB s d ω As A B ε
  have hP := fullB_periodic s d hω As A B ε
  obtain ⟨Mb, hMb⟩ := Periodic.exists_bound_of_periodic hc hP hT
  have hpow := Periodic.transition_add_nat_mul_period hc hMb hT.le hP 0 n
  rw [zero_add] at hpow
  rw [hpow]
  have key : ∀ m : ℕ, Periodic.monodromy (BlockAveraging.fullB s d ω As A B ε)
      (2 * Real.pi / ω) 0 ^ m *ᵥ v = (-1 : ℝ) ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_neg, ih, pow_succ, mul_comm,
        ← smul_smul, neg_one_smul]
  exact key n

end Core

end powerlib.ParametricResonance.BlockAllOrders
