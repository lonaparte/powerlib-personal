import theorem.ParametricResonance.GradedHarmonic
import theorem.ParametricResonance.AllOrdersIdentification
import theorem.ParametricResonance.ForcedOrbitAllOrders

/-! # `Δ₃` in harmonic closed form when the first-order data couple the stable block

`SeriesAllOrders.physSeries_kappa_low` identifies the second coefficient of the critical exponent
of a forced orbit with `Δ₃ = RemainderThird.physThird P Q A_s ω A₀' A₁ R₂ R₃` (`κ₂ = −Δ₃/(2σT)`),
a function of the Picard terms of the frame standard form and of `e^{TA_s}`.
`TwoStateThird.physThird_decoupled` writes `Δ₃` in closed form when the first-order data do
not couple the stable block to the critical pair. This file removes that restriction: for
remainders `R₂`, `R₃` that are trigonometric polynomials in `ωt` (`|h| ≤ L` harmonics), the graded
harmonic recursion of `theorem/ParametricResonance/GradedHarmonic.lean` (`physCoupledN` with the
two grades `ser2 R̂₂ R̂₃`; grade 0 the first-order data `A₀'`, `A₁`, grades 1 and 2 the
remainders) gives

* `tr F̄₁₁ = 2 Re a₁`, `det F̄₁₁ = |a₁|² − |b₁|²` (`F̄₁₁` the mean critical block of the frame
  standard form; the first-order boundary is `harmG 0 = 0`);
* on `harmG 0 = harmG 1 = 0` and `Re a₁ ≠ 0`:
  `Δ₃ = T² harmG 2 = T²(det G₂ + mixedDet(G₁, G₃))`, `G_k = realify2 (a_k, b_k)`
  (`coupled_third_order`; `harmG` at every order as determinants:
  `CoupledAllOrders.harmG_pairs`).

`e^{TA_s}` does not enter: the stable block enters only through the resolvents
`(jmν − A_s)⁻¹` of the recursion, for every coupling of the stable block at first order.

The proof compares the frame family of `physSeries` (analytic,
`SeriesAllOrders.series_frame_family`) with the real subbundle of order `3` of the graded
recursion (`GData.subXG_monodromy`) through
`FourthOrderIdentification.coefficients_of_subspace`, and uses
`AllOrdersIdentification.detCoeff_hS_of_analytic` for the harmonic exponent.

Scope.
* Generic: real modal coordinates `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`,
  `T = 2π/ω`, `ω > 0`; first-order data `A₀'`, `A₁` arbitrary (in particular coupling the stable
  block to the pair); continuous remainders `R₂`, `R₃` given by finitely many harmonics
  `R_k(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{k,h}` (`L ≥ 1`).
* Only `Δ₃` (order three, residual `O(ε⁴)`) is identified here; every order `k ≤ N` for `N`
  remainder grades with finitely many harmonics: `CoupledAllOrders.coupled_kappa`,
  `CoupledAllOrders.physical_coupled_all_orders` (also for infinitely many grades `ε² ∑ₙ εⁿ Rₙ`);
  infinitely many harmonics as limits of truncations: `CoupledAllOrders.coupled_kappa_limit`,
  `CoupledAllOrders.coupled_kappa_continuous`, `CoupledAllOrders.physical_coupled_limit`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/TwoStateThirdOrder.lean` (Scope: first-order
data that couple the stable block to the pair), the wave-14 question of this library;
`SeriesAllOrders.physical_series_frame`, `SeriesAllOrders.physSeries_regular`,
`SeriesAllOrders.series_frame_family`, `SeriesAllOrders.seriesKappa_low`,
`CriticalBranch.kappaCoeff_low`, `FourthOrderIdentification.coefficients_of_subspace`,
`AllOrdersIdentification.detCoeff_hS_of_analytic`, `AllOrdersIdentification.mtc_polyM`,
`GradedHarmonic.GData.subXG_monodromy`, `GradedHarmonic.GData.subXG_zero`,
`BlockThirdOrderClosedForm.fullB_modal`, `BlockThirdOrderClosedForm.resolvent_of_spectralRadius`.

Results.
* `grade0`, `coupledDataN`, `modK_coupled_zero`, `eh_coupled`, `modal_coupledN` — the graded
  data of a block core with `N` remainder grades.
* `ser2`, `tsum_ser2`, `norm_le_of_trig`, `modalConj`, `physCoupledN`, `harmG` — physical data.
* `coupled_third_order` — `Δ₃` in harmonic closed form.

Corrections.
None: an extension (`TwoStateThird.physThird_decoupled` without the decoupling hypotheses).

Family and connection conclusions.
None: static evidence on linear periodic systems and periodically forced ODEs (Floquet
multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledThirdOrder

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open Boundary (mixedDet)
open CriticalBranch
open BlockThirdOrderClosedForm (HData coreData realify2 modU modV)
open BlockAllOrdersHarmonic (hR hS QS ypolyS_smul hS_eq_mul QS_zero)
open GradedHarmonic
open SeriesAllOrders
open BlockAveraging (fullN Fzc physJ expS)
open RemainderThird (physThird frameThirdR)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## The graded data of a block core with remainders -/

/-- The grade-0 coefficients of a block core: `C` at `h = 0`, `A₊` at `h = 1`, `A₋` at
`h = −1`. -/
def grade0 (D : HData Y) (h : ℤ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  (if h = 0 then D.C else 0) + (if h = 1 then D.Ap else 0) + (if h = -1 then D.Am else 0)

/-- **The graded data of `fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε`**: grade 0 the core
`coreData ω A_s A₁ B`, grade `n + 1` the modal harmonics `K n` of `Sₙ`. -/
def coupledDataN (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (L : ℕ)
    (K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : GData Y :=
  ⟨ω / 2, As, L, fun g h => if g = 0 then grade0 (coreData ω As A B) h else K (g - 1) h⟩

/-- The harmonics of the graded data are `e^{jhωt}`. -/
@[tmio T, powerlib_foundation] theorem eh_coupled (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (L : ℕ)
    (K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (h : ℤ) (t : ℝ) :
    (coupledDataN ω As A B L K).base.eh (2 * h) t =
      Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) := by
  simp only [HData.eh, GData.base, coupledDataN]
  congr 1
  push_cast
  ring

/-- Grade 0 of the graded data is the modulation of the core. -/
@[tmio T, powerlib_foundation] theorem modK_coupled_zero (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {L : ℕ}
    (hL : 1 ≤ L) (K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (t : ℝ) :
    (coupledDataN ω As A B L K).modK 0 t = (coreData ω As A B).modC t := by
  have h0 : (0 : ℤ) ∈ hR L := by simp [hR]
  have h1 : (1 : ℤ) ∈ hR L := by simp [hR]; omega
  have h2 : (-1 : ℤ) ∈ hR L := by simp [hR]; omega
  have e : ∀ h, (coupledDataN ω As A B L K).K 0 h = grade0 (coreData ω As A B) h :=
    fun h => rfl
  have hLL : (coupledDataN ω As A B L K).L = L := rfl
  simp only [GData.modK, e, grade0, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', hLL, h0, h1, h2, ite_true, HData.modC]
  have b : ∀ m : ℤ, (coupledDataN ω As A B L K).base.eh m t = (coreData ω As A B).eh m t :=
    fun m => rfl
  simp only [b]
  simp [HData.eh]

/-- **The modal form of a block core with `N` remainder grades**: if
`modU Sₙ(t) modV = ∑_{|h| ≤ L} e^{jhωt} K n h` for `n < N`, then
`modU fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε modV` is the graded system matrix of order `N + 1`
of `coupledDataN` (`N = 2`: the remainder `S₂ + εS₃` of `coupled_third_order`). -/
@[tmio T, powerlib_foundation] theorem modal_coupledN (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {L : ℕ}
    (hL : 1 ≤ L) {K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ}
    {S : ℕ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (N : ℕ)
    (hS : ∀ n < N, ∀ t, modU * (S n t).map (algebraMap ℝ ℂ) * modV =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • K n h) (ε t : ℝ) :
    modU * (fullN 0 0 ω As A B (fun ε t => ∑ n ∈ range N, ε ^ n • S n t) ε t).map
        (algebraMap ℝ ℂ) * modV = (coupledDataN ω As A B L K).modM (N + 1) ε t := by
  set G := coupledDataN ω As A B L K with hG
  have hsplit : (fullN 0 0 ω As A B (fun ε t => ∑ n ∈ range N, ε ^ n • S n t) ε t).map
      (algebraMap ℝ ℂ) = (fullN 0 0 ω As A B 0 ε t).map (algebraMap ℝ ℂ) +
        ∑ n ∈ range N, (ε : ℂ) ^ (n + 2) • (S n t).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [fullN, Pi.zero_apply, smul_zero, add_zero, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.coe_algebraMap, Matrix.sum_apply,
      Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have hk : ∀ n < N, ∀ t, G.modK (n + 1) t = modU * (S n t).map (algebraMap ℝ ℂ) * modV :=
      fun n hn t => by
    rw [hS n hn, GData.modK]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hG, eh_coupled]
    rfl
  have h0 : G.modK 0 t = (coreData ω As A B).modC t := modK_coupled_zero ω As A B hL K t
  have hΛ : G.base.Λ = (coreData ω As A B).Λ := rfl
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, BlockThirdOrderClosedForm.fullB_modal,
    GData.modM, Finset.sum_range_succ', h0, hΛ, Matrix.mul_sum, Matrix.sum_mul]
  have e2 : ∑ n ∈ range N, modU * ((ε : ℂ) ^ (n + 2) • (S n t).map (algebraMap ℝ ℂ)) * modV =
      ∑ n ∈ range N, (ε : ℂ) ^ (n + 1 + 1) • G.modK (n + 1) t :=
    Finset.sum_congr rfl fun n hn => by
      rw [hk n (Finset.mem_range.mp hn) t, Matrix.mul_smul, Matrix.smul_mul]
  rw [e2, zero_add, pow_one]
  abel

/-! ## Physical data -/

/-- The two-term series `a, b, 0, 0, …` (e.g. the remainders `R₂, R₃` as coefficients of
`ε², ε³, …`, or their harmonics). -/
def ser2 {α : Type*} [Zero α] (a b : α) (n : ℕ) : α :=
  if n = 0 then a else if n = 1 then b else 0

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem tsum_ser2 (R₂ R₃ : ℝ → Matrix X X ℝ) (ε t : ℝ) :
    ∑' n, ε ^ n • ser2 R₂ R₃ n t = R₂ t + ε • R₃ t := by
  rw [tsum_eq_sum (s := range 2) (fun n hn => by
    have : 1 < n := by simpa using hn
    simp [ser2, show n ≠ 0 by omega, show n ≠ 1 by omega])]
  simp [Finset.sum_range_succ, ser2]

/-- A real matrix function with finitely many harmonics is bounded by the sum of their norms. -/
@[tmio T, powerlib_foundation] theorem norm_le_of_trig {ω : ℝ} {L : ℕ}
    {M : ℝ → Matrix X X ℝ} {Mh : ℤ → Matrix X X ℂ}
    (hM : ∀ t, (M t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Mh h) (t : ℝ) :
    ‖M t‖ ≤ ∑ h ∈ hR L, ‖Mh h‖ := by
  rw [← LTI.norm_map_algebraMap, hM]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_smul, Complex.norm_exp]
  simp

/-- The modal form `modU (Q M P) modV` of a physical harmonic amplitude `M` (`P`, `Q` real modal
matrices, `Q P = 1`). -/
abbrev modalConj (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (M : Matrix X X ℂ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  modU * (Q.map (algebraMap ℝ ℂ) * M * P.map (algebraMap ℝ ℂ)) * modV

/-- **The graded data of a forced orbit with `N` remainder grades**: `coupledDataN` of the modal
core `(Q A₁ P, Q A₀' P)` and of the modal harmonics `modU Q R̂_{n,h} P modV` of the
remainders `Rₙ` (two grades `R₂`, `R₃`: `Rh = ser2 R̂₂ R̂₃`). -/
def physCoupledN (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (ω : ℝ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (L : ℕ) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    GData Y :=
  coupledDataN ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) L
    (fun n h => modalConj P Q (Rh n h))

/-- The harmonic decisive quantities of graded data: the `εᵏ` coefficient of
`det(∑ εʲ G_{j+1})`, `G_j = realify2 (a_j, b_j)`. -/
def harmG (G : GData Y) (k : ℕ) : ℝ :=
  detCoeff (fun j => realify2 (G.aG (j + 1)) (G.bG (j + 1))) k

/-! ## `Δ₃` in harmonic closed form -/

/-- **`Δ₃` with a coupled stable block, in harmonic closed form.** Let the variational matrix be
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε²R₂(t) + ε³R₃(t)` with real modal coordinates
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, and continuous
remainders with finitely many harmonics `R_k(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{k,h}` (`L ≥ 1`). With
the graded recursion `G = physCoupledN P Q A_s ω A₀' A₁ L (ser2 R̂₂ R̂₃)` (`a_k = G.aG k`,
`b_k = G.bG k`) and `F̄₁₁` the mean critical block of the frame standard form:
* `tr F̄₁₁ = 2 Re a₁` and `det F̄₁₁ = harmG G 0 = |a₁|² − |b₁|²`;
* if `harmG G 0 = 0` (the first-order boundary), `harmG G 1 = 0` and `Re a₁ ≠ 0`, then
  `Δ₃ = physThird P Q A_s ω A₀' A₁ R₂ R₃ = T² harmG G 2 = T²(det G₂ + mixedDet(G₁, G₃))`
  (`CoupledAllOrders.harmG_pairs` at `m = 1`, with `BlockThirdOrderClosedForm.det_realify2`),
  for every first-order coupling of the stable block to the pair. -/
@[tmio T, powerlib_foundation] theorem coupled_third_order {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L : ℕ}
    (hL : 1 ≤ L) {R₂ R₃ : ℝ → Matrix X X ℝ} (hR₂c : Continuous R₂) (hR₃c : Continuous R₃)
    {R₂h R₃h : ℤ → Matrix X X ℂ}
    (hR₂ : ∀ t, (R₂ t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • R₂h h)
    (hR₃ : ∀ t, (R₃ t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • R₃h h) :
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi / ω, Fzc 0 0 ω (2 * Real.pi / ω) As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) t).toBlocks₁₁.trace =
      2 * ((physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)).aG 1).re ∧
    ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi / ω, Fzc 0 0 ω (2 * Real.pi / ω) As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) t).toBlocks₁₁.det =
      harmG (physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)) 0 ∧
    (harmG (physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)) 0 = 0 →
      harmG (physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)) 1 = 0 →
      ((physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)).aG 1).re ≠ 0 →
      physThird P Q As ω A0' A1 R₂ R₃ =
        (2 * Real.pi / ω) ^ 2 * harmG (physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h)) 2) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set G := physCoupledN P Q As ω A0' A1 L (ser2 R₂h R₃h) with hGdef
  set R := ser2 R₂ R₃ with hRdef
  set E := expS As (2 * Real.pi / ω) with hE
  set F := physSeries P Q As ω A0' A1 R with hFdef
  -- the remainders
  have hRc : ∀ n, Continuous (R n) := by
    intro n
    rcases n with _ | _ | n
    · simpa [hRdef, ser2] using hR₂c
    · simpa [hRdef, ser2] using hR₃c
    · simp only [hRdef, ser2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      split_ifs <;> first | omega | exact continuous_const
  set CR := ∑ h ∈ hR L, ‖R₂h h‖ + ∑ h ∈ hR L, ‖R₃h h‖ with hCR
  have hC2 : 0 ≤ ∑ h ∈ hR L, ‖R₂h h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC3 : 0 ≤ ∑ h ∈ hR L, ‖R₃h h‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRb : ∀ n t, ‖R n t‖ ≤ CR * 1 ^ n := by
    intro n t
    rw [one_pow, mul_one]
    rcases n with _ | _ | n
    · have := norm_le_of_trig hR₂ t
      have e : ser2 R₂ R₃ 0 = R₂ := by simp [ser2]
      rw [hRdef, e]
      linarith
    · have := norm_le_of_trig hR₃ t
      have e : ser2 R₂ R₃ (0 + 1) = R₃ := by simp [ser2]
      rw [hRdef, e]
      linarith
    · have : ser2 R₂ R₃ (n + 2) = 0 := by simp [ser2]
      rw [hRdef, this, Pi.zero_apply, norm_zero]
      linarith
  obtain ⟨hFc, C', hC', hFb⟩ := physSeries_regular hω P Q As A0' A1 hRc zero_le_one hRb
  obtain ⟨hΨ, hmtc, hΨ0⟩ := series_frame_family hFc hC' (by positivity) hFb hT.le E
  -- the modal system
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  set B := Q * A0' * P with hB
  set 𝒜 : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun ε =>
    fullN 0 0 ω As Am B (fun ε t => Q * R₂ t * P + ε • (Q * R₃ t * P)) ε with h𝒜def
  have hRm : ∀ ε t : ℝ, Q * (∑' n, ε ^ n • R n t) * P = Q * R₂ t * P + ε • (Q * R₃ t * P) :=
      fun ε t => by
    simp only [hRdef, tsum_ser2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hΦ : ∀ ε, 0 < ε → ε < 1 → fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0 =
        Periodic.monodromy (𝒜 ε) (2 * Real.pi / ω) 0 := by
    intro ε h0 h1
    have hε : |ε| * 1 < 1 := by rw [abs_of_pos h0, mul_one]; exact h1
    have hf := physical_series_frame hω hPQ hQP As hA0 A0' A1 hRc zero_le_one hRb hε
    rw [BlockAveraging.fromBlocks_neg_one_mul, ← hf]
    have hRmc : Continuous fun t => Q * R₂ t * P + ε • (Q * R₃ t * P) :=
      ((continuous_const.matrix_mul hR₂c).matrix_mul continuous_const).add
        (((continuous_const.matrix_mul hR₃c).matrix_mul continuous_const).const_smul ε)
    have hfun : physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε =
        fun t => P * 𝒜 ε t * Q := funext fun t => by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 _ ε t]
      simp only [h𝒜def, fullN, hRm ε t, hAm, hB]
    simp only [Periodic.monodromy, zero_add]
    rw [hfun, BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ _ _
      hRmc) hPQ hQP hT.le]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP,
      Matrix.mul_one]
  have hSk : ∀ (Rk : ℝ → Matrix X X ℝ) (Rkh : ℤ → Matrix X X ℂ), (∀ t, (Rk t).map
      (algebraMap ℝ ℂ) = ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rkh h) →
      ∀ t, modU * (Q * Rk t * P).map (algebraMap ℝ ℂ) * modV = ∑ h ∈ hR L,
        Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) •
          (modalConj P Q (Rkh h)) := by
    intro Rk Rkh hRk t
    rw [Matrix.map_mul, Matrix.map_mul, hRk, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hS2 : ∀ n < 2, ∀ t, modU * (Q * ser2 R₂ R₃ n t * P).map (algebraMap ℝ ℂ) * modV =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) •
        (modalConj P Q (ser2 R₂h R₃h n h)) := by
    intro n hn t
    rcases n with _ | _ | n
    · exact hSk R₂ R₂h hR₂ t
    · exact hSk R₃ R₃h hR₃ t
    · omega
  have hrem : (fun ε t => ∑ n ∈ range 2, ε ^ n • (Q * ser2 R₂ R₃ n t * P)) =
      fun (ε : ℝ) t => Q * R₂ t * P + ε • (Q * R₃ t * P) := by
    funext ε t
    simp [Finset.sum_range_succ, ser2]
  have h𝒜 : ∀ ε t, modU * (𝒜 ε t).map (algebraMap ℝ ℂ) * modV = G.modM 3 ε t :=
    fun ε t => by
      have h := modal_coupledN ω As Am B hL 2 hS2 ε t
      rw [hrem] at h
      exact h
  -- the subbundle of order `3`
  have hν : G.ν ≠ 0 := by
    show ω / 2 ≠ 0
    positivity
  have hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det :=
    fun m hm => BlockThirdOrderClosedForm.resolvent_of_spectralRadius hω hρ m hm
  have hνT : G.ν * (2 * Real.pi / ω) = Real.pi := by
    show ω / 2 * (2 * Real.pi / ω) = Real.pi
    field_simp
  obtain ⟨Cm, -, hsub⟩ := GData.subXG_monodromy hν hres hT hνT 3 h𝒜
  obtain ⟨cX, -, hX0⟩ := G.subXG_zero 3
  have hg : ∀ i j, AnalyticAt ℝ (fun ε => G.gG 3 ε i j) 0 :=
    AllOrdersIdentification.analytic_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) 3
  have hHa : ∀ i j, AnalyticAt ℝ
      (fun ε => hS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε i j) 0 :=
    AllOrdersIdentification.analytic_poly hg 3 _ _
  have hinv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖fromBlocks (-1) 0 0 E *
          Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0 *
          G.subXG 3 ε 0 +
        G.subXG 3 ε 0 * (1 + ε • hS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε)‖ ≤
        Cm * ε ^ (3 + 1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hΦ ε h0 h1, ← ypolyS_smul, ← G.subGG_eq]
    exact hsub ε h0 h1.le
  have hX : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖G.subXG 3 ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ cX * ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    exact hX0 ε hε.1.le hε.2.le
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0) =
        seriesFrameCoeff F (2 * Real.pi / ω) E := funext hmtc
  have hcmp : ∀ k < 3, (effCoeff (seriesFrameCoeff F (2 * Real.pi / ω) E) k).trace =
        (mtc (fun ε => hS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε) k).trace ∧
      detCoeff (effCoeff (seriesFrameCoeff F (2 * Real.pi / ω) E)) k =
        detCoeff (mtc (fun ε => hS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε)) k := by
    intro k hk
    have h := FourthOrderIdentification.coefficients_of_subspace hΨ hΨ0 hρ hHa hX hinv hk
    rwa [hφ] at h
  set φ := seriesFrameCoeff F (2 * Real.pi / ω) E with hφdef
  -- the harmonic exponent
  set q : ℕ → ℝ := fun j => tc (fun ε => (QS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε).det) j
    with hq
  have hmg : ∀ j, mtc (G.gG 3) j =
      if j < 3 then realify2 (G.aG (j + 1)) (G.bG (j + 1)) else 0 := fun j =>
    AllOrdersIdentification.mtc_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) 3 j
  have hdet : ∀ k < 3, detCoeff (effCoeff φ) k =
      (2 * Real.pi / ω) ^ 2 * ∑ i ∈ range (k + 1), harmG G i * q (k - i) := by
    intro k hk
    rw [(hcmp k hk).2, AllOrdersIdentification.detCoeff_hS_of_analytic hg]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    congr 1
    refine AllOrdersIdentification.detCoeff_congr fun j hj => ?_
    rw [hmg j]
    simp only [show j < 3 by omega, ite_true]
  have hq0 : q 0 = 1 := by
    simp only [hq, tc_zero]
    rw [QS_zero (by norm_num), Matrix.det_one]
  have hg0 : G.gG 3 0 = realify2 (G.aG 1) (G.bG 1) := by
    have := hmg 0
    rw [mtc_zero] at this
    simpa using this
  have hmH0 : mtc (fun ε => hS 3 (2 * Real.pi / ω) (G.gG 3 ε) ε) 0 =
      (2 * Real.pi / ω) • realify2 (G.aG 1) (G.bG 1) := by
    rw [mtc_zero, hS_eq_mul, QS_zero (by norm_num), Matrix.mul_one, hg0]
  have htr0 : (effCoeff φ 0).trace = 2 * Real.pi / ω * (2 * (G.aG 1).re) := by
    rw [(hcmp 0 (by norm_num)).1, hmH0, Matrix.trace_smul, smul_eq_mul,
      BlockThirdOrderClosedForm.trace_realify2]
  -- the frame side at order zero
  set Fb := ((2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi / ω, F 0 t) with hFb
  have hf0 : effCoeff φ 0 = (2 * Real.pi / ω) • Fb.toBlocks₁₁ := by
    have h00 : (φ 0).toBlocks₂₁ = 0 := by
      rw [hφdef, seriesFrameCoeff, seriesCoeff_zero, Matrix.mul_one]; simp
    have e1 : seriesCoeff F 1 (2 * Real.pi / ω) = (2 * Real.pi / ω) • Fb := by
      rw [seriesCoeff_succ, Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.sub_zero, seriesCoeff_zero, Matrix.mul_one]
      rw [hFb, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    rw [effCoeff_zero _ h00, hφdef, seriesFrameCoeff, BlockAveraging.fromBlocks_neg_one_mul, e1]
    simp only [Matrix.toBlocks_fromBlocks₁₁, neg_neg]
    ext i j; rfl
  have hFb0 : Fb = (2 * Real.pi / ω)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi / ω, Fzc 0 0 ω
      (2 * Real.pi / ω) As Am B t := rfl
  have hT2 : (2 * Real.pi / ω) ^ 2 ≠ 0 := pow_ne_zero 2 hT.ne'
  have htrF : Fb.toBlocks₁₁.trace = 2 * (G.aG 1).re := by
    have h := htr0
    rw [hf0, Matrix.trace_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hT.ne' h
  have hdetF : Fb.toBlocks₁₁.det = harmG G 0 := by
    have h := hdet 0 (by norm_num)
    rw [(detCoeff_low (effCoeff φ)).1, hf0, Matrix.det_smul, Fintype.card_fin] at h
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self, hq0, mul_one] at h
    exact mul_left_cancel₀ hT2 h
  refine ⟨by rw [← hFb0, htrF], by rw [← hFb0, hdetF], fun h0 h1 ha => ?_⟩
  -- the third order
  have htr : Fb.toBlocks₁₁.trace ≠ 0 := by
    rw [htrF]; exact mul_ne_zero two_ne_zero ha
  have hτ0 : (effCoeff φ 0).trace ≠ 0 := by
    rw [htr0]; exact mul_ne_zero hT.ne' (mul_ne_zero two_ne_zero ha)
  obtain ⟨-, k1, k2⟩ := seriesKappa_low hFc hT.ne' E htr
  obtain ⟨kk1, kk2, -⟩ := kappaCoeff_low (fun k => (effCoeff φ k).trace)
    (detCoeff (effCoeff φ)) hτ0
  have hδ1 : detCoeff (effCoeff φ) 1 = 0 := by
    rw [hdet 1 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1]
  have hδ2 : detCoeff (effCoeff φ) 2 = (2 * Real.pi / ω) ^ 2 * harmG G 2 := by
    rw [hdet 2 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, hq0]
  have hκ1 : seriesKappa F (2 * Real.pi / ω) E 1 = 0 := by
    show kappaCoeff (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) 1 = 0
    rw [kk1, hδ1, zero_div]
  have hmix := k1
  rw [hκ1] at hmix
  have hmix0 := (div_eq_zero_iff.mp hmix.symm).resolve_right htr
  have hκ2 := k2 hmix0
  have hκ2' : seriesKappa F (2 * Real.pi / ω) E 2 =
      (2 * Real.pi / ω) ^ 2 * harmG G 2 / (effCoeff φ 0).trace := by
    show kappaCoeff (fun k => (effCoeff φ k).trace) (detCoeff (effCoeff φ)) 2 = _
    rw [kk2 hδ1, hδ2]
  rw [hκ2', hf0, Matrix.trace_smul, smul_eq_mul] at hκ2
  have hfr : frameThirdR (F 0) (F 1) (F 2) (2 * Real.pi / ω) E =
      physThird P Q As ω A0' A1 R₂ R₃ := rfl
  rw [hfr] at hκ2
  have hden : 2 * Real.pi / ω * Fb.toBlocks₁₁.trace ≠ 0 := mul_ne_zero hT.ne' htr
  rw [div_eq_div_iff hden hden] at hκ2
  exact (mul_right_cancel₀ hden hκ2).symm


end powerlib.ParametricResonance.CoupledThirdOrder
