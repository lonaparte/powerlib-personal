import theorem.ParametricResonance.CoupledThirdOrder

/-! # A coupled stable block at every order: the critical exponent in harmonic closed form

`CoupledThirdOrder.coupled_third_order` identifies `Δ₃` (order three) of a forced orbit whose
first-order data couple the stable block to the critical pair, for two remainder grades
`R₂`, `R₃` with finitely many harmonics. This file identifies every order: for `N` remainder
grades `ε² ∑_{n<N} εⁿ Rₙ(t)`, each a trigonometric polynomial in `ωt` (`|h| ≤ L`), the graded
harmonic recursion of `theorem/ParametricResonance/GradedHarmonic.lean` with grades
`0, 1, …, N` (`coupledDataN`, `physCoupledN`) gives the critical exponent up to order `N`.

* `coupledDataN`, `modal_coupledN`: the graded data of `fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε`,
  whose modal form is the graded system matrix of order `N + 1` (the `N`-grade version of
  `CoupledThirdOrder.coupledData`, `CoupledThirdOrder.modal_coupled`).
* `physCoupledN`: the graded data of a forced orbit (modal harmonics `modU Q R̂_{n,h} P modV`).
* `coupled_kappa`: for `1 ≤ k ≤ N`, `Re a₁ ≠ 0` and `harmG G i = 0` (`i < k`), the Taylor
  coefficients `κⱼ` of the critical exponent (`SeriesAllOrders.seriesKappa` of
  `SeriesAllOrders.physSeries`) vanish for `j < k` and `κₖ = T harmG G k/(2 Re a₁)` — the
  higher-order version of `SeriesAllOrders.seriesKappa_low` / `CriticalBranch.kappaCoeff_low`
  in harmonic form, through `CriticalBranch.kappaCoeff_vanish_iff` and
  `CriticalBranch.kappaCoeff_eq_of_vanish`.
* `physical_coupled_all_orders`: on the first-order boundary with `Re a₁ < 0`, the sign of the
  first nonvanishing `harmG G k` (`k ≤ N`) decides: positive puts every Floquet multiplier
  inside the unit circle, negative gives Floquet instability, for all small `ε > 0`.

`e^{TA_s}` does not enter: the stable block enters only through the resolvents
`(jmν − A_s)⁻¹` of the recursion. The proof is that of `CoupledThirdOrder.coupled_third_order`
at order `N + 1`: the frame family of `physSeries` (`SeriesAllOrders.series_frame_family`)
against the real subbundle of order `N + 1` (`GradedHarmonic.GData.subXG_monodromy`) through
`FourthOrderIdentification.coefficients_of_subspace`, with
`AllOrdersIdentification.detCoeff_hS_of_analytic` for the harmonic exponent.

Scope.
* Generic: real modal coordinates `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`,
  `T = 2π/ω`, `ω > 0`; first-order data `A₀'`, `A₁` arbitrary; finitely many remainder grades
  `Rₙ` (`Rₙ = 0` for `n ≥ N`), continuous, each with finitely many harmonics
  `Rₙ(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{n,h}` (`L ≥ 1`); orders `1 ≤ k ≤ N`.
* Not covered: remainders with infinitely many harmonics or infinitely many grades (general
  continuous `T`-periodic or analytic remainders): their identification needs a truncation of
  the Fourier and of the `ε` series with a uniform remainder estimate, which is not done.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/CoupledThirdOrder.lean` (Scope: "Only `Δ₃`
… higher orders need the truncation of an infinite remainder series"), the wave-14 question of
this library; `CoupledThirdOrder.coupled_third_order`, `CoupledThirdOrder.modal_coupled`,
`SeriesAllOrders.physical_series_frame`, `SeriesAllOrders.physSeries_regular`,
`SeriesAllOrders.series_frame_family`, `SeriesAllOrders.physical_series_all_orders`,
`CriticalBranch.kappaCoeff_vanish_iff`, `CriticalBranch.kappaCoeff_eq_of_vanish`,
`FourthOrderIdentification.coefficients_of_subspace`,
`AllOrdersIdentification.detCoeff_hS_of_analytic`, `AllOrdersIdentification.mtc_polyM`,
`GradedHarmonic.GData.subXG_monodromy`, `GradedHarmonic.GData.subXG_zero`.

Results.
* `coupledDataN`, `modal_coupledN`, `physCoupledN` — the graded data with `N` remainder grades.
* `coupled_kappa` — the critical exponent at every order `k ≤ N` in harmonic closed form.
* `physical_coupled_all_orders` — the verdict at every order `k ≤ N`.

Corrections.
None: an extension (`CoupledThirdOrder.coupled_third_order` beyond order three).

Family and connection conclusions.
None: static evidence on linear periodic systems and periodically forced ODEs (Floquet
multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledAllOrders

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open CriticalBranch
open BlockThirdOrderClosedForm (HData coreData realify2 modU modV)
open BlockAllOrdersHarmonic (hR hS QS ypolyS_smul hS_eq_mul QS_zero)
open GradedHarmonic
open SeriesAllOrders
open BlockAveraging (fullN Fzc physJ expS physLeft physRight)
open CoupledThirdOrder (grade0 coupledData eh_coupled modK_coupled_zero norm_le_of_trig harmG)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## Graded data with `N` remainder grades -/

/-- **The graded data of `fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε`**: grade 0 the core
`coreData ω A_s A₁ B`, grade `n + 1` the modal harmonics `K n` of `Sₙ`. -/
def coupledDataN (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (L : ℕ)
    (K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) : GData Y :=
  ⟨ω / 2, As, L, fun g h => if g = 0 then grade0 (coreData ω As A B) h else K (g - 1) h⟩

/-- **The modal form of a block core with `N` remainder grades**: if
`modU Sₙ(t) modV = ∑_{|h| ≤ L} e^{jhωt} K n h` for `n < N`, then
`modU fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε modV` is the graded system matrix of order `N + 1`
of `coupledDataN` (`CoupledThirdOrder.modal_coupled` is the case `N = 2`). -/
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
    have e : G.base.eh (2 * h) t = (coupledData ω As A B L 0 0).base.eh (2 * h) t := rfl
    rw [e, eh_coupled]
    rfl
  have h0 : G.modK 0 t = (coreData ω As A B).modC t := by
    have e : G.modK 0 t = (coupledData ω As A B L 0 0).modK 0 t := rfl
    rw [e, modK_coupled_zero ω As A B hL]
  have hΛ : G.base.Λ = (coreData ω As A B).Λ := rfl
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, BlockThirdOrderClosedForm.fullB_modal,
    GData.modM, Finset.sum_range_succ', h0, hΛ, Matrix.mul_sum, Matrix.sum_mul]
  have e2 : ∑ n ∈ range N, modU * ((ε : ℂ) ^ (n + 2) • (S n t).map (algebraMap ℝ ℂ)) * modV =
      ∑ n ∈ range N, (ε : ℂ) ^ (n + 1 + 1) • G.modK (n + 1) t :=
    Finset.sum_congr rfl fun n hn => by
      rw [hk n (Finset.mem_range.mp hn) t, Matrix.mul_smul, Matrix.smul_mul]
  rw [e2, zero_add, pow_one]
  abel

/-- **The graded data of a forced orbit with `N` remainder grades**: `coupledDataN` of the modal
core `(Q A₁ P, Q A₀' P)` and of the modal harmonics `modU Q R̂_{n,h} P modV` of the
remainders `Rₙ` (`CoupledThirdOrder.physCoupled` has the two grades `R₂ = R₀`, `R₃ = R₁`). -/
def physCoupledN (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (ω : ℝ) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (L : ℕ) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    GData Y :=
  coupledDataN ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) L
    (fun n h => modU * (Q.map (algebraMap ℝ ℂ) * Rh n h * P.map (algebraMap ℝ ℂ)) * modV)

/-- Remainders with finitely many harmonics, vanishing from grade `N` on, are bounded
uniformly in the grade. -/
@[tmio T, powerlib_foundation] private theorem bound_N {ω : ℝ} {L N : ℕ}
    {R : ℕ → ℝ → Matrix X X ℝ} (hRN : ∀ n, N ≤ n → R n = 0) {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h) :
    ∀ n t, ‖R n t‖ ≤ (∑ m ∈ range N, ∑ h ∈ hR L, ‖Rh m h‖) * 1 ^ n := by
  intro n t
  rw [one_pow, mul_one]
  have hnn : ∀ m ∈ range N, 0 ≤ ∑ h ∈ hR L, ‖Rh m h‖ := fun m _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hn : n < N
  · exact (norm_le_of_trig (hRh n hn) t).trans
      (Finset.single_le_sum hnn (Finset.mem_range.mpr hn))
  · rw [hRN n (by omega), Pi.zero_apply, norm_zero]
    exact Finset.sum_nonneg hnn

omit [Fintype X] [DecidableEq X] in
/-- The remainder series vanishing from grade `N` on is the finite sum `∑_{n<N} εⁿ Rₙ`. -/
@[tmio T, powerlib_foundation] private theorem tsum_N {N : ℕ} {R : ℕ → ℝ → Matrix X X ℝ}
    (hRN : ∀ n, N ≤ n → R n = 0) (ε t : ℝ) :
    ∑' n, ε ^ n • R n t = ∑ n ∈ range N, ε ^ n • R n t :=
  tsum_eq_sum (s := range N) fun n hn => by
    rw [hRN n (by simpa using hn), Pi.zero_apply, smul_zero]

/-! ## The critical exponent at every order -/

/-- **The critical exponent of a forced orbit with a coupled stable block, at every order, in
harmonic closed form.** Let the variational matrix be
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑_{n<N} εⁿ Rₙ(t)` with real modal coordinates
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, `A₀'`, `A₁`
arbitrary (in particular coupling the stable block to the pair), and continuous remainders with
finitely many harmonics `Rₙ(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{n,h}` (`n < N`, `L ≥ 1`; `Rₙ = 0` for
`n ≥ N`). With the graded recursion `G = physCoupledN P Q A_s ω A₀' A₁ L R̂` (`a_k = G.aG k`,
`b_k = G.bG k`) and `1 ≤ k ≤ N`: if `Re a₁ ≠ 0` and `harmG G i = 0` for `i < k`, the Taylor
coefficients `κⱼ = SeriesAllOrders.seriesKappa (physSeries …) T e^{TA_s} j` of the critical
exponent vanish for `j < k` and `κₖ = T harmG G k/(2 Re a₁)` (`harmG G k` the `εᵏ` coefficient
of `det(∑ⱼ εʲ realify2(a_{j+1}, b_{j+1}))`). `e^{TA_s}` does not enter. -/
@[tmio T, powerlib_foundation] theorem coupled_kappa {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L N : ℕ}
    (hL : 1 ≤ L) {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n))
    (hRN : ∀ n, N ≤ n → R n = 0) {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (ha : ((physCoupledN P Q As ω A0' A1 L Rh).aG 1).re ≠ 0)
    (hK : ∀ i < k, harmG (physCoupledN P Q As ω A0' A1 L Rh) i = 0) :
    (∀ j < k, seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
      (expS As (2 * Real.pi / ω)) j = 0) ∧
    seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) k =
      2 * Real.pi / ω * harmG (physCoupledN P Q As ω A0' A1 L Rh) k /
        (2 * ((physCoupledN P Q As ω A0' A1 L Rh).aG 1).re) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  set G := physCoupledN P Q As ω A0' A1 L Rh with hGdef
  set E := expS As (2 * Real.pi / ω) with hE
  set F := physSeries P Q As ω A0' A1 R with hFdef
  have hRb := bound_N hRN hRh
  obtain ⟨hFc, C', hC', hFb⟩ := physSeries_regular hω P Q As A0' A1 hRc zero_le_one hRb
  obtain ⟨hΨ, hmtc, hΨ0⟩ := series_frame_family hFc hC' (by positivity) hFb hT.le E
  -- the modal system
  set Am := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ) with hAm
  set B := Q * A0' * P with hB
  set 𝒜 : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fun ε =>
    fullN 0 0 ω As Am B (fun ε t => ∑ n ∈ range N, ε ^ n • (Q * R n t * P)) ε with h𝒜def
  have hRm : ∀ ε t : ℝ, Q * (∑' n, ε ^ n • R n t) * P =
      ∑ n ∈ range N, ε ^ n • (Q * R n t * P) := fun ε t => by
    rw [tsum_N hRN, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hΦ : ∀ ε, 0 < ε → ε < 1 → fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0 =
        Periodic.monodromy (𝒜 ε) (2 * Real.pi / ω) 0 := by
    intro ε h0 h1
    have hε : |ε| * 1 < 1 := by rw [abs_of_pos h0, mul_one]; exact h1
    have hf := physical_series_frame hω hPQ hQP As hA0 A0' A1 hRc zero_le_one hRb hε
    rw [BlockAveraging.fromBlocks_neg_one_mul, ← hf]
    have hQRP : ∀ n, Continuous fun t => Q * R n t * P := fun n =>
      (continuous_const.matrix_mul (hRc n)).matrix_mul continuous_const
    have hRmc : Continuous fun t => ∑ n ∈ range N, ε ^ n • (Q * R n t * P) := by
      refine continuous_finsetSum _ fun n _ => ?_
      exact (hQRP n).const_smul (ε ^ n)
    have hfun : physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε =
        fun t => P * 𝒜 ε t * Q := funext fun t => by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 _ ε t]
      simp only [h𝒜def, fullN, hRm ε t, hAm, hB]
    simp only [Periodic.monodromy, zero_add]
    rw [hfun, BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ _ _
      hRmc) hPQ hQP hT.le]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP,
      Matrix.mul_one]
  have hSk : ∀ n < N, ∀ t, modU * (Q * R n t * P).map (algebraMap ℝ ℂ) * modV = ∑ h ∈ hR L,
      Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) •
        (modU * (Q.map (algebraMap ℝ ℂ) * Rh n h * P.map (algebraMap ℝ ℂ)) * modV) := by
    intro n hn t
    rw [Matrix.map_mul, Matrix.map_mul, hRh n hn, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have h𝒜 : ∀ ε t, modU * (𝒜 ε t).map (algebraMap ℝ ℂ) * modV = G.modM (N + 1) ε t :=
    fun ε t => modal_coupledN ω As Am B hL N hSk ε t
  -- the subbundle of order `N + 1`
  have hν : G.ν ≠ 0 := by
    show ω / 2 ≠ 0
    positivity
  have hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det :=
    fun m hm => BlockThirdOrderClosedForm.resolvent_of_spectralRadius hω hρ m hm
  have hνT : G.ν * (2 * Real.pi / ω) = Real.pi := by
    show ω / 2 * (2 * Real.pi / ω) = Real.pi
    field_simp
  obtain ⟨Cm, -, hsub⟩ := GData.subXG_monodromy hν hres hT hνT (N + 1) h𝒜
  obtain ⟨cX, -, hX0⟩ := G.subXG_zero (N + 1)
  have hg : ∀ i j, AnalyticAt ℝ (fun ε => G.gG (N + 1) ε i j) 0 :=
    AllOrdersIdentification.analytic_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1)))
      (N + 1)
  have hHa : ∀ i j, AnalyticAt ℝ
      (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε i j) 0 :=
    AllOrdersIdentification.analytic_poly hg (N + 1) _ _
  have hinv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖fromBlocks (-1) 0 0 E *
          Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0 *
          G.subXG (N + 1) ε 0 +
        G.subXG (N + 1) ε 0 * (1 + ε • hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε)‖ ≤
        Cm * ε ^ (N + 1 + 1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [hΦ ε h0 h1, ← ypolyS_smul, ← G.subGG_eq]
    exact hsub ε h0 h1.le
  have hX : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖G.subXG (N + 1) ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ cX * ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    exact hX0 ε hε.1.le hε.2.le
  have hφ : mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • F n t) (2 * Real.pi / ω) 0) =
        seriesFrameCoeff F (2 * Real.pi / ω) E := funext hmtc
  have hcmp : ∀ j < N + 1, (effCoeff (seriesFrameCoeff F (2 * Real.pi / ω) E) j).trace =
        (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε) j).trace ∧
      detCoeff (effCoeff (seriesFrameCoeff F (2 * Real.pi / ω) E)) j =
        detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε)) j := by
    intro j hj
    have h := FourthOrderIdentification.coefficients_of_subspace hΨ hΨ0 hρ hHa hX hinv hj
    rwa [hφ] at h
  set φ := seriesFrameCoeff F (2 * Real.pi / ω) E with hφdef
  -- the harmonic exponent
  set q : ℕ → ℝ := fun j => tc (fun ε => (QS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε).det) j
    with hq
  have hmg : ∀ j, mtc (G.gG (N + 1)) j =
      if j < N + 1 then realify2 (G.aG (j + 1)) (G.bG (j + 1)) else 0 := fun j =>
    AllOrdersIdentification.mtc_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) (N + 1) j
  have hdet : ∀ j < N + 1, detCoeff (effCoeff φ) j =
      (2 * Real.pi / ω) ^ 2 * ∑ i ∈ range (j + 1), harmG G i * q (j - i) := by
    intro j hj
    rw [(hcmp j hj).2, AllOrdersIdentification.detCoeff_hS_of_analytic hg]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    congr 1
    refine AllOrdersIdentification.detCoeff_congr fun l hl => ?_
    rw [hmg l]
    simp only [show l < N + 1 by omega, ite_true]
  have hq0 : q 0 = 1 := by
    simp only [hq, tc_zero]
    rw [QS_zero (by omega), Matrix.det_one]
  have hg0 : G.gG (N + 1) 0 = realify2 (G.aG 1) (G.bG 1) := by
    have := hmg 0
    rw [mtc_zero] at this
    simpa using this
  have hmH0 : mtc (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε) 0 =
      (2 * Real.pi / ω) • realify2 (G.aG 1) (G.bG 1) := by
    rw [mtc_zero, hS_eq_mul, QS_zero (by omega), Matrix.mul_one, hg0]
  have htr0 : (effCoeff φ 0).trace = 2 * Real.pi / ω * (2 * (G.aG 1).re) := by
    rw [(hcmp 0 (by omega)).1, hmH0, Matrix.trace_smul, smul_eq_mul,
      BlockThirdOrderClosedForm.trace_realify2]
  -- the critical exponent
  have hτ0 : (effCoeff φ 0).trace ≠ 0 := by
    rw [htr0]; exact mul_ne_zero hT.ne' (mul_ne_zero two_ne_zero ha)
  have hδ : ∀ j < k, 1 ≤ j → detCoeff (effCoeff φ) j = 0 := by
    intro j hj _
    rw [hdet j (by omega), Finset.sum_eq_zero fun i hi => by
      rw [hK i (by have := Finset.mem_range.mp hi; omega), zero_mul], mul_zero]
  have hκ : ∀ j < k, kappaCoeff (fun l => (effCoeff φ l).trace) (detCoeff (effCoeff φ)) j = 0 :=
    (kappaCoeff_vanish_iff _ _ hτ0 k).mpr hδ
  have hδk : detCoeff (effCoeff φ) k = (2 * Real.pi / ω) ^ 2 * harmG G k := by
    rw [hdet k (by omega), Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [hK i (Finset.mem_range.mp hi), zero_mul], zero_add, Nat.sub_self, hq0, mul_one]
  refine ⟨hκ, ?_⟩
  show kappaCoeff (fun l => (effCoeff φ l).trace) (detCoeff (effCoeff φ)) k = _
  rw [kappaCoeff_eq_of_vanish _ _ hk1 hκ, hδk, htr0]
  field_simp

/-- **A forced orbit with a coupled stable block, decided at every order in harmonic closed
form.** Under the hypotheses of `coupled_kappa`, on the first-order boundary `|λ₁| = |g/2|`,
`Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`) with `Re a₁ < 0`, `1 ≤ k ≤ N` and `harmG G i = 0`
for `i < k`: for all small `ε > 0`, `harmG G k > 0` puts every Floquet multiplier of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑_{n<N} εⁿ Rₙ(t)` inside the unit circle and
`harmG G k < 0` gives Floquet instability (`coupled_kappa`,
`SeriesAllOrders.physical_series_all_orders`). For `N = 2`, `k = 2` this is the verdict of
`CoupledThirdOrder.coupled_third_order` (`Δ₃ = T² harmG G 2`). -/
@[tmio T, powerlib_foundation] theorem physical_coupled_all_orders {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L N : ℕ}
    (hL : 1 ≤ L) {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n))
    (hRN : ∀ n, N ≤ n → R n = 0) {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hb : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (ha : ((physCoupledN P Q As ω A0' A1 L Rh).aG 1).re < 0)
    (hK : ∀ i < k, harmG (physCoupledN P Q As ω A0' A1 L Rh) i = 0) :
    (0 < harmG (physCoupledN P Q As ω A0' A1 L Rh) k →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJ A0c A0' A1 (fun ε t => ∑ n ∈ range N, ε ^ n • R n t) ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (harmG (physCoupledN P Q As ω A0' A1 L Rh) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (physJ A0c A0' A1 (fun ε t => ∑ n ∈ range N, ε ^ n • R n t) ω ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨hk0, hkk⟩ := coupled_kappa hω hPQ hQP As hA0 A0' A1 hρ hL hRc hRN hRh hk1 hkN ha.ne hK
  have hv := physical_series_all_orders hω hPQ hQP As hA0 A0' A1 hRc zero_le_one
    (bound_N hRN hRh) hs hb hρ hk0
  have hsys : (fun ε t => ∑' n, ε ^ n • R n t) = fun ε t => ∑ n ∈ range N, ε ^ n • R n t :=
    funext fun ε => funext fun t => tsum_N hRN ε t
  rw [hsys, hkk] at hv
  refine ⟨fun hpos => hv.1 ?_, fun hneg => hv.2 ?_⟩
  · exact div_neg_of_pos_of_neg (mul_pos hT hpos) (by linarith)
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hT hneg) (by linarith)

end powerlib.ParametricResonance.CoupledAllOrders
