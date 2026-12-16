import theorem.ParametricResonance.CoupledThirdOrder
import theorem.ParametricResonance.SeriesContinuity
import Mathlib.Order.Filter.AtTopBot.Interval

/-! # A coupled stable block at every order: the critical exponent in harmonic closed form

`CoupledThirdOrder.coupled_third_order` identifies `Δ₃` (order three) of a forced orbit whose
first-order data couple the stable block to the critical pair, for two remainder grades
`R₂`, `R₃` with finitely many harmonics. This file identifies every order: for remainder grades
`ε² ∑ₙ εⁿ Rₙ(t)` whose first `N` are trigonometric polynomials in `ωt` (`|h| ≤ L`), the graded
harmonic recursion of `theorem/ParametricResonance/GradedHarmonic.lean` with grades
`0, 1, …, N` (`coupledDataN`, `physCoupledN`) gives the critical exponent up to order `N`; for
remainders with infinitely many harmonics it gives it in the limit of trigonometric
approximations.

* `coupledDataN`, `modal_coupledN`: the graded data of `fullN 0 0 ω A_s A₁ B (∑_{n<N} εⁿ Sₙ) ε`,
  whose modal form is the graded system matrix of order `N + 1` (the `N`-grade version of
  `CoupledThirdOrder.coupledData`, `CoupledThirdOrder.modal_coupled`).
* `physCoupledN`: the graded data of a forced orbit (modal harmonics `modU Q R̂_{n,h} P modV`).
* `detCoeff_pairs`, `harmG_pairs`: the harmonic decisive quantities as determinants at every
  order (the analogue of `CoupledThirdOrder.harmG_low`):
  `harmG G (2m) = |a_{m+1}|² − |b_{m+1}|² + ∑_{i<m} mixedDet(G_{i+1}, G_{2m−i+1})`,
  `harmG G (2m+1) = ∑_{i ≤ m} mixedDet(G_{i+1}, G_{2m+2−i})`, `G_j = realify2(a_j, b_j)`; so
  `Δ₄ = T² harmG G 3 = T²(mixedDet(G₁, G₄) + mixedDet(G₂, G₃))`,
  `harmG G 4 = det G₃ + mixedDet(G₁, G₅) + mixedDet(G₂, G₄)`.
* `coupled_kappa_eq_harmonic`: for every `k ≤ N`, with no boundary hypothesis, `κₖ` is
  `kappaCoeff` of the traces and `detCoeff` of the harmonic exponent `hS (N + 1) T G̃(ε) ε`
  (the coupled analogue of `AllOrdersIdentification.frameKappa_eq_harmonic`); the grades
  `n ≥ N` do not enter (`SeriesContinuity.physSeries_kappa_congr`).
* `coupled_kappa`: for `1 ≤ k ≤ N`, `Re a₁ ≠ 0` and `harmG G i = 0` (`i < k`), the Taylor
  coefficients `κⱼ` of the critical exponent (`SeriesAllOrders.seriesKappa` of
  `SeriesAllOrders.physSeries`) vanish for `j < k` and `κₖ = T harmG G k/(2 Re a₁)` — the
  higher-order version of `SeriesAllOrders.seriesKappa_low` / `CriticalBranch.kappaCoeff_low`
  in harmonic form, through `CriticalBranch.kappaCoeff_vanish_iff` and
  `CriticalBranch.kappaCoeff_eq_of_vanish`; the remainder grades `n ≥ N` are arbitrary.
* `physical_coupled_all_orders`: on the first-order boundary with `Re a₁ < 0`, the sign of the
  first nonvanishing `harmG G k` (`k ≤ N`) decides: positive puts every Floquet multiplier
  inside the unit circle, negative gives Floquet instability, for all small `ε > 0`, for every
  remainder series `∑ₙ εⁿ Rₙ` with `‖Rₙ(t)‖ ≤ C rⁿ` (analytic in `ε`, infinitely many grades).
* `coupled_kappa_limit`: remainders with infinitely many harmonics. For every approximation of
  `R₀ … R_{N−1}` by trigonometric polynomials `Rᵐₙ` that is bounded and converges pointwise on
  `[0, T]` (Fejér means of continuous `Rₙ`, Fourier partial sums of absolutely summable series,
  any uniform approximation), the harmonic `κₖ` of `Gₘ` converges to `κₖ` (`k ≤ N`)
  (`SeriesContinuity.tendsto_physSeries_kappa`).
* `coupled_kappa_fourier`: absolutely summable Fourier coefficients (`∑_h ‖R̂_{n,h}‖ < ∞`, e.g.
  `C¹` remainders): the harmonic `κₖ` of the truncation `|h| ≤ H + 1` converges to `κₖ`.

`e^{TA_s}` does not enter: the stable block enters only through the resolvents
`(jmν − A_s)⁻¹` of the recursion. The proof is that of `CoupledThirdOrder.coupled_third_order`
at order `N + 1`: the frame family of `physSeries` (`SeriesAllOrders.series_frame_family`)
against the real subbundle of order `N + 1` (`GradedHarmonic.GData.subXG_monodromy`) through
`FourthOrderIdentification.coefficients_of_subspace`, with
`AllOrdersIdentification.detCoeff_hS_of_analytic` for the harmonic exponent; infinitely many
grades by `SeriesContinuity.physSeries_kappa_congr`, infinitely many harmonics by dominated
convergence (`SeriesContinuity.tendsto_physSeries_kappa`).

Scope.
* Generic: real modal coordinates `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`,
  `T = 2π/ω`, `ω > 0`; first-order data `A₀'`, `A₁` arbitrary; continuous remainder grades
  `Rₙ`; closed forms for the first `N` grades with finitely many harmonics
  `Rₙ(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{n,h}` (`L ≥ 1`), limits for bounded remainders with infinitely
  many harmonics; orders `k ≤ N`.
* Not covered: Fejér's theorem itself (uniform convergence of the Fejér means of a continuous
  periodic matrix function) is not proved here; `coupled_kappa_limit` takes the convergence as
  a hypothesis, and `coupled_kappa_fourier` proves it for absolutely summable coefficients.
* No finite truncation is exact in general (a remark, not a theorem of this file): `κ₁`, `κ₂`
  involve `a₁ … a₃`, in which only `|h| ≤ 2` enter, but `κₖ` for `k ≥ 3` involves `a₄`, in which
  every harmonic `R̂_{0,h}` enters through `R̂_{0,h} (j(1 + 2h)ν − ·)⁻¹ R̂_{0,−h}`; from `k = 3` on
  `κₖ` is in general only a limit of truncations.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/CoupledThirdOrder.lean` (Scope: "Only `Δ₃`
… higher orders need the truncation of an infinite remainder series"), the wave-14 question of
this library; `CoupledThirdOrder.coupled_third_order`, `CoupledThirdOrder.modal_coupled`,
`SeriesAllOrders.physical_series_frame`, `SeriesAllOrders.physSeries_regular`,
`SeriesAllOrders.series_frame_family`, `SeriesAllOrders.physical_series_all_orders`,
`CriticalBranch.kappaCoeff_vanish_iff`, `CriticalBranch.kappaCoeff_eq_of_vanish`,
`FourthOrderIdentification.coefficients_of_subspace`,
`AllOrdersIdentification.detCoeff_hS_of_analytic`, `AllOrdersIdentification.mtc_polyM`,
`AllOrdersIdentification.kappaCoeff_congr`, `CriticalBranch.detCoeff_low`,
`BlockThirdOrderClosedForm.det_realify2`, `GradedHarmonic.GData.subXG_monodromy`,
`GradedHarmonic.GData.subXG_zero`, `SeriesContinuity.physSeries_kappa_congr`,
`SeriesContinuity.tendsto_physSeries_kappa`; Fejér means and absolutely convergent Fourier
series (Katznelson, *An Introduction to Harmonic Analysis*, Ch. I).

Results.
* `coupledDataN`, `modal_coupledN`, `physCoupledN` — the graded data with `N` remainder grades.
* `detCoeff_pairs`, `harmG_pairs` — `harmG G k` as determinants at every order.
* `coupled_kappa_eq_harmonic` — `κₖ` is the `κₖ` of the harmonic exponent (`k ≤ N`).
* `coupled_kappa` — the critical exponent at every order `k ≤ N` in harmonic closed form.
* `physical_coupled_all_orders` — the verdict at every order `k ≤ N`.
* `coupled_kappa_limit`, `coupled_kappa_fourier` — remainders with infinitely many harmonics.

Corrections.
None: an extension (`CoupledThirdOrder.coupled_third_order` beyond order three, to infinitely
many grades and harmonics). The finite-truncation form of the question is sharpened: exact
for `k ≤ 2`, a limit for `k ≥ 3` (Scope).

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
open Boundary (mixedDet)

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

/-! ## The harmonic decisive quantities as determinants at every order -/

/-- **`detCoeff` by pairs**: the `εᵏ` coefficient of `det(∑ⱼ εʲ fⱼ)` pairs `fᵢ` with `f_{k−i}`:
`δ₂ₘ = det f_m + ∑_{i<m} mixedDet(fᵢ, f_{2m−i})` and
`δ₂ₘ₊₁ = ∑_{i ≤ m} mixedDet(fᵢ, f_{2m+1−i})` (`CriticalBranch.detCoeff_low` for `k ≤ 3`). -/
@[tmio T, powerlib_foundation] theorem detCoeff_pairs (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (m : ℕ) :
    detCoeff f (2 * m) = (f m).det + ∑ i ∈ range m, mixedDet (f i) (f (2 * m - i)) ∧
      detCoeff f (2 * m + 1) = ∑ i ∈ range (m + 1), mixedDet (f i) (f (2 * m + 1 - i)) := by
  have hpair : ∀ k i, i ≤ k → mixedDet (f i) (f (k - i)) =
      (f i 0 0 * f (k - i) 1 1 - f i 0 1 * f (k - i) 1 0) +
        (f (k - i) 0 0 * f (k - (k - i)) 1 1 - f (k - i) 0 1 * f (k - (k - i)) 1 0) := by
    intro k i hi
    rw [show k - (k - i) = i by omega]
    simp only [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  constructor
  · rw [detCoeff, show 2 * m + 1 = m + (m + 1) by ring, Finset.sum_range_add,
      Finset.sum_range_succ', Matrix.det_fin_two]
    rw [show ∑ x ∈ range m, (f (m + (x + 1)) 0 0 * f (2 * m - (m + (x + 1))) 1 1 -
        f (m + (x + 1)) 0 1 * f (2 * m - (m + (x + 1))) 1 0) =
        ∑ x ∈ range m, (f (2 * m - x) 0 0 * f (2 * m - (2 * m - x)) 1 1 -
        f (2 * m - x) 0 1 * f (2 * m - (2 * m - x)) 1 0) by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.mp hx
      rw [show m + (m - 1 - x + 1) = 2 * m - x by omega]]
    rw [Finset.sum_congr rfl fun i hi => hpair (2 * m) i (by have := Finset.mem_range.mp hi; omega),
      Finset.sum_add_distrib, show 2 * m - (m + 0) = m by omega, add_zero]
    ring
  · rw [detCoeff, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring, Finset.sum_range_add]
    rw [show ∑ x ∈ range (m + 1), (f (m + 1 + x) 0 0 * f (2 * m + 1 - (m + 1 + x)) 1 1 -
        f (m + 1 + x) 0 1 * f (2 * m + 1 - (m + 1 + x)) 1 0) =
        ∑ x ∈ range (m + 1), (f (2 * m + 1 - x) 0 0 * f (2 * m + 1 - (2 * m + 1 - x)) 1 1 -
        f (2 * m + 1 - x) 0 1 * f (2 * m + 1 - (2 * m + 1 - x)) 1 0) by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.mp hx
      rw [show m + 1 + (m + 1 - 1 - x) = 2 * m + 1 - x by omega]]
    rw [Finset.sum_congr rfl fun i hi =>
      hpair (2 * m + 1) i (by have := Finset.mem_range.mp hi; omega), Finset.sum_add_distrib]

/-- **The harmonic decisive quantities as determinants at every order** (`harmG_low` for
`k ≤ 2`): with `G_j = realify2(a_j, b_j)` (`a_j = G.aG j`, `b_j = G.bG j`),
`harmG G (2m) = |a_{m+1}|² − |b_{m+1}|² + ∑_{i<m} mixedDet(G_{i+1}, G_{2m−i+1})` and
`harmG G (2m+1) = ∑_{i ≤ m} mixedDet(G_{i+1}, G_{2m+1−i+1})`; e.g.
`harmG G 3 = mixedDet(G₁, G₄) + mixedDet(G₂, G₃)` (the `Δ₄` of the coupled case),
`harmG G 4 = det G₃ + mixedDet(G₁, G₅) + mixedDet(G₂, G₄)`, and
`mixedDet(realify2(a, b), realify2(a', b')) = 2 Re(a ā') − 2 Re(b b̄')`
(`BlockThirdOrderClosedForm.mixedDet_realify2`). -/
@[tmio T, powerlib_foundation] theorem harmG_pairs (G : GData Y) (m : ℕ) :
    harmG G (2 * m) = ‖G.aG (m + 1)‖ ^ 2 - ‖G.bG (m + 1)‖ ^ 2 +
        ∑ i ∈ range m, mixedDet (realify2 (G.aG (i + 1)) (G.bG (i + 1)))
          (realify2 (G.aG (2 * m - i + 1)) (G.bG (2 * m - i + 1))) ∧
      harmG G (2 * m + 1) = ∑ i ∈ range (m + 1),
        mixedDet (realify2 (G.aG (i + 1)) (G.bG (i + 1)))
          (realify2 (G.aG (2 * m + 1 - i + 1)) (G.bG (2 * m + 1 - i + 1))) := by
  obtain ⟨h0, h1⟩ := detCoeff_pairs (fun j => realify2 (G.aG (j + 1)) (G.bG (j + 1))) m
  exact ⟨by rw [harmG, h0, BlockThirdOrderClosedForm.det_realify2], h1⟩

/-! ## The critical exponent at every order -/

/-- The coefficients of the frame family of `physSeries` and of the harmonic exponent agree up
to order `N` (the common part of `coupled_kappa_eq_harmonic` and `coupled_kappa`). -/
@[tmio T, powerlib_foundation] private theorem coupled_cmp {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L N : ℕ}
    (hL : 1 ≤ L) {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n))
    (hRN : ∀ n, N ≤ n → R n = 0) {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h)
    (j : ℕ) (hj : j < N + 1) :
    (effCoeff (seriesFrameCoeff (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω))) j).trace =
      (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
        ((physCoupledN P Q As ω A0' A1 L Rh).gG (N + 1) ε) ε) j).trace ∧
    detCoeff (effCoeff (seriesFrameCoeff (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)))) j =
      detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
        ((physCoupledN P Q As ω A0' A1 L Rh).gG (N + 1) ε) ε)) j := by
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
  have h := FourthOrderIdentification.coefficients_of_subspace hΨ hΨ0 hρ hHa hX hinv hj
  rwa [hφ] at h
/-- **The critical exponent of a forced orbit with a coupled stable block is that of the
harmonic exponent, at every order and off every boundary.** Under the hypotheses of
`coupled_kappa` without its boundary hypotheses (no `Re a₁ ≠ 0`, no `harmG G i = 0`), and with
arbitrary continuous remainder grades `Rₙ`, `n ≥ N`: for `k ≤ N`, `κₖ` is `kappaCoeff` of the
traces and `detCoeff` of the harmonic exponent `H(ε) = hS (N + 1) T G̃(ε) ε`,
`G̃ = ∑ⱼ εʲ realify2(a_{j+1}, b_{j+1})` (`G = physCoupledN P Q A_s ω A₀' A₁ L R̂`). The grades
`n ≥ N` do not enter (`SeriesContinuity.physSeries_kappa_congr`); this is the coupled analogue of
`AllOrdersIdentification.frameKappa_eq_harmonic`. -/
@[tmio T, powerlib_foundation] theorem coupled_kappa_eq_harmonic {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L N : ℕ}
    (hL : 1 ≤ L) {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n))
    {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h)
    {k : ℕ} (hk : k ≤ N) :
    seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω) (expS As (2 * Real.pi / ω)) k =
      kappaCoeff (fun j => (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 L Rh).gG (N + 1) ε) ε) j).trace)
        (detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 L Rh).gG (N + 1) ε) ε))) k := by
  set R' : ℕ → ℝ → Matrix X X ℝ := fun n => if n < N then R n else 0 with hR'
  have hR'c : ∀ n, Continuous (R' n) := fun n => by
    by_cases hn : n < N
    · simp only [hR', hn, ↓reduceIte]
      exact hRc n
    · simp only [hR', hn, ↓reduceIte]
      exact continuous_const
  have hR'N : ∀ n, N ≤ n → R' n = 0 := fun n hn => by
    simp only [hR', show ¬n < N by omega, ↓reduceIte]
  have hR'h : ∀ n < N, ∀ t, (R' n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h := fun n hn t => by
    simp only [hR', hn, ↓reduceIte]
    exact hRh n hn t
  rw [SeriesContinuity.physSeries_kappa_congr P Q As ω A0' A1 (R' := R') (fun j hj => by
    simp only [hR', show j < N by omega, ↓reduceIte])]
  unfold seriesKappa
  exact AllOrdersIdentification.kappaCoeff_congr k
    (fun j hj => (coupled_cmp hω hPQ hQP As hA0 A0' A1 hρ hL hR'c hR'N hR'h j (by omega)).1)
    (fun j hj => (coupled_cmp hω hPQ hQP As hA0 A0' A1 hρ hL hR'c hR'N hR'h j (by omega)).2)

/-- **The critical exponent of a forced orbit with a coupled stable block, at every order, in
harmonic closed form.** Let the variational matrix be
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` with real modal coordinates
`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`, `A₀'`, `A₁`
arbitrary (in particular coupling the stable block to the pair), continuous remainders `Rₙ`,
the first `N` with finitely many harmonics `Rₙ(t) = ∑_{|h| ≤ L} e^{jhωt} R̂_{n,h}` (`n < N`,
`L ≥ 1`) and the others arbitrary (they do not enter). With the graded recursion
`G = physCoupledN P Q A_s ω A₀' A₁ L R̂` (`a_k = G.aG k`, `b_k = G.bG k`) and `1 ≤ k ≤ N`: if
`Re a₁ ≠ 0` and `harmG G i = 0` for `i < k`, the Taylor coefficients
`κⱼ = SeriesAllOrders.seriesKappa (physSeries …) T e^{TA_s} j` of the critical exponent vanish
for `j < k` and `κₖ = T harmG G k/(2 Re a₁)` (`harmG G k` the `εᵏ` coefficient of
`det(∑ⱼ εʲ realify2(a_{j+1}, b_{j+1}))`; `coupled_kappa_eq_harmonic`). `e^{TA_s}` does not
enter. -/
@[tmio T, powerlib_foundation] theorem coupled_kappa {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {L N : ℕ}
    (hL : 1 ≤ L) {R : ℕ → ℝ → Matrix X X ℝ} (hRc : ∀ n, Continuous (R n))
    {Rh : ℕ → ℤ → Matrix X X ℂ}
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
  have hEq : ∀ j ≤ N, _ := fun j (hj : j ≤ N) =>
    coupled_kappa_eq_harmonic hω hPQ hQP As hA0 A0' A1 hρ hL hRc hRh hj
  set τ : ℕ → ℝ := fun j =>
    (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε) j).trace with hτdef
  set δ : ℕ → ℝ := detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε))
    with hδdef
  have hg : ∀ i j, AnalyticAt ℝ (fun ε => G.gG (N + 1) ε i j) 0 :=
    AllOrdersIdentification.analytic_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1)))
      (N + 1)
  -- the harmonic exponent
  set q : ℕ → ℝ := fun j => tc (fun ε => (QS (N + 1) (2 * Real.pi / ω) (G.gG (N + 1) ε) ε).det) j
    with hq
  have hmg : ∀ j, mtc (G.gG (N + 1)) j =
      if j < N + 1 then realify2 (G.aG (j + 1)) (G.bG (j + 1)) else 0 := fun j =>
    AllOrdersIdentification.mtc_polyM (fun l => realify2 (G.aG (l + 1)) (G.bG (l + 1))) (N + 1) j
  have hdet : ∀ j < N + 1, δ j =
      (2 * Real.pi / ω) ^ 2 * ∑ i ∈ range (j + 1), harmG G i * q (j - i) := by
    intro j hj
    rw [hδdef, AllOrdersIdentification.detCoeff_hS_of_analytic hg]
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
  have htr0 : τ 0 = 2 * Real.pi / ω * (2 * (G.aG 1).re) := by
    rw [hτdef]
    dsimp only
    rw [hmH0, Matrix.trace_smul, smul_eq_mul, BlockThirdOrderClosedForm.trace_realify2]
  -- the critical exponent
  have hτ0 : τ 0 ≠ 0 := by
    rw [htr0]; exact mul_ne_zero hT.ne' (mul_ne_zero two_ne_zero ha)
  have hδ : ∀ j < k, 1 ≤ j → δ j = 0 := by
    intro j hj _
    rw [hdet j (by omega), Finset.sum_eq_zero fun i hi => by
      rw [hK i (by have := Finset.mem_range.mp hi; omega), zero_mul], mul_zero]
  have hκ : ∀ j < k, kappaCoeff τ δ j = 0 := (kappaCoeff_vanish_iff _ _ hτ0 k).mpr hδ
  have hδk : δ k = (2 * Real.pi / ω) ^ 2 * harmG G k := by
    rw [hdet k (by omega), Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [hK i (Finset.mem_range.mp hi), zero_mul], zero_add, Nat.sub_self, hq0, mul_one]
  refine ⟨fun j hj => (hEq j (by omega)).trans (hκ j hj), ?_⟩
  rw [hEq k hkN, kappaCoeff_eq_of_vanish _ _ hk1 hκ, hδk, htr0]
  field_simp

/-- **A forced orbit with a coupled stable block, decided at every order in harmonic closed
form.** Under the hypotheses of `coupled_kappa`, on the first-order boundary `|λ₁| = |g/2|`,
`Re λ₁ < 0` (`λ₁ = u A₀' r`, `g = u A₁ r̄`) with `Re a₁ < 0`, `1 ≤ k ≤ N` and `harmG G i = 0`
for `i < k`, and remainders with a geometric bound `‖Rₙ(t)‖ ≤ C rⁿ` (analytic in `ε`; the
grades `n ≥ N` arbitrary): for all small `ε > 0`, `harmG G k > 0` puts every Floquet multiplier
of `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² ∑ₙ εⁿ Rₙ(t)` inside the unit circle and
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
    {C r : ℝ} (hr : 0 ≤ r) (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) {Rh : ℕ → ℤ → Matrix X X ℂ}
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
        (Periodic.monodromy (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (harmG (physCoupledN P Q As ω A0' A1 L Rh) k < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (physJ A0c A0' A1 (fun ε t => ∑' n, ε ^ n • R n t) ω ε) (2 * Real.pi / ω)) := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨hk0, hkk⟩ := coupled_kappa hω hPQ hQP As hA0 A0' A1 hρ hL hRc hRh hk1 hkN ha.ne hK
  have hv := physical_series_all_orders hω hPQ hQP As hA0 A0' A1 hRc hr hRb hs hb hρ hk0
  rw [hkk] at hv
  refine ⟨fun hpos => hv.1 ?_, fun hneg => hv.2 ?_⟩
  · exact div_neg_of_pos_of_neg (mul_pos hT hpos) (by linarith)
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hT hneg) (by linarith)


/-- **Continuous remainders: the critical exponent is the limit of the harmonic exponents of any
bounded trigonometric approximation.** Under the hypotheses of `coupled_kappa_eq_harmonic` on
the pair and the stable block, let the remainder grades `Rₙ` (`n < N`) be arbitrary (e.g.
continuous `T`-periodic, with infinitely many harmonics) and the later grades arbitrary. Let
`Rᵐₙ` be continuous trigonometric polynomials `Rᵐₙ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}`
(`n < N`, `Lₘ ≥ 1`) with `‖Rᵐₙ(t)‖ ≤ B` and `Rᵐₙ(t) → Rₙ(t)` on `[0, T]` for `n < N` — e.g. the
Fejér means of continuous `Rₙ`, or the Fourier partial sums when `∑_h ‖R̂_{n,h}‖ < ∞`. Then for
`k ≤ N` the harmonic `κₖ` of `Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` (`kappaCoeff` of the
traces and `detCoeff` of `hS (N + 1) T G̃ₘ(ε) ε`) converges to the `κₖ` of the remainders `R`
(`coupled_kappa_eq_harmonic`, `SeriesContinuity.tendsto_physSeries_kappa`): the graded harmonic
recursion computes `κₖ` for every bounded remainder in the limit, and the sign of the first
nonvanishing `κₖ` decides (`SeriesAllOrders.physical_series_all_orders`). It does not in general
at a finite truncation: `κₖ` (`k ≥ 3`) depends on all harmonics of `R₀`. -/
@[tmio T, powerlib_foundation] theorem coupled_kappa_limit {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {N : ℕ}
    (R : ℕ → ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ} (hL : ∀ m, 1 ≤ Lm m)
    {Rm : ℕ → ℕ → ℝ → Matrix X X ℝ} (hRmc : ∀ m n, Continuous (Rm m n))
    {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m, ∀ n < N, ∀ t, (Rm m n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m n h)
    {B : ℝ} (hb : ∀ m, ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m n t‖ ≤ B)
    (hl : ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun m => Rm m n t) atTop (𝓝 (R n t)))
    {k : ℕ} (hk : k ≤ N) :
    Tendsto (fun m => kappaCoeff (fun j => (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).gG (N + 1) ε) ε) j).trace)
        (detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).gG (N + 1) ε) ε))) k) atTop
      (𝓝 (seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)) k)) :=
  (SeriesContinuity.tendsto_physSeries_kappa hω P Q As A0' A1 hRmc hb hl _ k hk).congr fun m =>
    coupled_kappa_eq_harmonic hω hPQ hQP As hA0 A0' A1 hρ (hL m) (hRmc m) (hRhm m) hk

/-- **Remainders with absolutely summable Fourier series: the truncated harmonic recursion
converges.** Under the hypotheses of `coupled_kappa_limit` on the pair and the stable block, let
the remainder grades `Rₙ` (`n < N`) have absolutely summable Fourier coefficients:
`Rₙ(t) = ∑_{h ∈ ℤ} e^{jhωt} R̂_{n,h}`, `∑_h ‖R̂_{n,h}‖ < ∞`, `R̂_{n,−h} = conj R̂_{n,h}` (`Rₙ`
real; e.g. `Rₙ` Hölder continuous of order `> 1/2`, in particular `C¹`); the later grades are
arbitrary. Then for `k ≤ N` the harmonic `κₖ` of the truncation `|h| ≤ H + 1`,
`G_H = physCoupledN P Q A_s ω A₀' A₁ (H + 1) R̂`, converges to the `κₖ` of `R` as `H → ∞`
(`coupled_kappa_limit` with the symmetric partial sums, which are real and bounded by
`∑_h ‖R̂_{n,h}‖`). -/
@[tmio T, powerlib_foundation] theorem coupled_kappa_fourier {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {N : ℕ}
    {R : ℕ → ℝ → Matrix X X ℝ} {Rh : ℕ → ℤ → Matrix X X ℂ}
    (hsum : ∀ n < N, Summable fun h => ‖Rh n h‖)
    (hsym : ∀ n < N, ∀ h, Rh n (-h) = (Rh n h).map (starRingEnd ℂ))
    (hRh : ∀ n < N, ∀ t, (R n t).map (algebraMap ℝ ℂ) =
      ∑' h : ℤ, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h)
    {k : ℕ} (hk : k ≤ N) :
    Tendsto (fun H : ℕ => kappaCoeff (fun j => (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 (H + 1) Rh).gG (N + 1) ε) ε) j).trace)
        (detCoeff (mtc (fun ε => hS (N + 1) (2 * Real.pi / ω)
          ((physCoupledN P Q As ω A0' A1 (H + 1) Rh).gG (N + 1) ε) ε))) k) atTop
      (𝓝 (seriesKappa (physSeries P Q As ω A0' A1 R) (2 * Real.pi / ω)
        (expS As (2 * Real.pi / ω)) k)) := by
  set f : ℕ → ℝ → ℤ → Matrix X X ℂ := fun n t h =>
    Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rh n h with hf
  set S : ℕ → ℕ → ℝ → Matrix X X ℂ := fun H n t => ∑ h ∈ hR (H + 1), f n t h with hS'
  set Rm : ℕ → ℕ → ℝ → Matrix X X ℝ := fun H n t => (S H n t).map Complex.re with hRm
  have hnf : ∀ n t h, ‖f n t h‖ = ‖Rh n h‖ := fun n t h => by
    have e : I * (h : ℂ) * (ω : ℂ) * (t : ℂ) = ((h * ω * t : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hf]
    dsimp only
    rw [norm_smul, e, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hreal : ∀ n < N, ∀ H t, (Rm H n t).map (algebraMap ℝ ℂ) = S H n t := by
    intro n hn H t
    ext i j
    simp only [hRm, Matrix.map_apply, Complex.coe_algebraMap]
    refine Complex.conj_eq_iff_re.1 ?_
    simp only [hS', hf, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
      ← Complex.exp_conj]
    refine (Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_)
    · intro m hm; simp only [hR, Finset.mem_Icc] at hm ⊢; omega
    · intro m hm; simp only [hR, Finset.mem_Icc] at hm ⊢; omega
    · intro m _; simp
    · intro m _; simp
    · intro m _
      rw [hsym n hn m, Matrix.map_apply]
      congr 2
      simp only [Complex.conj_I, Complex.conj_ofReal, map_intCast]
      push_cast
      ring
  have hRmc : ∀ H n, Continuous (Rm H n) := fun H n => by
    refine Continuous.matrix_map ?_ Complex.continuous_re
    refine continuous_finsetSum _ fun h _ => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const
  have hb : ∀ H, ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      ‖Rm H n t‖ ≤ ∑ n ∈ range N, ∑' h, ‖Rh n h‖ := fun H n hn t _ =>
    (norm_le_of_trig (M := fun t => Rm H n t) (Mh := Rh n) (L := H + 1) (ω := ω)
      (fun t => hreal n hn H t) t).trans ((Summable.sum_le_tsum _ (fun _ _ => norm_nonneg _)
        (hsum n hn)).trans (Finset.single_le_sum (f := fun n => ∑' h, ‖Rh n h‖)
          (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) (Finset.mem_range.2 hn)))
  have hl : ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun H => Rm H n t) atTop (𝓝 (R n t)) := fun n hn t _ => by
    have hsm : Summable (f n t) := Summable.of_norm_bounded (hsum n hn) fun h => (hnf n t h).le
    have hS : Tendsto (fun H => S H n t) atTop (𝓝 ((R n t).map (algebraMap ℝ ℂ))) := by
      rw [hRh n hn t]
      exact (hsm.hasSum : Tendsto _ _ _).comp (Finset.tendsto_Icc_neg_atTop_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have e : ((R n t).map (algebraMap ℝ ℂ)).map Complex.re = R n t := by
      ext i j
      simp
    rw [← e]
    exact ((continuous_id.matrix_map Complex.continuous_re).tendsto _).comp hS
  exact coupled_kappa_limit hω hPQ hQP As hA0 A0' A1 hρ R (Lm := fun H => H + 1)
    (fun H => by omega) hRmc (Rhm := fun _ => Rh) (fun H n hn t => hreal n hn H t) hb hl hk

end powerlib.ParametricResonance.CoupledAllOrders
