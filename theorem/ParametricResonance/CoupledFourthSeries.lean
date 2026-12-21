import theorem.ParametricResonance.CoupledUnboundedLimits

/-! # Coupled block cores over all harmonics: `a₄` and `b₄` as explicit series

`CoupledUnboundedLimits.coupled_unbounded_tendsto` identifies the limits of `a_j`, `b_j` along
approximants with unbounded harmonic order as `a_j`, `b_j` of the recursion over all harmonics
`CoupledUnboundedLimits.physCoupledI … R̂` (`IData.aG`, `IData.bG`), the finite harmonic sums
replaced by `∑'_{h∈ℤ}`. `CoupledSecondCoeffs.aG_two_physCoupledN` writes `a₂` in closed form;
this file does the same at fourth order, the first order at which infinitely many harmonics enter.

* `aG_four_series`: for graded data over all harmonics whose grade `0` has the harmonics
  `|h| ≤ 1` only (a block core) and whose grade `1` is in `ℓ²`, `ν ≠ 0`:
  `a₄ = a₄^{(3)} + ∑'_{|h| > 3} (K_{1,h} S_{1−2h} K_{1,−h} e_p)_p`, where `a₄^{(3)}` is `a₄` of the
  truncation `|h| ≤ 3` (a finite recursion in finitely many harmonics), `S_m` the harmonic solve
  (`p/(j(m − 1)ν)`, `q/(j(m + 1)ν)`, `R(m) y`) and `e_p = c0 1` the critical vector. The series
  is quadratic in the grade-`1` harmonics: the harmonic `h` meets its partner `−h`.
* `bG_four_series`: `b₄ = b₄^{(3)} + ∑'_{h ∉ [−3, 2]} (K_{1,h} S_{−1−2h} K_{1,−1−h} e_p)_q`.
* `aG_four_physCoupledI`, `bG_four_physCoupledI`: the same for `physCoupledI P Q A_s ω A₀' A₁ R̂`
  with `K_{1,h} = modU Q R̂_{0,h} P modV`, `a₄^{(3)}` the fourth coefficient of
  `physCoupledN … 3 R̂`, for every `R̂` with `R̂_{0,·}` in `ℓ²` and `ω ≠ 0`.

Scope.
* Generic mathematics; no model family.
* Why fourth order: up to `a₃`, `b₃` only finitely many harmonics enter (the leading coefficient
  `c₀` is the single harmonic `1`, so `lin₁ c₀` reads one harmonic of grade `1`); at fourth order
  `lin₁ c₂(±1)` sums the grade-`1` harmonic `h` against the harmonic `c₂(±1 − 2h)`, which for
  large `|h|` is `S(K_{1,∓·} e_p)` alone. Everything else in `a₄`, `b₄` involves the harmonics
  `|h| ≤ 3` only, so the remainder of the truncation is exactly the tail series. Higher orders
  (`j ≥ 5`) are not written out here; their limits are `IData.aG`, `IData.bG`.
* Vectors carry the sup norm and matrices the `ℓ∞` operator norm.

Source: the wave-15 question of this library (the limits of `a_j`, `b_j` for `j ≥ 4` as closed
series in the remainder harmonics, left open in
`theorem/ParametricResonance/CoupledUnboundedLimits.lean`, Scope);
`CoupledUnboundedLimits.IData.cG_zero_succ`, `GradedHarmonic.GData.cG_succ`,
`CoupledUnboundedCoeffs.solve_decay`, `CoupledSecondCoeffs.aG_two_physCoupledN`
(`theorem/ParametricResonance/CoupledUnboundedLimits.lean`,
`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/CoupledUnboundedCoeffs.lean`,
`theorem/ParametricResonance/CoupledSecondCoeffs.lean`); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `aG_four_series`, `bG_four_series` — `a₄`, `b₄` over all harmonics as the truncation `|h| ≤ 3`
  plus an explicit tail series.
* `aG_four_physCoupledI`, `bG_four_physCoupledI` — the same for the coupled block core with the
  remainder harmonics `R̂_{0,h}`.

Corrections.
None: an explicit form of `CoupledUnboundedLimits.IData.aG 4`, `IData.bG 4`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledFourthSeries

open Matrix Complex Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData coreData modU modV c0 cj)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (grade0)
open CoupledAllOrders (physCoupledN)
open CoupledUnboundedLimits (IData physCoupledI)
open CoupledUnboundedCoeffs (solve_decay)

set_option linter.unusedSimpArgs false

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

@[tmio T, powerlib_foundation] private theorem solve_zero (D : HData Y) (m : ℤ) :
    D.solve m 0 = 0 := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp [HData.solve]
  · simp [HData.solve, Matrix.mulVec, dotProduct]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_ne {m : ℤ} (h : m ≠ 1) :
    (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := by
  simp [c0, h]

/-- The low orders of the recursion over all harmonics agree with those of its truncation
`|h| ≤ 3` on the harmonics that `a₄`, `b₄` read, and `c₂` is `S(K_{1,k} e_p)` far out; the
forcing of order `3` at `±1` differs from that of the truncation only in its grade-`1` term. -/
@[tmio T, powerlib_foundation] private theorem low_orders (G : IData Y)
    (h0 : ∀ h : ℤ, G.K 0 h ≠ 0 → |h| ≤ 1) :
    (∀ m, -5 ≤ m → m ≤ 7 → G.cG 2 m = (G.trunc 3).cG 2 m) ∧
    (∀ k : ℤ, (3 ≤ k ∨ k ≤ -3) →
      G.cG 2 (1 + 2 * k) = G.base.solve (1 + 2 * k) (G.K 1 k *ᵥ c0 1)) ∧
    (G.trunc 3).cG 2 (-7) = 0 ∧
    (∀ m, -1 ≤ m → m ≤ 1 → G.drive G.cG 3 m - G.lin 1 (G.cG 2) m =
      (G.trunc 3).drive (G.trunc 3).cG 3 m - (G.trunc 3).linG 1 ((G.trunc 3).cG 2) m) := by
  set T := G.trunc 3 with hT
  have hK0 : ∀ h, h ∉ ({-1, 0, 1} : Finset ℤ) → G.K 0 h = 0 := by
    intro h hh
    by_contra hne
    have := h0 h hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rw [abs_le] at this
    omega
  -- grade 0 in three terms
  have lin0G : ∀ v m, G.lin 0 v m =
      G.K 0 (-1) *ᵥ v (m + 2) + G.K 0 0 *ᵥ v m + G.K 0 1 *ᵥ v (m - 2) := by
    intro v m
    rw [IData.lin, tsum_eq_sum (s := {-1, 0, 1}) (fun h hh => by rw [hK0 h hh, zero_mulVec]),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show m - 2 * (-1) = m + 2 by ring, show m - 2 * 0 = m by ring, show m - 2 * 1 = m - 2 by ring,
      add_assoc]
  have lin0T : ∀ v m, T.linG 0 v m =
      G.K 0 (-1) *ᵥ v (m + 2) + G.K 0 0 *ᵥ v m + G.K 0 1 *ᵥ v (m - 2) := by
    intro v m
    rw [GData.linG, ← lin0G, IData.lin, tsum_eq_sum (s := hR 3)]
    · rfl
    · intro h hh
      have h' : h ∉ ({-1, 0, 1} : Finset ℤ) := by
        intro h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        simp only [hR, Finset.mem_Icc] at hh
        omega
      rw [hK0 h h', zero_mulVec]
  have linS : ∀ g v m, (∀ h, h ∉ hR 3 → v (m - 2 * h) = 0) → G.lin g v m = T.linG g v m := by
    intro g v m hv
    rw [IData.lin, tsum_eq_sum (s := hR 3) (fun h hh => by rw [hv h hh, mulVec_zero])]
    rfl
  have mem3 : ∀ h : ℤ, h ∉ hR 3 → 3 < |h| := by
    intro h hh
    simp only [hR, Finset.mem_Icc, not_and_or, not_le] at hh
    rw [lt_abs]; omega
  have cG0 : G.cG 0 = c0 := (G.cG_zero_succ 0 0).1
  have dG0 : T.cG 0 = c0 := GData.cG_zero T
  have cS : ∀ n m, G.cG (n + 1) m = G.base.solve m (G.rhsD G.cG n m) :=
    fun n m => (G.cG_zero_succ n m).2
  have dS : ∀ n m, T.cG (n + 1) m = T.base.solve m (T.rhsD T.cG n m) :=
    fun n m => by rw [GData.cG_succ, GData.rhsG]
  have hb : T.base = G.base := rfl
  have hTL : (T.L : ℤ) = 3 := rfl
  have cj0 : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by funext i; simp [cj]
  -- order 1
  have drv0 : ∀ m, G.drive G.cG 0 m = T.drive T.cG 0 m := by
    intro m
    simp only [IData.drive, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, cG0, dG0, lin0G, lin0T]
  have e1 : ∀ m, G.cG 1 m = T.cG 1 m := by
    intro m
    rw [cS, dS, hb]
    congr 1
    simp only [IData.rhsD, GData.rhsD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      IData.aD, GData.aD, IData.bD, GData.bD, zero_smul, Nat.reduceAdd, Nat.reduceSub,
      Nat.sub_self, cG0, dG0, drv0]
  have c1z : ∀ m, m ≠ -1 → m ≠ 1 → m ≠ 3 → G.cG 1 m = 0 := by
    intro m h1 h2 h3
    rw [cS]
    simp only [IData.rhsD, IData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      IData.aD, IData.bD, cG0, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, lin0G]
    rw [c0_ne (by omega : m + 2 ≠ 1), c0_ne (by omega : m ≠ 1), c0_ne (by omega : m - 2 ≠ 1),
      c0_ne (by omega : -m ≠ 1)]
    simp [solve_zero, cj0]
  have e1f : G.cG 1 = T.cG 1 := funext e1
  -- order 2
  have l10 : ∀ m, -5 ≤ m → m ≤ 7 → G.lin 1 c0 m = T.linG 1 c0 m := by
    intro m hm1 hm2
    refine linS 1 c0 m fun h hh => c0_ne ?_
    have := mem3 h hh
    rw [lt_abs] at this
    omega
  have drv1 : ∀ m, -5 ≤ m → m ≤ 7 → G.drive G.cG 1 m = T.drive T.cG 1 m := by
    intro m hm1 hm2
    simp only [IData.drive, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, Nat.reduceSub, cG0, dG0, e1f, lin0G, lin0T, l10 m hm1 hm2]
  have e2 : ∀ m, -5 ≤ m → m ≤ 7 → G.cG 2 m = T.cG 2 m := by
    intro m hm1 hm2
    rw [cS, dS, hb]
    congr 1
    simp only [IData.rhsD, GData.rhsD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      IData.aD, GData.aD, IData.bD, GData.bD, zero_smul, Nat.reduceAdd, Nat.reduceSub,
      Nat.sub_self, cG0, dG0, e1f, drv0, drv1 m hm1 hm2, drv1 1 (by norm_num) (by norm_num),
      drv1 (-1) (by norm_num) (by norm_num)]
  -- order 3
  have drv2 : ∀ m, -3 ≤ m → m ≤ 3 → G.drive G.cG 2 m = T.drive T.cG 2 m := by
    intro m hm1 hm2
    have l11 : G.lin 1 (T.cG 1) m = T.linG 1 (T.cG 1) m := by
      rw [← e1f]
      refine linS 1 _ m fun h hh => c1z _ ?_ ?_ ?_ <;>
      · have := mem3 h hh
        rw [lt_abs] at this
        omega
    have l20 : G.lin 2 c0 m = T.linG 2 c0 m := by
      refine linS 2 c0 m fun h hh => c0_ne ?_
      have := mem3 h hh
      rw [lt_abs] at this
      omega
    simp only [IData.drive, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, Nat.reduceSub, cG0, dG0, e1f, l11, l20, lin0G, lin0T,
      e2 (m + 2) (by omega) (by omega), e2 m (by omega) (by omega),
      e2 (m - 2) (by omega) (by omega)]
  have e3 : ∀ m, -3 ≤ m → m ≤ 3 → G.cG 3 m = T.cG 3 m := by
    intro m hm1 hm2
    rw [cS, dS, hb]
    congr 1
    simp only [IData.rhsD, GData.rhsD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      IData.aD, GData.aD, IData.bD, GData.bD, zero_smul, Nat.reduceAdd, Nat.reduceSub,
      Nat.sub_self, cG0, dG0, e1f, drv0, drv2 m hm1 hm2, drv2 1 (by norm_num) (by norm_num),
      drv2 (-1) (by norm_num) (by norm_num), drv1 1 (by norm_num) (by norm_num),
      drv1 (-1) (by norm_num) (by norm_num), e2 m (by omega) (by omega),
      e2 (-m) (by omega) (by omega)]
  -- the far harmonics of order 2
  have tail : ∀ k : ℤ, (3 ≤ k ∨ k ≤ -3) →
      G.cG 2 (1 + 2 * k) = G.base.solve (1 + 2 * k) (G.K 1 k *ᵥ c0 1) := by
    intro k hk
    rw [cS]
    congr 1
    have l1 : G.lin 1 c0 (1 + 2 * k) = G.K 1 k *ᵥ c0 1 := by
      rw [IData.lin, tsum_eq_single k]
      · congr 2; ring
      · intro h hh
        rw [c0_ne (by omega), mulVec_zero]
    simp only [IData.rhsD, IData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      IData.aD, IData.bD, cG0, Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, lin0G, l1]
    rw [c1z (1 + 2 * k + 2) (by omega) (by omega) (by omega), c1z (1 + 2 * k) (by omega) (by omega)
      (by omega), c1z (1 + 2 * k - 2) (by omega) (by omega) (by omega),
      c1z (-(1 + 2 * k)) (by omega) (by omega) (by omega), c0_ne (by omega : 1 + 2 * k ≠ 1),
      c0_ne (by omega : -(1 + 2 * k) ≠ 1)]
    simp [cj0]
  -- the boundary harmonic `−7` of order 2 of the truncation
  have d7 : T.cG 2 (-7) = 0 := by
    rw [dS]
    have l1 : T.linG 1 c0 (-7) = 0 := by
      rw [GData.linG]
      refine Finset.sum_eq_zero fun h hh => ?_
      simp only [hR, Finset.mem_Icc, hTL] at hh
      rw [c0_ne (by omega), mulVec_zero]
    simp only [GData.rhsD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      GData.aD, GData.bD, dG0, Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, lin0T, l1, ← e1f]
    rw [c1z (-7 + 2) (by omega) (by omega) (by omega), c1z (-7) (by omega) (by omega) (by omega),
      c1z (-7 - 2) (by omega) (by omega) (by omega), c1z (-(-7)) (by omega) (by omega) (by omega),
      c0_ne (by omega : (-7 : ℤ) ≠ 1), c0_ne (by omega : -(-7 : ℤ) ≠ 1)]
    simp [solve_zero, cj0]
  -- order 4 without the grade-1 term
  have drv3 : ∀ m, -1 ≤ m → m ≤ 1 →
      G.drive G.cG 3 m - G.lin 1 (G.cG 2) m = T.drive T.cG 3 m - T.linG 1 (T.cG 2) m := by
    intro m hm1 hm2
    have l21 : G.lin 2 (G.cG 1) m = T.linG 2 (T.cG 1) m := by
      rw [← e1f]
      refine linS 2 _ m fun h hh => c1z _ ?_ ?_ ?_ <;>
      · have := mem3 h hh
        rw [lt_abs] at this
        omega
    have l30 : G.lin 3 c0 m = T.linG 3 c0 m := by
      refine linS 3 c0 m fun h hh => c0_ne ?_
      have := mem3 h hh
      rw [lt_abs] at this
      omega
    simp only [IData.drive, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_self, Nat.sub_zero, Nat.reduceSub, cG0, dG0, l21, l30, lin0G, lin0T,
      e3 (m + 2) (by omega) (by omega), e3 m (by omega) (by omega),
      e3 (m - 2) (by omega) (by omega)]
    abel
  exact ⟨e2, tail, d7, drv3⟩

/-- The tail series is absolutely summable: `‖K_{1,h} S(K_{1,s(h)} e_p)‖ ≤ C (‖K_{1,h}‖² +
‖K_{1,s(h)}‖²)` with `s` injective and `S` bounded (`solve_decay`). -/
@[tmio T, powerlib_foundation] private theorem tail_summable (G : IData Y) (hν : G.ν ≠ 0)
    (hK : Summable fun h => ‖G.K 1 h‖ ^ 2) {s : ℤ → ℤ} (hs : Function.Injective s)
    (μ : ℤ → ℤ) (p : ℤ → Prop) [DecidablePred p] :
    Summable fun h => if p h then (0 : Fin 2 ⊕ Y → ℂ) else
      G.K 1 h *ᵥ G.base.solve (μ h) (G.K 1 (s h) *ᵥ c0 1) := by
  obtain ⟨C, hC0, hC⟩ := solve_decay G.base hν
  have hs2 : Summable fun h => ‖G.K 1 (s h)‖ ^ 2 := hK.comp_injective hs
  set e := ‖(c0 1 : Fin 2 ⊕ Y → ℂ)‖
  have he : 0 ≤ C * e := mul_nonneg hC0 (norm_nonneg _)
  refine Summable.of_norm_bounded ((hK.add hs2).mul_left (C * e)) fun h => ?_
  split_ifs
  · rw [norm_zero]
    positivity
  · set a := ‖G.K 1 h‖
    set b := ‖G.K 1 (s h)‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h1 : ‖G.base.solve (μ h) (G.K 1 (s h) *ᵥ c0 1)‖ ≤ C * (b * e) := by
      have h2 := hC (μ h) (G.K 1 (s h) *ᵥ c0 1)
      have h3 := norm_nonneg (G.base.solve (μ h) (G.K 1 (s h) *ᵥ c0 1))
      have h4 : ‖G.K 1 (s h) *ᵥ c0 1‖ ≤ b * e := Matrix.linfty_opNorm_mulVec _ _
      have h5 := abs_nonneg ((μ h : ℤ) : ℝ)
      nlinarith
    calc ‖G.K 1 h *ᵥ G.base.solve (μ h) (G.K 1 (s h) *ᵥ c0 1)‖
        ≤ a * ‖G.base.solve (μ h) (G.K 1 (s h) *ᵥ c0 1)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ a * (C * (b * e)) := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ C * e * (a ^ 2 + b ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq a b) he, mul_nonneg ha hb,
          mul_nonneg he (mul_nonneg ha hb)]

/-- **`a₄` over all harmonics as the truncation `|h| ≤ 3` plus an explicit series.** For graded
data over all harmonics whose grade `0` has the harmonics `|h| ≤ 1` only, whose grade `1` is
square summable and with `ν ≠ 0`:
`a₄ = a₄^{(3)} + ∑'_{|h| > 3} (K_{1,h} S_{1−2h}(K_{1,−h} e_p))_p`. -/
@[tmio T, powerlib_foundation] theorem aG_four_series (G : IData Y) (hν : G.ν ≠ 0)
    (h0 : ∀ h : ℤ, G.K 0 h ≠ 0 → |h| ≤ 1) (hK : Summable fun h => ‖G.K 1 h‖ ^ 2) :
    G.aG 4 = (G.trunc 3).aG 4 + ∑' h : ℤ, if |h| ≤ 3 then 0 else
      (G.K 1 h *ᵥ G.base.solve (1 - 2 * h) (G.K 1 (-h) *ᵥ c0 1)) (Sum.inl 0) := by
  obtain ⟨e2, tail, -, drv3⟩ := low_orders G h0
  set T := G.trunc 3 with hT
  set U : ℤ → Fin 2 ⊕ Y → ℂ := fun h => if |h| ≤ 3 then 0 else
    G.K 1 h *ᵥ G.base.solve (1 - 2 * h) (G.K 1 (-h) *ᵥ c0 1) with hU
  have hUs : Summable U := tail_summable G hν hK neg_injective _ _
  set V : ℤ → Fin 2 ⊕ Y → ℂ := fun h => if h ∈ hR 3 then G.K 1 h *ᵥ T.cG 2 (1 - 2 * h) else 0
    with hV
  have hVs : Summable V := summable_of_ne_finset_zero (s := hR 3) fun h hh => by simp [hV, hh]
  have hF : (fun h => G.K 1 h *ᵥ G.cG 2 (1 - 2 * h)) = fun h => V h + U h := by
    funext h
    by_cases hh : |h| ≤ 3
    · have hm : h ∈ hR 3 := by
        rw [abs_le] at hh
        simp only [hR, Finset.mem_Icc]
        omega
      rw [abs_le] at hh
      simp only [hV, hU, hm, abs_le, hh, and_self, ↓reduceIte, add_zero]
      rw [e2 _ (by omega) (by omega)]
    · have hm : h ∉ hR 3 := by
        rw [abs_le] at hh
        simp only [hR, Finset.mem_Icc]
        omega
      have ht := tail (-h) (by rw [abs_le] at hh; omega)
      rw [show 1 + 2 * -h = 1 - 2 * h by ring] at ht
      simp only [hV, hU, hm, hh, ↓reduceIte, zero_add, ht]
  have hlin : G.lin 1 (G.cG 2) 1 = T.linG 1 (T.cG 2) 1 + ∑' h, U h := by
    rw [IData.lin, hF, hVs.tsum_add hUs, tsum_eq_sum (s := hR 3) fun h hh => by simp [hV, hU, hh]]
    congr 1
  have key : G.drive G.cG 3 1 = T.drive T.cG 3 1 + ∑' h, U h := by
    rw [← sub_add_cancel (G.drive G.cG 3 1) (G.lin 1 (G.cG 2) 1), drv3 1 (by norm_num)
      (by norm_num), hlin]
    abel
  rw [show G.aG 4 = G.drive G.cG 3 1 (Sum.inl 0) from rfl,
    show T.aG 4 = T.drive T.cG 3 1 (Sum.inl 0) from rfl, key, Pi.add_apply, Pi.tsum_apply hUs]
  congr 1
  refine tsum_congr fun h => ?_
  simp only [hU]
  split_ifs <;> rfl

/-- **`b₄` over all harmonics as the truncation `|h| ≤ 3` plus an explicit series**: under the
hypotheses of `aG_four_series`,
`b₄ = b₄^{(3)} + ∑'_{h ∉ [−3, 2]} (K_{1,h} S_{−1−2h}(K_{1,−1−h} e_p))_q`. The harmonic `h = 3`
belongs to the series: in the truncation its partner `K_{1,−4}` is missing. -/
@[tmio T, powerlib_foundation] theorem bG_four_series (G : IData Y) (hν : G.ν ≠ 0)
    (h0 : ∀ h : ℤ, G.K 0 h ≠ 0 → |h| ≤ 1) (hK : Summable fun h => ‖G.K 1 h‖ ^ 2) :
    G.bG 4 = (G.trunc 3).bG 4 + ∑' h : ℤ, if -3 ≤ h ∧ h ≤ 2 then 0 else
      (G.K 1 h *ᵥ G.base.solve (-1 - 2 * h) (G.K 1 (-1 - h) *ᵥ c0 1)) (Sum.inl 1) := by
  obtain ⟨e2, tail, d7, drv3⟩ := low_orders G h0
  set T := G.trunc 3 with hT
  set U : ℤ → Fin 2 ⊕ Y → ℂ := fun h => if -3 ≤ h ∧ h ≤ 2 then 0 else
    G.K 1 h *ᵥ G.base.solve (-1 - 2 * h) (G.K 1 (-1 - h) *ᵥ c0 1) with hU
  have hUs : Summable U :=
    tail_summable G hν hK (s := fun h : ℤ => -1 - h) (fun a b hab => by simp only at hab; omega) _ _
  set V : ℤ → Fin 2 ⊕ Y → ℂ := fun h => if h ∈ hR 3 then G.K 1 h *ᵥ T.cG 2 (-1 - 2 * h) else 0
    with hV
  have hVs : Summable V := summable_of_ne_finset_zero (s := hR 3) fun h hh => by simp [hV, hh]
  have hF : (fun h => G.K 1 h *ᵥ G.cG 2 (-1 - 2 * h)) = fun h => V h + U h := by
    funext h
    by_cases hh : -3 ≤ h ∧ h ≤ 2
    · have hm : h ∈ hR 3 := by
        simp only [hR, Finset.mem_Icc]
        omega
      simp only [hV, hU, hm, hh, and_self, ↓reduceIte, add_zero]
      rw [e2 _ (by omega) (by omega)]
    · have ht := tail (-1 - h) (by omega)
      rw [show 1 + 2 * (-1 - h) = -1 - 2 * h by ring] at ht
      simp only [hU, hh, ↓reduceIte, ht]
      by_cases hm : h ∈ hR 3
      · obtain rfl : h = 3 := by
          simp only [hR, Finset.mem_Icc] at hm
          omega
        simp only [hV, hm, ↓reduceIte, show (-1 - 2 * 3 : ℤ) = -7 by norm_num, d7, mulVec_zero,
          zero_add]
      · simp only [hV, hm, ↓reduceIte, zero_add]
  have hlin : G.lin 1 (G.cG 2) (-1) = T.linG 1 (T.cG 2) (-1) + ∑' h, U h := by
    rw [IData.lin, hF, hVs.tsum_add hUs, tsum_eq_sum (s := hR 3) fun h hh => by simp [hV, hU, hh]]
    congr 1
  have key : G.drive G.cG 3 (-1) = T.drive T.cG 3 (-1) + ∑' h, U h := by
    rw [← sub_add_cancel (G.drive G.cG 3 (-1)) (G.lin 1 (G.cG 2) (-1)), drv3 (-1) (by norm_num)
      (by norm_num), hlin]
    abel
  rw [show G.bG 4 = G.drive G.cG 3 (-1) (Sum.inl 1) from rfl,
    show T.bG 4 = T.drive T.cG 3 (-1) (Sum.inl 1) from rfl, key, Pi.add_apply, Pi.tsum_apply hUs]
  congr 1
  refine tsum_congr fun h => ?_
  simp only [hU]
  split_ifs <;> rfl

/-- The coupled block core over all harmonics meets the hypotheses of `aG_four_series`: `ν = ω/2`,
grade `0` the modulated core (harmonics `0`, `±1`), grade `1` the modal remainder harmonics
`modU Q R̂_{0,h} P modV`, square summable with `R̂_{0,·}`. -/
@[tmio T, powerlib_foundation] private theorem phys_hyp (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (hR0 : Summable fun h => ‖Rh 0 h‖ ^ 2) :
    (physCoupledI P Q As ω A0' A1 Rh).ν ≠ 0 ∧
    (∀ h : ℤ, (physCoupledI P Q As ω A0' A1 Rh).K 0 h ≠ 0 → |h| ≤ 1) ∧
    Summable fun h => ‖(physCoupledI P Q As ω A0' A1 Rh).K 1 h‖ ^ 2 := by
  refine ⟨div_ne_zero hω two_ne_zero, fun h hh => ?_, ?_⟩
  · by_contra hc
    rw [abs_le, not_and_or, not_le, not_le] at hc
    have h1 : h ≠ 0 := by omega
    have h2 : h ≠ 1 := by omega
    have h3 : h ≠ -1 := by omega
    exact hh (by simp [physCoupledI, grade0, h1, h2, h3])
  · set Q' : Matrix (Fin 2 ⊕ Y) X ℂ := Q.map (algebraMap ℝ ℂ)
    set P' : Matrix X (Fin 2 ⊕ Y) ℂ := P.map (algebraMap ℝ ℂ)
    set c := ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * ‖Q'‖ * ‖P'‖ *
      ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun h => ?_) (hR0.mul_left (c ^ 2))
    have hk : ‖(physCoupledI P Q As ω A0' A1 Rh).K 1 h‖ ≤ c * ‖Rh 0 h‖ := by
      show ‖modU * (Q' * Rh 0 h * P') * modV‖ ≤ c * ‖Rh 0 h‖
      calc ‖modU * (Q' * Rh 0 h * P') * modV‖
          ≤ ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * (‖Q'‖ * ‖Rh 0 h‖ * ‖P'‖) *
            ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ := by
            refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
                ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                  (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _)))
              (norm_nonneg _))
        _ = c * ‖Rh 0 h‖ := by ring
    calc ‖(physCoupledI P Q As ω A0' A1 Rh).K 1 h‖ ^ 2 ≤ (c * ‖Rh 0 h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hk 2
      _ = c ^ 2 * ‖Rh 0 h‖ ^ 2 := by ring

/-- **`a₄` of the coupled block core over all harmonics.** For every `ω ≠ 0` and remainder
harmonics `R̂` with `R̂_{0,·}` square summable, `a₄` of `physCoupledI P Q A_s ω A₀' A₁ R̂` is `a₄`
of the truncation `physCoupledN … 3 R̂` plus
`∑'_{|h| > 3} (K_h S_{1−2h}(K_{−h} e_p))_p`, `K_h = modU Q R̂_{0,h} P modV`, `S` the harmonic
solve of `(ω/2, A_s)`. -/
@[tmio T, powerlib_foundation] theorem aG_four_physCoupledI (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (hR0 : Summable fun h => ‖Rh 0 h‖ ^ 2) :
    (physCoupledI P Q As ω A0' A1 Rh).aG 4 = (physCoupledN P Q As ω A0' A1 3 Rh).aG 4 +
      ∑' h : ℤ, if |h| ≤ 3 then 0 else
        ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 h * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
          (⟨ω / 2, As, 0, 0, 0⟩ : HData Y).solve (1 - 2 * h)
            ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-h) * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
              c0 1)) (Sum.inl 0) := by
  obtain ⟨hν, h0, hK⟩ := phys_hyp P Q As hω A0' A1 Rh hR0
  exact aG_four_series _ hν h0 hK

/-- **`b₄` of the coupled block core over all harmonics**: under the hypotheses of
`aG_four_physCoupledI`, `b₄` is `b₄` of `physCoupledN … 3 R̂` plus
`∑'_{h ∉ [−3, 2]} (K_h S_{−1−2h}(K_{−1−h} e_p))_q`. -/
@[tmio T, powerlib_foundation] theorem bG_four_physCoupledI (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ} (hω : ω ≠ 0) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (hR0 : Summable fun h => ‖Rh 0 h‖ ^ 2) :
    (physCoupledI P Q As ω A0' A1 Rh).bG 4 = (physCoupledN P Q As ω A0' A1 3 Rh).bG 4 +
      ∑' h : ℤ, if -3 ≤ h ∧ h ≤ 2 then 0 else
        ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 h * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
          (⟨ω / 2, As, 0, 0, 0⟩ : HData Y).solve (-1 - 2 * h)
            ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-1 - h) * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
              c0 1)) (Sum.inl 1) := by
  obtain ⟨hν, h0, hK⟩ := phys_hyp P Q As hω A0' A1 Rh hR0
  exact bG_four_series _ hν h0 hK

end powerlib.ParametricResonance.CoupledFourthSeries
