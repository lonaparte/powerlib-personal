import theorem.ParametricResonance.CoupledWordCollected
import theorem.ParametricResonance.CoupledFourthExplicit

/-! # The collected word series to fourth order: a check against the explicit coefficients

`CoupledWordCollected.wordSum_pruned_rec` gives the recursion of the sums of the pruned words
(`cP n`, `dP n`) derived from the words alone, and `CoupledWordCollected.wordSum_trunc` identifies
them, for kernels with finitely many harmonics, with the finite graded recursion. This file
checks the pruned word sums to fourth order against the explicit coefficients
`CoupledFourthExplicit.coeffs_four`: when grade `0` acts through `|h| ≤ 1`, grade `1` through
`|h| ≤ 2`, grade `2` through `|h| ≤ 3` and every grade through `|h| ≤ L`, `L ≥ 3`, the pruned
word sums `C n m = ∑_{w ∈ cP n} wval w m`, `A j = (∑_{u ∈ dP (j−1)} wval u 1)_p`,
`B j = (∑_{u ∈ dP (j−1)} wval u (−1))_q` satisfy each of the twenty formulas of `coeffs_four`
(`c₁`, `c₂`, `c₃` at the needed harmonics and `a₁, …, b₄`), with `K_{g,h} = G.K g h`.

Scope.
* Generic graded data over all harmonics (`CoupledUnboundedLimits.IData`) with kernels supported
  on `|h| ≤ L`, `L ≥ 3`, and the stated supports of the grades `0`, `1`, `2`; no `ν ≠ 0` and no
  summability hypothesis (finitely many harmonics).
* The words are evaluated through their own recursion (`wordSum_pruned_rec`), which is matched
  with the truncation's graded recursion (`wordSum_trunc`) and then with `coeffs_four`; it does
  not use `IData.cG`, the word tails of `CoupledWordSeries` or
  `CoupledFourthSeries.aG_four_series`.
* Generic mathematics; no model family.

Source: `CoupledWordCollected.wordSum_trunc`, `CoupledFourthExplicit.coeffs_four`
(`theorem/ParametricResonance/CoupledWordCollected.lean`,
`theorem/ParametricResonance/CoupledFourthExplicit.lean`).

Results.
* `words_four_explicit` — the pruned word sums satisfy the explicit formulas of `coeffs_four`.

Corrections.
None: a consistency check of two descriptions of the same coefficients.

Family and connection conclusions.
None: algebra of the harmonic recursion of linear periodic systems.
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledWordFourthCheck

open Matrix Complex Finset
open BlockThirdOrderClosedForm (HData c0 cj)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledUnboundedLimits (IData)
open CoupledWordCollected (cP dP wvSum wordSum_trunc)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- A grade supported on `|h| ≤ r ≤ L` acts on the truncation `|h| ≤ L` through `|h| ≤ r`. -/
@[tmio T, powerlib_foundation] private theorem linG_trunc_supp (G : IData Y) {L r : ℕ}
    (hr : r ≤ L) (g : ℕ) (hs : ∀ h : ℤ, G.K g h ≠ 0 → |h| ≤ r) (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (m : ℤ) : (G.trunc L).linG g c m = ∑ h ∈ hR r, G.K g h *ᵥ c (m - 2 * h) := by
  show ∑ h ∈ hR L, G.K g h *ᵥ c (m - 2 * h) = _
  symm
  refine Finset.sum_subset (fun h hh => ?_) (fun h _ hh => ?_)
  · simp only [hR, Finset.mem_Icc] at hh ⊢; omega
  · by_contra hne
    have := hs h (fun e => hne (by rw [e, Matrix.zero_mulVec]))
    simp only [hR, Finset.mem_Icc] at hh
    rw [abs_le] at this
    omega

/-- **The pruned word sums to fourth order satisfy the explicit formulas** of
`CoupledFourthExplicit.coeffs_four` (module docstring), with `C n m = ∑_{w ∈ cP n} wval w m`,
`A j = (∑_{u ∈ dP (j−1)} wval u 1)_p`, `B j = (∑_{u ∈ dP (j−1)} wval u (−1))_q`,
`K = G.K`, `e = e_p`. -/
@[tmio T, powerlib_foundation] theorem words_four_explicit (G : IData Y) (L : ℕ) (hL : 3 ≤ L)
    (hfin : ∀ g h, h ∉ hR L → G.K g h = 0) (h0 : ∀ h : ℤ, G.K 0 h ≠ 0 → |h| ≤ 1)
    (h1 : ∀ h : ℤ, G.K 1 h ≠ 0 → |h| ≤ 2) (h2 : ∀ h : ℤ, G.K 2 h ≠ 0 → |h| ≤ 3) :
    let e : Fin 2 ⊕ Y → ℂ := Pi.single (Sum.inl 0) 1
    let C : ℕ → ℤ → Fin 2 ⊕ Y → ℂ := fun n m => wvSum G (cP n) m
    let A : ℕ → ℂ := fun j => wvSum G (dP (j - 1)) 1 (Sum.inl 0)
    let B : ℕ → ℂ := fun j => wvSum G (dP (j - 1)) (-1) (Sum.inl 1)
    let K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ := G.K
    C 1 3 = G.base.solve 3 (K 0 1 *ᵥ e) ∧ C 1 1 = G.base.solve 1 (K 0 0 *ᵥ e) ∧
    C 1 (-1) = G.base.solve (-1) (K 0 (-1) *ᵥ e) ∧
    A 1 = (K 0 0 *ᵥ e) (Sum.inl 0) ∧ B 1 = (K 0 (-1) *ᵥ e) (Sum.inl 1) ∧
    C 2 5 = G.base.solve 5 (K 0 1 *ᵥ C 1 3 + K 1 2 *ᵥ e) ∧
    C 2 3 = G.base.solve 3 (K 0 1 *ᵥ C 1 1 + K 0 0 *ᵥ C 1 3 + K 1 1 *ᵥ e -
      A 1 • C 1 3) ∧
    C 2 1 = G.base.solve 1 (K 0 1 *ᵥ C 1 (-1) + K 0 0 *ᵥ C 1 1 + K 0 (-1) *ᵥ C 1 3 +
      K 1 0 *ᵥ e - A 1 • C 1 1 - B 1 • cj (C 1 (-1))) ∧
    C 2 (-1) = G.base.solve (-1) (K 0 0 *ᵥ C 1 (-1) + K 0 (-1) *ᵥ C 1 1 + K 1 (-1) *ᵥ e -
      A 1 • C 1 (-1) - B 1 • cj (C 1 1)) ∧
    C 2 (-3) = G.base.solve (-3) (K 0 (-1) *ᵥ C 1 (-1) + K 1 (-2) *ᵥ e -
      B 1 • cj (C 1 3)) ∧
    A 2 = (K 0 1 *ᵥ C 1 (-1) + K 0 0 *ᵥ C 1 1 + K 0 (-1) *ᵥ C 1 3 + K 1 0 *ᵥ e) (Sum.inl 0) ∧
    B 2 = (K 0 0 *ᵥ C 1 (-1) + K 0 (-1) *ᵥ C 1 1 + K 1 (-1) *ᵥ e) (Sum.inl 1) ∧
    A 3 = (K 0 1 *ᵥ C 2 (-1) + K 0 0 *ᵥ C 2 1 + K 0 (-1) *ᵥ C 2 3 + K 1 1 *ᵥ C 1 (-1) +
      K 1 0 *ᵥ C 1 1 + K 1 (-1) *ᵥ C 1 3 + K 2 0 *ᵥ e) (Sum.inl 0) ∧
    B 3 = (K 0 1 *ᵥ C 2 (-3) + K 0 0 *ᵥ C 2 (-1) + K 0 (-1) *ᵥ C 2 1 + K 1 0 *ᵥ C 1 (-1) +
      K 1 (-1) *ᵥ C 1 1 + K 1 (-2) *ᵥ C 1 3 + K 2 (-1) *ᵥ e) (Sum.inl 1) ∧
    C 3 3 = G.base.solve 3 (K 0 0 *ᵥ C 2 3 + K 0 1 *ᵥ C 2 1 + K 0 (-1) *ᵥ C 2 5 +
      K 1 0 *ᵥ C 1 3 + K 1 1 *ᵥ C 1 1 + K 1 2 *ᵥ C 1 (-1) + K 2 1 *ᵥ e - A 1 • C 2 3 -
      B 1 • cj (C 2 (-3)) - A 2 • C 1 3) ∧
    C 3 1 = G.base.solve 1 (K 0 0 *ᵥ C 2 1 + K 0 1 *ᵥ C 2 (-1) + K 0 (-1) *ᵥ C 2 3 +
      K 1 0 *ᵥ C 1 1 + K 1 1 *ᵥ C 1 (-1) + K 1 (-1) *ᵥ C 1 3 + K 2 0 *ᵥ e - A 1 • C 2 1 -
      B 1 • cj (C 2 (-1)) - A 2 • C 1 1 - B 2 • cj (C 1 (-1))) ∧
    C 3 (-1) = G.base.solve (-1) (K 0 0 *ᵥ C 2 (-1) + K 0 1 *ᵥ C 2 (-3) +
      K 0 (-1) *ᵥ C 2 1 + K 1 0 *ᵥ C 1 (-1) + K 1 (-1) *ᵥ C 1 1 + K 1 (-2) *ᵥ C 1 3 +
      K 2 (-1) *ᵥ e - A 1 • C 2 (-1) - B 1 • cj (C 2 1) - A 2 • C 1 (-1) -
      B 2 • cj (C 1 1)) ∧
    C 3 (-3) = G.base.solve (-3) (K 0 0 *ᵥ C 2 (-3) + K 0 (-1) *ᵥ C 2 (-1) +
      K 1 (-1) *ᵥ C 1 (-1) + K 1 (-2) *ᵥ C 1 1 + K 2 (-2) *ᵥ e - A 1 • C 2 (-3) -
      B 1 • cj (C 2 3) - B 2 • cj (C 1 3)) ∧
    A 4 = (K 0 0 *ᵥ C 3 1 + K 0 1 *ᵥ C 3 (-1) + K 0 (-1) *ᵥ C 3 3 + K 1 0 *ᵥ C 2 1 +
      K 1 1 *ᵥ C 2 (-1) + K 1 (-1) *ᵥ C 2 3 + K 1 2 *ᵥ C 2 (-3) + K 1 (-2) *ᵥ C 2 5 +
      K 2 0 *ᵥ C 1 1 + K 2 1 *ᵥ C 1 (-1) + K 2 (-1) *ᵥ C 1 3 + (K 3 0 *ᵥ e)) (Sum.inl 0) ∧
    B 4 = (K 0 0 *ᵥ C 3 (-1) + K 0 1 *ᵥ C 3 (-3) + K 0 (-1) *ᵥ C 3 1 + K 1 0 *ᵥ C 2 (-1) +
      K 1 1 *ᵥ C 2 (-3) + K 1 (-1) *ᵥ C 2 1 + K 1 (-2) *ᵥ C 2 3 + K 2 0 *ᵥ C 1 (-1) +
      K 2 (-1) *ᵥ C 1 1 + K 2 (-2) *ᵥ C 1 3 + (K 3 (-1) *ᵥ e)) (Sum.inl 1) := by
  have hR1 : hR 1 = {0, 1, -1} := by
    ext h; simp only [hR, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR2 : hR 2 = {0, 1, -1, 2, -2} := by
    ext h; simp only [hR, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR3 : hR 3 = {0, 1, -1, 2, -2, 3, -3} := by
    ext h; simp only [hR, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have l0 : ∀ c m, (G.trunc L).linG 0 c m =
      G.K 0 0 *ᵥ c m + G.K 0 1 *ᵥ c (m - 2) + G.K 0 (-1) *ᵥ c (m + 2) := by
    intro c m
    rw [linG_trunc_supp G (r := 1) (by omega) 0 h0, hR1]
    simp only [Finset.sum_insert (show ¬((0 : ℤ) ∈ ({1, -1} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((1 : ℤ) ∈ ({-1} : Finset ℤ)) by decide), Finset.sum_singleton]
    simp only [mul_zero, sub_zero, mul_one, mul_neg, sub_neg_eq_add]
    abel
  have l1 : ∀ c m, (G.trunc L).linG 1 c m = G.K 1 0 *ᵥ c m + G.K 1 1 *ᵥ c (m - 2) +
      G.K 1 (-1) *ᵥ c (m + 2) + G.K 1 2 *ᵥ c (m - 4) + G.K 1 (-2) *ᵥ c (m + 4) := by
    intro c m
    rw [linG_trunc_supp G (r := 2) (by omega) 1 h1, hR2]
    simp only [Finset.sum_insert (show ¬((0 : ℤ) ∈ ({1, -1, 2, -2} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((1 : ℤ) ∈ ({-1, 2, -2} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((-1 : ℤ) ∈ ({2, -2} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((2 : ℤ) ∈ ({-2} : Finset ℤ)) by decide),
      Finset.sum_singleton]
    simp only [mul_zero, sub_zero, mul_one, mul_neg, sub_neg_eq_add]
    norm_num
    abel
  have l2 : ∀ c m, (G.trunc L).linG 2 c m = G.K 2 0 *ᵥ c m + G.K 2 1 *ᵥ c (m - 2) +
      G.K 2 (-1) *ᵥ c (m + 2) + G.K 2 2 *ᵥ c (m - 4) + G.K 2 (-2) *ᵥ c (m + 4) +
      G.K 2 3 *ᵥ c (m - 6) + G.K 2 (-3) *ᵥ c (m + 6) := by
    intro c m
    rw [linG_trunc_supp G (r := 3) (by omega) 2 h2, hR3]
    simp only [
      Finset.sum_insert (show ¬((0 : ℤ) ∈ ({1, -1, 2, -2, 3, -3} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((1 : ℤ) ∈ ({-1, 2, -2, 3, -3} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((-1 : ℤ) ∈ ({2, -2, 3, -3} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((2 : ℤ) ∈ ({-2, 3, -3} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((-2 : ℤ) ∈ ({3, -3} : Finset ℤ)) by decide),
      Finset.sum_insert (show ¬((3 : ℤ) ∈ ({-3} : Finset ℤ)) by decide),
      Finset.sum_singleton]
    simp only [mul_zero, sub_zero, mul_one, mul_neg, sub_neg_eq_add]
    norm_num
    abel
  have h3a : (G.trunc L).linG 3 c0 1 = G.K 3 0 *ᵥ Pi.single (Sum.inl 0) 1 := by
    show ∑ h ∈ hR L, G.K 3 h *ᵥ (c0 (1 - 2 * h) : Fin 2 ⊕ Y → ℂ) = _
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [c0]
    · intro h _ hh
      rw [BlockThirdOrderClosedForm.c0_ne (show 1 - 2 * h ≠ 1 by omega), Matrix.mulVec_zero]
    · intro hh
      exact absurd (by simp [hR]) hh
  have h3b : (G.trunc L).linG 3 c0 (-1) = G.K 3 (-1) *ᵥ Pi.single (Sum.inl 0) 1 := by
    show ∑ h ∈ hR L, G.K 3 h *ᵥ (c0 (-1 - 2 * h) : Fin 2 ⊕ Y → ℂ) = _
    rw [Finset.sum_eq_single (-1 : ℤ)]
    · simp [c0]
    · intro h _ hh
      rw [BlockThirdOrderClosedForm.c0_ne (show -1 - 2 * h ≠ 1 by omega), Matrix.mulVec_zero]
    · intro hh
      exact absurd (by simp only [hR, Finset.mem_Icc]; omega) hh
  have key := CoupledFourthExplicit.coeffs_four (G.trunc L) (G.K 0 0) (G.K 0 1) (G.K 0 (-1))
    (G.K 1 0) (G.K 1 1) (G.K 1 (-1)) (G.K 1 2) (G.K 1 (-2)) (G.K 2 0) (G.K 2 1) (G.K 2 (-1))
    (G.K 2 2) (G.K 2 (-2)) (G.K 2 3) (G.K 2 (-3)) _ _ l0 l1 l2 h3a h3b
  have hC : ∀ n m, (G.trunc L).cG n m = wvSum G (cP n) m := fun n m =>
    ((wordSum_trunc G L hfin n).1 m).symm
  have ha1 : (G.trunc L).aG 1 = wvSum G (dP 0) 1 (Sum.inl 0) := (wordSum_trunc G L hfin 0).2.1
  have ha2 : (G.trunc L).aG 2 = wvSum G (dP 1) 1 (Sum.inl 0) := (wordSum_trunc G L hfin 1).2.1
  have ha3 : (G.trunc L).aG 3 = wvSum G (dP 2) 1 (Sum.inl 0) := (wordSum_trunc G L hfin 2).2.1
  have ha4 : (G.trunc L).aG 4 = wvSum G (dP 3) 1 (Sum.inl 0) := (wordSum_trunc G L hfin 3).2.1
  have hb1 : (G.trunc L).bG 1 = wvSum G (dP 0) (-1) (Sum.inl 1) :=
    (wordSum_trunc G L hfin 0).2.2
  have hb2 : (G.trunc L).bG 2 = wvSum G (dP 1) (-1) (Sum.inl 1) :=
    (wordSum_trunc G L hfin 1).2.2
  have hb3 : (G.trunc L).bG 3 = wvSum G (dP 2) (-1) (Sum.inl 1) :=
    (wordSum_trunc G L hfin 2).2.2
  have hb4 : (G.trunc L).bG 4 = wvSum G (dP 3) (-1) (Sum.inl 1) :=
    (wordSum_trunc G L hfin 3).2.2
  have hbase : (G.trunc L).base = G.base := rfl
  dsimp only at key
  simp only [hC, ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hbase] at key
  intro e C A B K
  exact key

end powerlib.ParametricResonance.CoupledWordFourthCheck
