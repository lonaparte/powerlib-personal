import theorem.Periodic.PeriodMapJet

/-! # Truncated compositions of expansions and the expansion of a section crossing

A map known to order `N` composed with a map known to order `N` is known to order `N`, with the
coefficients of Mathlib's formal composition `q ∘ p` (`FormalMultilinearSeries.comp`): for
`‖e‖ ≤ 1` the partial sum of order `N` of `q` at `∑_{1 ≤ i ≤ N} p_i(e, …, e)` is
`∑_{j ≤ N} (q ∘ p)_j(e, …, e)` up to `compRem q p N ‖e‖^{N+1}` (`norm_partialSum_comp_sub_le`, from
`FormalMultilinearSeries.comp_partialSum`), and the partial sums are Lipschitz with their linear
principal part (`norm_partialSum_sub_sub_le`).

On this rests the expansion of an implicitly defined crossing. Let `h` be a series on `E × ℝ` (a
state displacement `u` and a time correction `s`) with `h₁(0, s) = s v`, `ℓ` a section functional
with `ℓ(v) ≠ 0`, and let `P(e) = h(u(e), σ(e)) + O(‖e‖^{N+1})` lie on `ℓ(P(e) − h₀) = 0`, where `u`
has the jet `U` to order `N` and `σ = O(‖e‖)`. Then the crossing time `σ` and the crossing point
`P` have expansions of order `N` whose coefficients solve the section equation order by order:
`S_{k+1} = −ℓ(W_{k+1})/ℓ(v)`, `W_{k+1}` the composite coefficient of order `k + 1` of `h` along
`(U, S_1, …, S_k, 0, …)` (`secJet`, `returnJet`), and `X_j = (h ∘ (U, S))_j` (`crossJet`), with
`ℓ(X_j) = 0` (`ell_crossJet`): `implicit_jet`. Only the single block of a composition reads the
top coefficient (`comp_sub_comp`), so `S_{k+1}` enters the order `k + 1` through `h₁` alone. For
the Poincaré map of a periodic orbit (`theorem/Periodic/PoincareMapJet.lean`) `u` is the
displacement of the period map, `σ` the correction of the return time and `h` the section series.

Scope.
* Real normed spaces; the expansions are `O(‖e‖^{N+1})` as `e → 0` (`Asymptotics.IsBigO` at
  `𝓝 0`); the constant of the truncated composition is explicit (`compRem`).
* The coefficients are continuous multilinear maps (`FormalMultilinearSeries`), not necessarily
  symmetric; only their values on the diagonal enter the expansions.
* The section is the hyperplane `ℓ = 0` of one functional; the crossing time is scalar.
* Generic mathematics; no model family.

Source: the composition of formal multilinear series (Mathlib
`FormalMultilinearSeries.comp_partialSum`); the implicit function theorem solved order by order
(Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4: the Taylor coefficients of a
Poincaré map through those of the return time); the open item of
`theorem/Periodic/AndronovWittCritical.lean` (Scope: deriving the Taylor expansion of `Π` from that
of the flow "needs the second and third derivatives of the implicit return time").

Results.
* Truncated compositions: `norm_diag_le`, `norm_sum_diag_le`, `compRem`, `compRem_nonneg`,
  `norm_partialSum_comp_sub_le`, `fin1_sub`, `norm_partialSum_sub_sub_le`, `comp_congr`,
  `compAlongComposition_single`, `comp_sub_comp`.
* The crossing: `pairSeries`, `pairSeries_apply`, `sum_pairSeries`, `secJet`, `returnJet`,
  `crossJet`, `secJet_of_lt`, `secJet_of_le`, `returnJet_zero`, `returnJet_succ`, `comp_secJet`,
  `crossJet_succ`, `ell_crossJet`, `exists_bound_sub_comp`, **`implicit_jet`**.

Corrections.
None: an extension (the expansion of an implicit crossing to every order).

Family and connection conclusions.
None: static evidence (expansions of maps).
-/

noncomputable section
namespace powerlib.Periodic.ImplicitJet

open Set Function Filter Topology Asymptotics
open scoped Nat

section Series

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A `j`-linear map on the diagonal is of degree `j`: `‖L(e, …, e)‖ ≤ ‖L‖ ‖e‖^j`. -/
@[tmio T, powerlib_foundation] theorem norm_diag_le {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) (e : E) :
    ‖L (fun _ => e)‖ ≤ ‖L‖ * ‖e‖ ^ j := by
  simpa [Finset.prod_const] using L.le_opNorm (fun _ => e)

/-- A sum of coefficients of the orders `1, …, N` is of order one on `‖e‖ ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_sum_diag_le (W : FormalMultilinearSeries ℝ E F)
    (N : ℕ) {e : E} (he1 : ‖e‖ ≤ 1) :
    ‖∑ j ∈ Finset.Icc 1 N, W j (fun _ => e)‖ ≤ (∑ j ∈ Finset.Icc 1 N, ‖W j‖) * ‖e‖ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  exact (norm_diag_le _ e).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (norm_nonneg e) he1 hj1).trans_eq (pow_one _)) (norm_nonneg _))

/-- The constant of the truncation of a composition: the sum of the norms of the composed
coefficients `q_{|c|}(p_{c_1}, …)` of total order above `N` that the composition of the partial sums
produces (`compPartialSumTarget 0 (N + 1) (N + 1)`). -/
def compRem (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F) (N : ℕ) : ℝ :=
  ∑ a ∈ (FormalMultilinearSeries.compPartialSumTarget 0 (N + 1) (N + 1)).filter
    (fun a => ¬ a.1 ≤ N), ‖q.compAlongComposition p a.2‖

@[tmio T, powerlib_foundation] theorem compRem_nonneg (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (N : ℕ) : 0 ≤ compRem q p N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **The truncated composition.** The partial sum of order `N` of `q` at the partial sum
`∑_{1 ≤ i ≤ N} p_i(e, …, e)` is the partial sum of order `N` of the composite series `q ∘ p`
(Mathlib `FormalMultilinearSeries.comp`) up to `compRem q p N ‖e‖^{N+1}` for `‖e‖ ≤ 1`: by
Mathlib's `FormalMultilinearSeries.comp_partialSum`, the difference is the sum of the composed
coefficients of total order above `N`. -/
@[tmio T, powerlib_foundation] theorem norm_partialSum_comp_sub_le
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F) (N : ℕ) {e : E}
    (he : ‖e‖ ≤ 1) :
    ‖q.partialSum (N + 1) (∑ i ∈ Finset.Ico 1 (N + 1), p i (fun _ => e)) -
      ∑ j ∈ Finset.range (N + 1), q.comp p j (fun _ => e)‖ ≤ compRem q p N * ‖e‖ ^ (N + 1) := by
  rw [FormalMultilinearSeries.comp_partialSum]
  set T := FormalMultilinearSeries.compPartialSumTarget 0 (N + 1) (N + 1) with hT
  rw [← Finset.sum_filter_add_sum_filter_not T (fun a => a.1 ≤ N)]
  have hset : T.filter (fun a => a.1 ≤ N) =
      (Finset.range (N + 1)).sigma (fun _ => Finset.univ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true,
      hT, FormalMultilinearSeries.mem_compPartialSumTarget_iff]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h
      refine ⟨⟨Nat.zero_le _, by have := a.2.length_le; omega, fun i => ?_⟩, by omega⟩
      have := a.2.blocksFun_le i
      omega
  have hlow : ∑ a ∈ T.filter (fun a => a.1 ≤ N), q.compAlongComposition p a.2 (fun _ => e) =
      ∑ j ∈ Finset.range (N + 1), q.comp p j (fun _ => e) := by
    rw [hset, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [FormalMultilinearSeries.comp, _root_.sum_apply]
  rw [hlow, add_sub_cancel_left]
  calc ‖∑ a ∈ T.filter (fun a => ¬ a.1 ≤ N), q.compAlongComposition p a.2 (fun _ => e)‖
      ≤ ∑ a ∈ T.filter (fun a => ¬ a.1 ≤ N), ‖q.compAlongComposition p a.2 (fun _ => e)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ T.filter (fun a => ¬ a.1 ≤ N), ‖q.compAlongComposition p a.2‖ * ‖e‖ ^ (N + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h1 : N + 1 ≤ a.1 := by have := (Finset.mem_filter.1 ha).2; omega
        exact (norm_diag_le _ e).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg e) he h1) (norm_nonneg _))
    _ = compRem q p N * ‖e‖ ^ (N + 1) := by rw [compRem, Finset.sum_mul]

/-- A `1`-linear map is linear on constant tuples. -/
@[tmio T, powerlib_foundation] theorem fin1_sub
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => F) G) (a b : F) :
    L (fun _ => a) - L (fun _ => b) = L (fun _ => a - b) := by
  have h := L.toMultilinearMap.map_update_sub (fun _ => a) 0 a b
  have e : ∀ x : F, Function.update (fun _ : Fin 1 => a) 0 x = fun _ => x := fun x => by
    funext i; fin_cases i; rfl
  simp only [e] at h
  exact h.symm

/-- **The partial sums are locally Lipschitz with a linear principal part.** For `‖y‖, ‖y'‖ ≤ 1`
and `M ≥ 2`, `q.partialSum M y − q.partialSum M y' − q₁(y − y')` is bounded by
`(∑_{d < M} d ‖q_d‖) max(‖y‖, ‖y'‖) ‖y − y'‖` (Mathlib
`ContinuousMultilinearMap.norm_image_sub_le` for the terms of order `d ≥ 2`). -/
@[tmio T, powerlib_foundation] theorem norm_partialSum_sub_sub_le
    (q : FormalMultilinearSeries ℝ F G) {M : ℕ} (hM : 2 ≤ M) {y y' : F} (hy : ‖y‖ ≤ 1)
    (hy' : ‖y'‖ ≤ 1) :
    ‖q.partialSum M y - q.partialSum M y' - q 1 (fun _ => y - y')‖ ≤
      (∑ d ∈ Finset.range M, d * ‖q d‖) * max ‖y‖ ‖y'‖ * ‖y - y'‖ := by
  have hsplit : ∀ z : F, q.partialSum M z =
      q 0 (fun _ => z) + q 1 (fun _ => z) + ∑ d ∈ Finset.Ico 2 M, q d (fun _ => z) := fun z => by
    rw [FormalMultilinearSeries.partialSum, ← Finset.sum_range_add_sum_Ico _ hM,
      Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : q 0 (fun _ => y) = q 0 (fun _ => y') := congrArg _ (Subsingleton.elim _ _)
  have hmx : 0 ≤ max ‖y‖ ‖y'‖ := le_max_of_le_left (norm_nonneg _)
  have hmx1 : max ‖y‖ ‖y'‖ ≤ 1 := max_le hy hy'
  rw [hsplit, hsplit, h0]
  have e1 : q 0 (fun _ => y') + q 1 (fun _ => y) + ∑ d ∈ Finset.Ico 2 M, q d (fun _ => y) -
      (q 0 (fun _ => y') + q 1 (fun _ => y') + ∑ d ∈ Finset.Ico 2 M, q d (fun _ => y')) -
      q 1 (fun _ => y - y') =
      ∑ d ∈ Finset.Ico 2 M, (q d (fun _ => y) - q d (fun _ => y')) := by
    rw [Finset.sum_sub_distrib, ← fin1_sub]; abel
  rw [e1]
  have hterm : ∀ d ∈ Finset.Ico 2 M, ‖q d (fun _ => y) - q d (fun _ => y')‖ ≤
      d * ‖q d‖ * max ‖y‖ ‖y'‖ * ‖y - y'‖ := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Ico.1 hd).1
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have h := (q d).norm_image_sub_le (fun _ => y) (fun _ => y')
    rw [pi_norm_const, pi_norm_const, Fintype.card_fin] at h
    have hsub : ‖(fun _ : Fin d => y) - (fun _ => y')‖ = ‖y - y'‖ := by
      rw [show (fun _ : Fin d => y) - (fun _ => y') = fun _ => y - y' from rfl, pi_norm_const]
    rw [hsub] at h
    have hp : max ‖y‖ ‖y'‖ ^ (d - 1) ≤ max ‖y‖ ‖y'‖ := by
      calc max ‖y‖ ‖y'‖ ^ (d - 1) ≤ max ‖y‖ ‖y'‖ ^ 1 :=
            pow_le_pow_of_le_one hmx hmx1 (by omega)
        _ = max ‖y‖ ‖y'‖ := pow_one _
    calc ‖q d (fun _ => y) - q d (fun _ => y')‖
        ≤ ‖q d‖ * d * max ‖y‖ ‖y'‖ ^ (d - 1) * ‖y - y'‖ := h
      _ ≤ ‖q d‖ * d * max ‖y‖ ‖y'‖ * ‖y - y'‖ := by gcongr
      _ = d * ‖q d‖ * max ‖y‖ ‖y'‖ * ‖y - y'‖ := by ring
  calc ‖∑ d ∈ Finset.Ico 2 M, (q d (fun _ => y) - q d (fun _ => y'))‖
      ≤ ∑ d ∈ Finset.Ico 2 M, ‖q d (fun _ => y) - q d (fun _ => y')‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Ico 2 M, d * ‖q d‖ * max ‖y‖ ‖y'‖ * ‖y - y'‖ := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Finset.range M, d * ‖q d‖ * max ‖y‖ ‖y'‖ * ‖y - y'‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
          simp only [Finset.mem_Ico] at hd; simp only [Finset.mem_range]; omega)
          (fun d _ _ => by positivity)
    _ = (∑ d ∈ Finset.range M, d * ‖q d‖) * max ‖y‖ ‖y'‖ * ‖y - y'‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- The composite coefficient of order `j` reads the coefficients of orders `1, …, j` only. -/
@[tmio T, powerlib_foundation] theorem comp_congr (q : FormalMultilinearSeries ℝ F G)
    {p p' : FormalMultilinearSeries ℝ E F} {j : ℕ} (h : ∀ i, 1 ≤ i → i ≤ j → p i = p' i) :
    q.comp p j = q.comp p' j := by
  refine Finset.sum_congr rfl fun c _ => ?_
  refine ContinuousMultilinearMap.ext fun m => ?_
  simp only [FormalMultilinearSeries.compAlongComposition_apply]
  congr 1
  funext i
  simp only [FormalMultilinearSeries.applyComposition]
  rw [h _ (c.one_le_blocksFun i) (c.blocksFun_le i)]

/-- The composition along the single block: `q₁(p_j(m))`. -/
@[tmio T, powerlib_foundation] theorem compAlongComposition_single
    (q : FormalMultilinearSeries ℝ F G) (p : FormalMultilinearSeries ℝ E F) {j : ℕ} (hj : 0 < j)
    (m : Fin j → E) :
    q.compAlongComposition p (Composition.single j hj) m = q 1 (fun _ => p j m) := by
  rw [FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.applyComposition_single]
  exact q.congr (Composition.single_length hj) fun _ _ _ => rfl

/-- **Only the single block reads the top coefficient.** If `p` and `p'` agree at the orders
`1, …, j − 1`, the composite coefficients of order `j ≥ 1` differ by
`q₁(p_j(m)) − q₁(p'_j(m))`: every composition of `j` into at least two blocks has blocks below
`j` (`PeriodMapJet.blocksFun_lt`). -/
@[tmio T, powerlib_foundation] theorem comp_sub_comp (q : FormalMultilinearSeries ℝ F G)
    {p p' : FormalMultilinearSeries ℝ E F} {j : ℕ} (hj : 0 < j)
    (h : ∀ i, 1 ≤ i → i < j → p i = p' i) (m : Fin j → E) :
    q.comp p j m - q.comp p' j m = q 1 (fun _ => p j m) - q 1 (fun _ => p' j m) := by
  have key : ∀ c : Composition j, c ≠ Composition.single j hj →
      q.compAlongComposition p c m = q.compAlongComposition p' c m := by
    intro c hc
    have hc2 : 2 ≤ c.length := by
      have h1 := c.length_pos_of_pos hj
      have h2 : c.length ≠ 1 := fun h' => hc ((Composition.eq_single_iff_length hj).2 h')
      omega
    simp only [FormalMultilinearSeries.compAlongComposition_apply]
    congr 1
    funext i
    simp only [FormalMultilinearSeries.applyComposition]
    rw [h _ (c.one_le_blocksFun i) (PeriodMapJet.blocksFun_lt hc2 i)]
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.single j hj)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.single j hj)),
    Finset.sum_congr rfl (fun c hc => key c (Finset.ne_of_mem_erase hc)),
    compAlongComposition_single, compAlongComposition_single]
  abel

end Series

section Implicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The series of a pair `(u(e), σ(e))`: `(U_i, S_i)`. -/
def pairSeries (U : FormalMultilinearSeries ℝ E E) (S : FormalMultilinearSeries ℝ E ℝ) :
    FormalMultilinearSeries ℝ E (E × ℝ) := fun i => (U i).prod (S i)

@[tmio T, powerlib_foundation] theorem pairSeries_apply (U : FormalMultilinearSeries ℝ E E)
    (S : FormalMultilinearSeries ℝ E ℝ) (i : ℕ) (m : Fin i → E) :
    pairSeries U S i m = (U i m, S i m) := rfl

@[tmio T, powerlib_foundation] theorem sum_pairSeries (U : FormalMultilinearSeries ℝ E E)
    (S : FormalMultilinearSeries ℝ E ℝ) (N : ℕ) (e : E) :
    ∑ i ∈ Finset.Ico 1 (N + 1), pairSeries U S i (fun _ => e) =
      (∑ i ∈ Finset.Icc 1 N, U i (fun _ => e), ∑ i ∈ Finset.Icc 1 N, S i (fun _ => e)) := by
  rw [Finset.Ico_add_one_right_eq_Icc]
  ext <;> simp [pairSeries_apply, Prod.fst_sum, Prod.snd_sum]

/-- **The jet of the crossing time, order by order.** For a map `h(u, s)` of the state and the
time correction (a series on `E × ℝ`), the jet `U` of the state and a section functional `ℓ`
with `ℓ(v) ≠ 0` for the velocity `v = ∂ₛh(0, 0)`: `secJet … k` holds the coefficients
`S_1, …, S_k` of the crossing time and `0` above `k`; the next one is
`S_{k+1} = −ℓ(W_{k+1})/ℓ(v)`, `W_{k+1}` the composite coefficient of order `k + 1` of `h` along
`(U, S_1, …, S_k, 0, …)`, so that the crossing stays on `ℓ = 0` at the order `k + 1`. -/
def secJet (h : FormalMultilinearSeries ℝ (E × ℝ) E) (U : FormalMultilinearSeries ℝ E E)
    (ℓ : E →L[ℝ] ℝ) (v : E) : ℕ → FormalMultilinearSeries ℝ E ℝ
  | 0 => 0
  | k + 1 => Function.update (secJet h U ℓ v k) (k + 1)
      (-(ℓ v)⁻¹ • ℓ.compContinuousMultilinearMap (h.comp (pairSeries U (secJet h U ℓ v k)) (k + 1)))

/-- The coefficients of the crossing time: `returnJet … j = S_j`. -/
def returnJet (h : FormalMultilinearSeries ℝ (E × ℝ) E) (U : FormalMultilinearSeries ℝ E E)
    (ℓ : E →L[ℝ] ℝ) (v : E) : FormalMultilinearSeries ℝ E ℝ :=
  fun j => secJet h U ℓ v j j

/-- The coefficients of the crossing point: `crossJet … j` is the composite coefficient of
order `j` of `h` along `(U, S)`. -/
def crossJet (h : FormalMultilinearSeries ℝ (E × ℝ) E) (U : FormalMultilinearSeries ℝ E E)
    (ℓ : E →L[ℝ] ℝ) (v : E) : FormalMultilinearSeries ℝ E E :=
  fun j => h.comp (pairSeries U (secJet h U ℓ v j)) j

variable (h : FormalMultilinearSeries ℝ (E × ℝ) E) (U : FormalMultilinearSeries ℝ E E)
  (ℓ : E →L[ℝ] ℝ) (v : E)

@[tmio T, powerlib_foundation] theorem secJet_of_lt :
    ∀ {k j : ℕ}, k < j → secJet h U ℓ v k j = 0
  | 0, _, _ => rfl
  | k + 1, j, hkj => by
    exact (Function.update_of_ne (by omega) _ _).trans (secJet_of_lt (by omega))

@[tmio T, powerlib_foundation] theorem secJet_of_le :
    ∀ {k j : ℕ}, j ≤ k → secJet h U ℓ v k j = returnJet h U ℓ v j
  | 0, j, hj => by obtain rfl : j = 0 := by omega
                   rfl
  | k + 1, j, hj => by
    rcases eq_or_ne j (k + 1) with rfl | hne
    · rfl
    · exact (Function.update_of_ne hne _ _).trans (secJet_of_le (by omega))

@[tmio T, powerlib_foundation] theorem returnJet_zero : returnJet h U ℓ v 0 = 0 := rfl

/-- `S_{k+1} = −ℓ(W_{k+1})/ℓ(v)`. -/
@[tmio T, powerlib_foundation] theorem returnJet_succ (k : ℕ) :
    returnJet h U ℓ v (k + 1) = -(ℓ v)⁻¹ •
      ℓ.compContinuousMultilinearMap (h.comp (pairSeries U (secJet h U ℓ v k)) (k + 1)) := by
  exact Function.update_self _ _ _

/-- Along the truncation `(U, S_1, …, S_k, 0, …)` the composite coefficients of the orders
`j ≤ k` are those of the crossing point. -/
@[tmio T, powerlib_foundation] theorem comp_secJet {k j : ℕ} (hj : j ≤ k) :
    h.comp (pairSeries U (secJet h U ℓ v k)) j = crossJet h U ℓ v j :=
  comp_congr h fun i _ hi => by
    show (U i).prod _ = (U i).prod _
    rw [secJet_of_le h U ℓ v (hi.trans hj), secJet_of_le h U ℓ v hi]

/-- `W_{k+1} + S_{k+1} v`: the crossing point at the order `k + 1`, for `h₁(0, s) = s v`. -/
@[tmio T, powerlib_foundation] theorem crossJet_succ
    (hh1 : ∀ s : ℝ, h 1 (fun _ => ((0 : E), s)) = s • v) (k : ℕ) (m : Fin (k + 1) → E) :
    crossJet h U ℓ v (k + 1) m =
      h.comp (pairSeries U (secJet h U ℓ v k)) (k + 1) m + returnJet h U ℓ v (k + 1) m • v := by
  have hd := comp_sub_comp h (p := pairSeries U (secJet h U ℓ v (k + 1)))
    (p' := pairSeries U (secJet h U ℓ v k)) (Nat.succ_pos k) (fun i _ hi => by
      show (U i).prod _ = (U i).prod _
      rw [secJet_of_le h U ℓ v (show i ≤ k + 1 by omega),
        secJet_of_le h U ℓ v (show i ≤ k by omega)]) m
  rw [fin1_sub, pairSeries_apply, pairSeries_apply, secJet_of_lt h U ℓ v (Nat.lt_succ_self k),
    _root_.zero_apply, Prod.mk_sub_mk, sub_self, sub_zero,
    secJet_of_le h U ℓ v le_rfl, hh1] at hd
  rw [crossJet, ← hd]
  abel

/-- **The crossing point stays on the section**: `ℓ(crossJet j) = 0` for `j ≥ 1`. -/
@[tmio T, powerlib_foundation] theorem ell_crossJet (hv : ℓ v ≠ 0)
    (hh1 : ∀ s : ℝ, h 1 (fun _ => ((0 : E), s)) = s • v) {j : ℕ} (hj : 1 ≤ j) (m : Fin j → E) :
    ℓ (crossJet h U ℓ v j m) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [crossJet_succ h U ℓ v hh1, map_add, map_smul, returnJet_succ,
    _root_.smul_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

omit [NormedSpace ℝ E] in
/-- Five-term triangle inequality in the grouping used below. -/
@[tmio T, powerlib_foundation] private theorem norm_add_five_le {X₁ X₂ X₃ X₄ X₅ : E}
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : ‖X₁‖ ≤ a₁) (h₂ : ‖X₂‖ ≤ a₂) (h₃ : ‖X₃‖ ≤ a₃) (h₄ : ‖X₄‖ ≤ a₄)
    (h₅ : ‖X₅‖ ≤ a₅) : ‖X₁ + (X₂ + X₃) + X₄ + X₅‖ ≤ a₁ + (a₂ + a₃) + a₄ + a₅ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃)))) h₄)) h₅)

/-- **The expansion of a section crossing along a truncation of the crossing time.** Let
`P(e) = h(u(e), σ(e)) + O(‖e‖^{N+1})` for the partial sum of order `N` of `h`, where `u` has the
jet `U` to order `N`, `σ = O(‖e‖)` and `h₁(0, s) = s v`. Then for every scalar series `S`, with
`S(e) = ∑_{1 ≤ j ≤ N} S_j(e, …, e)`,
`P(e) − h₀ − (σ(e) − S(e)) v − ∑_{1 ≤ j ≤ N} (h ∘ (U, S))_j(e, …, e)` is bounded by
`C (‖e‖ |σ(e) − S(e)| + ‖e‖^{N+1})` near `0`: the truncated composition
(`norm_partialSum_comp_sub_le`) and the Lipschitz bounds of the partial sums
(`norm_partialSum_sub_sub_le`). -/
@[tmio T, powerlib_foundation] theorem exists_bound_sub_comp
    (hh1 : ∀ s : ℝ, h 1 (fun _ => ((0 : E), s)) = s • v) {N : ℕ} (hN : 1 ≤ N)
    (S : FormalMultilinearSeries ℝ E ℝ) {P u : E → E} {σ : E → ℝ}
    (hP : (fun e => P e - h.partialSum (N + 1) (u e, σ e)) =O[𝓝 0] fun e => ‖e‖ ^ (N + 1))
    (hu : (fun e => u e - ∑ j ∈ Finset.Icc 1 N, U j (fun _ => e)) =O[𝓝 0]
      fun e => ‖e‖ ^ (N + 1))
    (hσ : σ =O[𝓝 0] fun e => ‖e‖) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ e in 𝓝 0, ‖P e - h 0 (fun _ => 0) -
      (σ e - ∑ j ∈ Finset.Icc 1 N, S j (fun _ => e)) • v -
      ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U S) j (fun _ => e)‖ ≤
        C * (‖e‖ * |σ e - ∑ j ∈ Finset.Icc 1 N, S j (fun _ => e)| + ‖e‖ ^ (N + 1)) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := hP.exists_pos
  obtain ⟨c₂, hc₂, hb₂⟩ := hu.exists_pos
  obtain ⟨c₃, hc₃, hb₃⟩ := hσ.exists_pos
  set A := ∑ j ∈ Finset.Icc 1 N, ‖U j‖ with hA
  set B := ∑ j ∈ Finset.Icc 1 N, ‖S j‖ with hB
  set Ch := ∑ d ∈ Finset.range (N + 1), d * ‖h d‖ with hCh
  set R := compRem h (pairSeries U S) N with hR
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCh0 : 0 ≤ Ch := Finset.sum_nonneg fun _ _ => by positivity
  have hR0 : 0 ≤ R := compRem_nonneg _ _ _
  set ρ := 1 / (A + B + c₂ + c₃ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨c₁ + (Ch + ‖h 1‖) * c₂ + R + Ch * (A + B + c₃), add_nonneg (add_nonneg (add_nonneg
    hc₁.le (mul_nonneg (add_nonneg hCh0 (norm_nonneg _)) hc₂.le)) hR0)
    (mul_nonneg hCh0 (by linarith)), ?_⟩
  filter_upwards [hb₁.bound, hb₂.bound, hb₃.bound, Metric.ball_mem_nhds (0 : E) hρ0] with
    e h1 h2 h3 h4
  rw [mem_ball_zero_iff] at h4
  rw [norm_pow, norm_norm] at h1 h2
  rw [norm_norm, Real.norm_eq_abs] at h3
  have hD : 0 < A + B + c₂ + c₃ + 1 := by positivity
  have he1 : ‖e‖ ≤ 1 := by
    have : ρ ≤ 1 := by rw [hρ, div_le_one hD]; linarith
    linarith
  have heρ : (A + B + c₂ + c₃) * ‖e‖ ≤ 1 := by
    have h5 : (A + B + c₂ + c₃ + 1) * ‖e‖ ≤ 1 := by
      have := h4.le
      rw [hρ, le_div_iff₀ hD] at this
      linarith
    nlinarith [norm_nonneg e]
  have hpow : ‖e‖ ^ (N + 1) ≤ ‖e‖ :=
    (pow_le_pow_of_le_one (norm_nonneg e) he1 (by omega : 1 ≤ N + 1)).trans_eq (pow_one _)
  set UN := ∑ j ∈ Finset.Icc 1 N, U j (fun _ => e) with hUN
  set SN := ∑ j ∈ Finset.Icc 1 N, S j (fun _ => e) with hSN
  have hUNb : ‖UN‖ ≤ A * ‖e‖ := norm_sum_diag_le U N he1
  have hSNb : ‖SN‖ ≤ B * ‖e‖ := norm_sum_diag_le S N he1
  set δ := σ e - SN with hδ
  -- the three points
  have hy'' : ‖(u e, σ e)‖ ≤ 1 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖u e‖ ≤ ‖u e - UN‖ + ‖UN‖ := norm_le_norm_sub_add _ _
        _ ≤ c₂ * ‖e‖ + A * ‖e‖ := add_le_add (h2.trans (mul_le_mul_of_nonneg_left hpow hc₂.le))
            hUNb
        _ ≤ 1 := by nlinarith [norm_nonneg e]
    · simp only [Real.norm_eq_abs]; nlinarith [norm_nonneg e]
  have hy : ‖(UN, σ e)‖ ≤ (A + B + c₃) * ‖e‖ := by
    rw [Prod.norm_def]
    refine max_le (hUNb.trans (by nlinarith [norm_nonneg e])) ?_
    simp only [Real.norm_eq_abs]; nlinarith [norm_nonneg e]
  have hy' : ‖(UN, SN)‖ ≤ (A + B + c₃) * ‖e‖ := by
    rw [Prod.norm_def]
    exact max_le (hUNb.trans (by nlinarith [norm_nonneg e]))
      (hSNb.trans (by nlinarith [norm_nonneg e]))
  have hy1 : ‖(UN, σ e)‖ ≤ 1 := hy.trans (by nlinarith [norm_nonneg e])
  have hy'1 : ‖(UN, SN)‖ ≤ 1 := hy'.trans (by nlinarith [norm_nonneg e])
  have hM : 2 ≤ N + 1 := by omega
  -- the four pieces
  have hd1 : (u e, σ e) - (UN, σ e) = (u e - UN, 0) := by rw [Prod.mk_sub_mk, sub_self]
  have hd2 : (UN, σ e) - (UN, SN) = ((0 : E), δ) := by rw [Prod.mk_sub_mk, sub_self]
  have hn1 : ‖(u e - UN, (0 : ℝ))‖ = ‖u e - UN‖ := by
    rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  have hn2 : ‖((0 : E), δ)‖ = |δ| := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs]; exact max_eq_right (abs_nonneg _)
  have hL1 := norm_partialSum_sub_sub_le h hM hy'' hy1
  rw [hd1, hn1, ← hCh] at hL1
  have hL2 := norm_partialSum_sub_sub_le h hM hy1 hy'1
  rw [hd2, hn2, ← hCh, hh1] at hL2
  have hG := norm_partialSum_comp_sub_le h (pairSeries U S) N he1
  rw [sum_pairSeries, ← hR] at hG
  have hrange : ∑ j ∈ Finset.range (N + 1), h.comp (pairSeries U S) j (fun _ => e) =
      h 0 (fun _ => 0) + ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U S) j (fun _ => e) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1), Finset.Ico_add_one_right_eq_Icc,
      FormalMultilinearSeries.comp_coeff_zero']
  rw [hrange] at hG
  have hlin : ‖h 1 (fun _ => (u e - UN, (0 : ℝ)))‖ ≤ ‖h 1‖ * ‖u e - UN‖ := by
    have := norm_diag_le (h 1) (u e - UN, (0 : ℝ))
    rwa [pow_one, hn1] at this
  have hmax1 : max ‖(u e, σ e)‖ ‖(UN, σ e)‖ ≤ 1 := max_le hy'' hy1
  have hmax2 : max ‖(UN, σ e)‖ ‖(UN, SN)‖ ≤ (A + B + c₃) * ‖e‖ := max_le hy hy'
  have hue : ‖u e - UN‖ ≤ c₂ * ‖e‖ ^ (N + 1) := h2
  have hsplit : P e - h 0 (fun _ => 0) - δ • v -
      ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U S) j (fun _ => e) =
      (P e - h.partialSum (N + 1) (u e, σ e)) +
      ((h.partialSum (N + 1) (u e, σ e) - h.partialSum (N + 1) (UN, σ e) -
          h 1 (fun _ => (u e - UN, (0 : ℝ)))) + h 1 (fun _ => (u e - UN, (0 : ℝ)))) +
      (h.partialSum (N + 1) (UN, σ e) - h.partialSum (N + 1) (UN, SN) - δ • v) +
      (h.partialSum (N + 1) (UN, SN) - (h 0 (fun _ => 0) +
        ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U S) j (fun _ => e))) := by abel
  rw [hsplit]
  have hCh1 : 0 ≤ ‖h 1‖ := norm_nonneg _
  have hδ0 : 0 ≤ ‖e‖ * |δ| := by positivity
  have hp0 : 0 ≤ ‖e‖ ^ (N + 1) := by positivity
  refine (norm_add_five_le h1
    (hL1.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hmax1 hCh0).trans_eq (mul_one _)) hue
      (norm_nonneg _) hCh0))
    (hlin.trans (mul_le_mul_of_nonneg_left hue hCh1))
    (hL2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax2 hCh0)
      (abs_nonneg _))) hG).trans ?_
  have h6 : 0 ≤ Ch * (A + B + c₃) * ‖e‖ ^ (N + 1) :=
    mul_nonneg (mul_nonneg hCh0 (by linarith)) hp0
  have h7 : 0 ≤ (c₁ + (Ch + ‖h 1‖) * c₂ + R) * (‖e‖ * |δ|) :=
    mul_nonneg (add_nonneg (add_nonneg hc₁.le (mul_nonneg (add_nonneg hCh0 hCh1) hc₂.le)) hR0) hδ0
  refine le_of_sub_nonneg ?_
  have key : (c₁ + (Ch + ‖h 1‖) * c₂ + R + Ch * (A + B + c₃)) * (‖e‖ * |δ| + ‖e‖ ^ (N + 1)) -
      (c₁ * ‖e‖ ^ (N + 1) + (Ch * (c₂ * ‖e‖ ^ (N + 1)) + ‖h 1‖ * (c₂ * ‖e‖ ^ (N + 1))) +
        Ch * ((A + B + c₃) * ‖e‖) * |δ| + R * ‖e‖ ^ (N + 1)) =
      Ch * (A + B + c₃) * ‖e‖ ^ (N + 1) + (c₁ + (Ch + ‖h 1‖) * c₂ + R) * (‖e‖ * |δ|) := by ring
  rw [key]
  exact add_nonneg h6 h7

/-- **The expansion of the crossing time and of the crossing point.** Let `P(e)` lie on the
section `ℓ(P(e) − h₀) = 0` near `0` and be `h(u(e), σ(e))` up to `O(‖e‖^{N+1})` (partial sum of
order `N` of a series `h` on `E × ℝ` with `h₁(0, s) = s v`, `ℓ(v) ≠ 0`), where `u` has the jet
`U` to order `N` and `σ = O(‖e‖)`. Then the crossing time and the crossing point have the jets of
the recursion `secJet` to order `N`:
`σ(e) = ∑_{1 ≤ j ≤ N} S_j(e, …, e) + O(‖e‖^{N+1})` and
`P(e) = h₀ + ∑_{1 ≤ j ≤ N} X_j(e, …, e) + O(‖e‖^{N+1})`, `S = returnJet h U ℓ v`,
`X = crossJet h U ℓ v`. The proof is an induction on the order: if `σ − S^{(n)} = O(‖e‖^{n+1})`,
the section condition read at the order `n + 1` gives `ℓ(v) (σ − S^{(n)}) + ℓ(W_{n+1}) =
O(‖e‖^{n+2})` (`exists_bound_sub_comp`; the lower orders vanish by `ell_crossJet`). -/
@[tmio T, powerlib_foundation] theorem implicit_jet (hv : ℓ v ≠ 0)
    (hh1 : ∀ s : ℝ, h 1 (fun _ => ((0 : E), s)) = s • v) {N : ℕ} (hN : 1 ≤ N) {P u : E → E}
    {σ : E → ℝ}
    (hP : (fun e => P e - h.partialSum (N + 1) (u e, σ e)) =O[𝓝 0] fun e => ‖e‖ ^ (N + 1))
    (hu : (fun e => u e - ∑ j ∈ Finset.Icc 1 N, U j (fun _ => e)) =O[𝓝 0]
      fun e => ‖e‖ ^ (N + 1))
    (hσ : σ =O[𝓝 0] fun e => ‖e‖) (hsec : ∀ᶠ e in 𝓝 0, ℓ (P e - h 0 (fun _ => 0)) = 0) :
    (fun e => σ e - ∑ j ∈ Finset.Icc 1 N, returnJet h U ℓ v j (fun _ => e)) =O[𝓝 0]
        (fun e => ‖e‖ ^ (N + 1)) ∧
      (fun e => P e - h 0 (fun _ => 0) - ∑ j ∈ Finset.Icc 1 N, crossJet h U ℓ v j (fun _ => e))
        =O[𝓝 0] fun e => ‖e‖ ^ (N + 1) := by
  have hstep : ∀ k, k ≤ N → (fun e => σ e - ∑ j ∈ Finset.Icc 1 N,
      secJet h U ℓ v k j (fun _ => e)) =O[𝓝 0] fun e => ‖e‖ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ∀ e : E, ∑ j ∈ Finset.Icc 1 N, secJet h U ℓ v 0 j (fun _ => e) = 0 :=
        fun e => Finset.sum_eq_zero fun j _ => by rw [secJet]; rfl
      simpa only [h0, sub_zero, zero_add, pow_one] using hσ
    | succ k ih =>
      intro hk
      obtain ⟨C, hC0, hC⟩ := exists_bound_sub_comp h U v hh1 hN (secJet h U ℓ v k) hP hu hσ
      obtain ⟨c, hc, hcb⟩ := (ih (by omega)).exists_pos
      set D := ∑ j ∈ Finset.Icc 1 N, ‖ℓ‖ * ‖h.comp (pairSeries U (secJet h U ℓ v k)) j‖ with hD
      have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
      have hlv : 0 < |ℓ v| := abs_pos.2 hv
      refine IsBigO.of_bound ((‖ℓ‖ * C * (c + 1) + D) / |ℓ v|) ?_
      filter_upwards [hC, hcb.bound, hsec, Metric.ball_mem_nhds (0 : E) one_pos] with e h1 h2 h3 h4
      rw [mem_ball_zero_iff] at h4
      rw [norm_pow, norm_norm, Real.norm_eq_abs] at h2
      rw [norm_pow, norm_norm, Real.norm_eq_abs]
      have he1 : ‖e‖ ≤ 1 := h4.le
      set SN := ∑ j ∈ Finset.Icc 1 N, secJet h U ℓ v k j (fun _ => e) with hSN
      set W := fun j => h.comp (pairSeries U (secJet h U ℓ v k)) j (fun _ => e) with hW
      set R := returnJet h U ℓ v (k + 1) (fun _ => e) with hR
      have hmem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨by omega, hk⟩
      -- the new partial sum of the crossing time
      have hsum : ∑ j ∈ Finset.Icc 1 N, secJet h U ℓ v (k + 1) j (fun _ => e) = SN + R := by
        have ht : ∀ j, secJet h U ℓ v (k + 1) j (fun _ => e) =
            secJet h U ℓ v k j (fun _ => e) + if j = k + 1 then R else 0 := by
          intro j
          rcases eq_or_ne j (k + 1) with rfl | hj
          · rw [ite_eq_left rfl, secJet_of_lt h U ℓ v (Nat.lt_succ_self k),
              secJet_of_le h U ℓ v le_rfl, _root_.zero_apply, zero_add]
          · have hj' : secJet h U ℓ v (k + 1) j = secJet h U ℓ v k j := Function.update_of_ne hj _ _
            rw [ite_eq_right hj, add_zero, hj']
        rw [Finset.sum_congr rfl fun j _ => ht j, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left hmem]
      -- the section functional along the truncation
      have hWk : ℓ (W (k + 1)) = -(ℓ v * R) := by
        rw [hR, returnJet_succ, _root_.smul_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, smul_eq_mul]
        field_simp
        ring
      have hg : ∀ j ∈ Finset.Icc 1 N, |ℓ (W j) - (if j = k + 1 then ℓ (W (k + 1)) else 0)| ≤
          ‖ℓ‖ * ‖h.comp (pairSeries U (secJet h U ℓ v k)) j‖ * ‖e‖ ^ (k + 2) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rcases lt_trichotomy j (k + 1) with hlt | rfl | hgt
        · rw [ite_eq_right (by omega), sub_zero, hW]
          simp only
          rw [comp_secJet h U ℓ v (by omega : j ≤ k), ell_crossJet h U ℓ v hv hh1 hj1, abs_zero]
          positivity
        · rw [ite_eq_left rfl, sub_self, abs_zero]; positivity
        · rw [ite_eq_right (by omega), sub_zero, ← Real.norm_eq_abs]
          refine (ℓ.le_opNorm _).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ((norm_diag_le _ e).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg e) he1 (by omega))
              (norm_nonneg _))) (norm_nonneg _)
      have hgsum : |∑ j ∈ Finset.Icc 1 N, ℓ (W j) - ℓ (W (k + 1))| ≤ D * ‖e‖ ^ (k + 2) := by
        have : ∑ j ∈ Finset.Icc 1 N, ℓ (W j) - ℓ (W (k + 1)) = ∑ j ∈ Finset.Icc 1 N,
            (ℓ (W j) - (if j = k + 1 then ℓ (W (k + 1)) else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hmem]
        rw [this, hD, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hg)
      -- the section condition read through `ℓ`
      have hℓ : |ℓ v * (σ e - SN) + ∑ j ∈ Finset.Icc 1 N, ℓ (W j)| ≤
          ‖ℓ‖ * (C * (‖e‖ * |σ e - SN| + ‖e‖ ^ (N + 1))) := by
        have e1 : ℓ (P e - h 0 (fun _ => 0) - (σ e - SN) • v -
            ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U (secJet h U ℓ v k)) j (fun _ => e)) =
            -(ℓ v * (σ e - SN) + ∑ j ∈ Finset.Icc 1 N, ℓ (W j)) := by
          rw [map_sub, map_sub, h3, map_smul, map_sum, smul_eq_mul]
          ring
        rw [← abs_neg, ← e1, ← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      have hpow : ‖e‖ ^ (N + 1) ≤ ‖e‖ ^ (k + 2) :=
        pow_le_pow_of_le_one (norm_nonneg e) he1 (by omega)
      have hδe : ‖e‖ * |σ e - SN| ≤ c * ‖e‖ ^ (k + 2) := by
        calc ‖e‖ * |σ e - SN| ≤ ‖e‖ * (c * ‖e‖ ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = c * ‖e‖ ^ (k + 2) := by ring
      have hfin : |ℓ v| * |σ e - (SN + R)| ≤ (‖ℓ‖ * C * (c + 1) + D) * ‖e‖ ^ (k + 2) := by
        have e2 : ℓ v * (σ e - (SN + R)) = (ℓ v * (σ e - SN) + ∑ j ∈ Finset.Icc 1 N, ℓ (W j)) -
            (∑ j ∈ Finset.Icc 1 N, ℓ (W j) - ℓ (W (k + 1))) := by rw [hWk]; ring
        rw [← abs_mul, e2]
        refine (abs_sub _ _).trans ?_
        have h5 : ‖ℓ‖ * (C * (‖e‖ * |σ e - SN| + ‖e‖ ^ (N + 1))) ≤
            ‖ℓ‖ * C * (c + 1) * ‖e‖ ^ (k + 2) := by
          rw [← mul_assoc]
          calc ‖ℓ‖ * C * (‖e‖ * |σ e - SN| + ‖e‖ ^ (N + 1))
              ≤ ‖ℓ‖ * C * (c * ‖e‖ ^ (k + 2) + ‖e‖ ^ (k + 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hδe hpow) (by positivity)
            _ = ‖ℓ‖ * C * (c + 1) * ‖e‖ ^ (k + 2) := by ring
        linarith
      rw [hsum, show k + 1 + 1 = k + 2 by ring, div_mul_eq_mul_div, le_div_iff₀ hlv]
      linarith
  have hfin := hstep N le_rfl
  have hsumN : ∀ e : E, ∑ j ∈ Finset.Icc 1 N, secJet h U ℓ v N j (fun _ => e) =
      ∑ j ∈ Finset.Icc 1 N, returnJet h U ℓ v j (fun _ => e) := fun e =>
    Finset.sum_congr rfl fun j hj => by rw [secJet_of_le h U ℓ v (Finset.mem_Icc.1 hj).2]
  simp only [hsumN] at hfin
  refine ⟨hfin, ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_bound_sub_comp h U v hh1 hN (secJet h U ℓ v N) hP hu hσ
  obtain ⟨c, hc, hcb⟩ := hfin.exists_pos
  refine IsBigO.of_bound (c * ‖v‖ + C * (c + 1)) ?_
  filter_upwards [hC, hcb.bound, Metric.ball_mem_nhds (0 : E) one_pos] with e h1 h2 h4
  rw [mem_ball_zero_iff] at h4
  rw [norm_pow, norm_norm, Real.norm_eq_abs] at h2
  rw [norm_pow, norm_norm]
  rw [hsumN] at h1
  have hcross : ∑ j ∈ Finset.Icc 1 N, h.comp (pairSeries U (secJet h U ℓ v N)) j (fun _ => e) =
      ∑ j ∈ Finset.Icc 1 N, crossJet h U ℓ v j (fun _ => e) :=
    Finset.sum_congr rfl fun j hj => by rw [comp_secJet h U ℓ v (Finset.mem_Icc.1 hj).2]
  rw [hcross] at h1
  set δ := σ e - ∑ j ∈ Finset.Icc 1 N, returnJet h U ℓ v j (fun _ => e) with hδ
  have hsplit : P e - h 0 (fun _ => 0) - ∑ j ∈ Finset.Icc 1 N, crossJet h U ℓ v j (fun _ => e) =
      (P e - h 0 (fun _ => 0) - δ • v - ∑ j ∈ Finset.Icc 1 N, crossJet h U ℓ v j (fun _ => e)) +
        δ • v := by abel
  have hpow : ‖e‖ * ‖e‖ ^ (N + 1) ≤ ‖e‖ ^ (N + 1) :=
    mul_le_of_le_one_left (by positivity) h4.le
  rw [hsplit]
  calc _ ≤ ‖P e - h 0 (fun _ => 0) - δ • v -
        ∑ j ∈ Finset.Icc 1 N, crossJet h U ℓ v j (fun _ => e)‖ + ‖δ • v‖ := norm_add_le _ _
    _ ≤ C * (‖e‖ * |δ| + ‖e‖ ^ (N + 1)) + c * ‖e‖ ^ (N + 1) * ‖v‖ := by
        refine add_le_add h1 ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ C * (‖e‖ * (c * ‖e‖ ^ (N + 1)) + ‖e‖ ^ (N + 1)) + c * ‖e‖ ^ (N + 1) * ‖v‖ := by
        gcongr
    _ ≤ (c * ‖v‖ + C * (c + 1)) * ‖e‖ ^ (N + 1) := by
        have : ‖e‖ * (c * ‖e‖ ^ (N + 1)) ≤ c * ‖e‖ ^ (N + 1) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hpow hc.le
        nlinarith

end Implicit

end powerlib.Periodic.ImplicitJet
