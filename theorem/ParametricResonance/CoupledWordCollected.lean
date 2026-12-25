import theorem.ParametricResonance.CoupledWordSeries
import theorem.ParametricResonance.CoupledThirdExplicit

/-! # Coupled word series collected: pruned and merged words for every order

`CoupledWordSeries` writes `c_n`, `a_j`, `b_j` of the graded recursion over all harmonics
(`CoupledUnboundedLimits.IData`) as finite sums, over explicit word lists `cW n`, `dW n`, of
absolutely convergent series. Those lists are not collected. This file collects them for every
order.

* Pruning (`dead`, `ev_vanish`, `wval_vanish`): a word containing `s (a u e)` or `s (b u e)` has a
  zero term at every index and harmonic (the harmonic solve kills the leading coefficient along
  the kernel, `solve_c0`, `solve_cj_c0`). The pruned word sets `cP`, `dP` follow the recursion of
  `cW`, `dW` with `j < n` in place of `j ≤ n` (`cP_succ`); `prune_eq`: they are exactly `cW n`,
  `dW n` with the vanishing words filtered out, in the same order; `cG_pruned`, `coeffs_pruned`:
  `c_n`, `a_j`, `b_j` as sums over the pruned words.
* Counts (`cnts`, `length_words`, `length_table`): the pruned sets satisfy
  `|cP (n+1)| = |dP n| + 2 ∑_{j<n} |dP j| |cP (n−j)|`, `|dP n| = ∑_{g≤n} |cP (n−g)|`, so
  `|dP n| = 1, 2, 6, 24, 112, 568, 3032` for `n ≤ 6` (against `1, 4, 22, 148, 1120, 9112, 77800`
  words before pruning).
* Merging (`Sk`, `skval`, `rf`, `atval`, `wsgn`, `wat`, `wsk`, `wkey`, `keyVal`, `wval_key`): the
  value `wval` of a word (its series sum, `tsum_ev_eq_wval`) factors as an integer sign times a
  product of scalar atoms times the value of a skeleton built from the letters `K_g`, the solve
  `S` and the conjugate reflection `R` (`skval`), with `R R = 1` and `R S = S R`
  (`cj_solve_neg`, which uses that `A_s` is real); the conjugate of an atom is an atom
  (`star_atval`). `sum_regroup` merges equal keys with integer coefficients (`wcoef`) over the
  distinct keys (`wkeys`).
* `cG_collected`, `coeffs_collected`, `coeffs_collected_physCoupledI`: for every order,
  `c_n(m) = ∑_{κ ∈ keys (cP n)} coef κ · keyVal κ m`,
  `a_{n+1} = ∑_{κ ∈ keys (dP n)} coef κ · (keyVal κ 1)_p`,
  `b_{n+1} = ∑_{κ ∈ keys (dP n)} coef κ · (keyVal κ (−1))_q`.
* Recursion and truncation (`wvSum`, `wordSum_pruned_rec`, `wordSum_trunc`): for kernels with
  finitely many harmonics `|h| ≤ L`, the sums of the word values over the pruned sets satisfy the
  pruned recursion, derived from the words alone, and equal the coefficients of the finite graded
  recursion `IData.trunc L` (`GradedHarmonic.GData`), without `IData.cG`.

Scope.
* Generic mathematics; no model family.
* `cG_collected`, `coeffs_collected` carry the hypotheses of `CoupledWordSeries.cG_words`,
  `coeffs_words` (`ν ≠ 0`, the kernels of the grades read in `ℓ²`); `wordSum_pruned_rec`,
  `wordSum_trunc` assume kernels supported on `|h| ≤ L`.
* The merged counts per order (`109, 526, 2620` keys for `a₅, a₆, a₇`, all with nonzero
  coefficient) and the distinctness of the values of distinct keys for generic data are not
  proved here (exact enumeration and numerical checks outside the library).
* Vectors carry the sup norm and matrices the `ℓ∞` operator norm.

Source: the wave-17 question of this library (collect the word series of
`theorem/ParametricResonance/CoupledWordSeries.lean`, Scope); `CoupledWordSeries.cG_words`,
`CoupledWordSeries.coeffs_words`, `CoupledWordSeries.val_k`, `CoupledWordSeries.val_s`,
`CoupledWordSeries.val_a`, `CoupledWordSeries.val_b`, `CoupledWordSeries.phys_l2`,
`CoupledThirdExplicit.solve_one_add`, `CoupledThirdExplicit.solve_neg_one_add`,
`CoupledUnboundedCoeffs.solve_decay` (`theorem/ParametricResonance/CoupledWordSeries.lean`,
`theorem/ParametricResonance/CoupledThirdExplicit.lean`,
`theorem/ParametricResonance/CoupledUnboundedCoeffs.lean`); Mathlib's `tsum_const_smul''`,
`Matrix.conjTranspose_nonsing_inv`, `Matrix.transpose_nonsing_inv`; Yakubovich–Starzhinskii,
*Linear Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `dead`, `isAE`, `cP`, `dP`, `cnts`, `ksub`, `wval`, `Sk`, `skval`, `rf`, `atval`, `atstar`,
  `wsgn`, `wat`, `wsk`, `wkey`, `keyVal`, `wkeys`, `wcoef`, `wvSum` — definitions.
* `solve_c0`, `solve_cj_c0`, `solve_smul`, `cj_solve_neg` — the harmonic solve.
* `ev_vanish`, `wval_vanish` — vanishing words.
* `cP_succ`, `prune_eq`, `cG_pruned`, `coeffs_pruned` — pruning.
* `length_words`, `length_table` — word counts.
* `ksub_mem`, `tsum_ev_eq_wval` — the series sum of a word is its value.
* `rf_val`, `star_atval`, `wval_key`, `sum_regroup` — merging.
* `cG_collected`, `coeffs_collected`, `coeffs_collected_physCoupledI` — the collected form for
  every order.
* `wordSum_pruned_rec`, `wordSum_trunc` — recursion and truncation of the pruned word sums.

Corrections.
None: it collects the word series of `CoupledWordSeries` (open there: words not collected).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledWordCollected

open Matrix Complex Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData c0 cj c0_ne cj_add cj_zero cj_smul)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledUnboundedLimits (IData physCoupledI)
open CoupledThirdExplicit (solve_one_add solve_neg_one_add)
open CoupledWordSeries (HWord cW dW wordSum cW_succ val_k val_s val_a val_b phys_l2 coeffs_words
  cG_words solveHom)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The harmonic solve on the leading coefficient -/

/-- The solve kills the leading coefficient along the kernel: `S_m (z · c₀(m)) = 0`. -/
@[tmio T, powerlib_foundation] theorem solve_c0 (D : HData Y) (m : ℤ) (z : ℂ) :
    D.solve m (z • (c0 m : Fin 2 ⊕ Y → ℂ)) = 0 := by
  by_cases hm : m = 1
  · subst hm
    have h := solve_one_add D 0 z
    rw [zero_add, HData.solve_zero] at h
    simpa [c0] using h
  · rw [c0_ne hm, smul_zero, HData.solve_zero]

/-- The solve kills the conjugate leading coefficient: `S_m (z · cj c₀(−m)) = 0`. -/
@[tmio T, powerlib_foundation] theorem solve_cj_c0 (D : HData Y) (m : ℤ) (z : ℂ) :
    D.solve m (z • cj (c0 (-m) : Fin 2 ⊕ Y → ℂ)) = 0 := by
  by_cases hm : m = -1
  · subst hm
    have hs : cj (c0 (-(-1 : ℤ)) : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
      funext i
      rcases i with k | y
      · fin_cases k <;> simp [cj, c0]
      · simp [cj, c0]
    have h := solve_neg_one_add D 0 z
    rw [zero_add, HData.solve_zero] at h
    rw [hs, h]
  · rw [c0_ne (show -m ≠ 1 by omega), cj_zero, smul_zero, HData.solve_zero]

/-- The solve is `ℂ`-homogeneous. -/
@[tmio T, powerlib_foundation] theorem solve_smul (D : HData Y) (m : ℤ) (z : ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : D.solve m (z • v) = z • D.solve m v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [HData.solve, mul_div_assoc]
  · simp only [HData.solve, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    rw [show (fun y => z * v (Sum.inr y)) = z • fun y => v (Sum.inr y) from rfl,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- **Conjugation and the solve**: `cj (S_{−m} v) = S_m (cj v)` (the stable block is real). -/
@[tmio T, powerlib_foundation] theorem cj_solve_neg (D : HData Y) (m : ℤ)
    (v : Fin 2 ⊕ Y → ℂ) : cj (D.solve (-m) v) = D.solve m (cj v) := by
  have hres : ∀ y y', star (D.res (-m) y y') = D.res m y y' := by
    intro y y'
    have e1 : (D.res (-m)).map star = D.res m := by
      have h1 : (D.res (-m)).map star = ((D.res (-m))ᴴ)ᵀ := by
        ext a b; simp [Matrix.conjTranspose_apply]
      rw [h1]
      unfold HData.res
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
        try push_cast
        try ring
      · simp [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, hab, Ne.symm hab,
          Complex.conj_ofReal]
    rw [← e1]; rfl
  have hden : ∀ x : ℤ, star (I * (((-m : ℤ) : ℂ) + x) * (D.ν : ℂ)) =
      I * ((m : ℂ) - x) * (D.ν : ℂ) := by
    intro x
    simp only [star_mul', Complex.star_def, Complex.conj_I, map_add, map_intCast,
      Complex.conj_ofReal]
    push_cast
    ring
  funext i
  rcases i with k | y
  · fin_cases k
    · show star (D.solve (-m) v (Sum.inl 1)) = D.solve m (cj v) (Sum.inl 0)
      simp only [HData.solve, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [star_div₀, show ((-m : ℤ) : ℂ) + 1 = ((-m : ℤ) : ℂ) + ((1 : ℤ) : ℂ) by push_cast; ring,
        hden 1, show (m : ℂ) - ((1 : ℤ) : ℂ) = (m : ℂ) - 1 by push_cast; ring]
      rfl
    · show star (D.solve (-m) v (Sum.inl 0)) = D.solve m (cj v) (Sum.inl 1)
      simp only [HData.solve, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [star_div₀, show ((-m : ℤ) : ℂ) - 1 = ((-m : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) by push_cast; ring,
        hden (-1), show (m : ℂ) - ((-1 : ℤ) : ℂ) = (m : ℂ) + 1 by push_cast; ring]
      rfl
  · show star ((D.res (-m) *ᵥ fun y => v (Sum.inr y)) y) =
      (D.res m *ᵥ fun y => cj v (Sum.inr y)) y
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun y' _ => ?_
    show star (D.res (-m) y y') * star (v (Sum.inr y')) = D.res m y y' * star (v (Sum.inr y'))
    rw [hres]

/-! ## Vanishing words and the pruned word sets -/

/-- Whether a word is a shift or pump term on the leading coefficient (`a u e`, `b u e`). -/
def isAE : HWord → Bool
  | .a _ .e => true
  | .b _ .e => true
  | _ => false

/-- Whether a word contains `s (a u e)` or `s (b u e)`: its terms then vanish (`ev_vanish`). -/
def dead : HWord → Bool
  | .e => false
  | .k _ w => dead w
  | .s w => isAE w || dead w
  | .a u w => dead u || dead w
  | .b u w => dead u || dead w

/-- `s (a u e)` and `s (b u e)` have zero terms. -/
@[tmio T, powerlib_foundation] private theorem ev_s_isAE (G : IData Y) (w : HWord)
    (h : isAE w = true) (x : (HWord.s w).Sl) (m : ℤ) : (HWord.s w).ev G x m = 0 := by
  revert x
  match w, h with
  | .a u .e, _ => intro x; exact solve_c0 G.base m _
  | .b u .e, _ => intro x; exact solve_cj_c0 G.base m _
  | .e, h | .k _ _, h | .s _, h | .a _ (.k _ _), h | .a _ (.s _), h | .a _ (.a _ _), h
  | .a _ (.b _ _), h | .b _ (.k _ _), h | .b _ (.s _), h | .b _ (.a _ _), h
  | .b _ (.b _ _), h => simp [isAE] at h

/-- **Vanishing words**: every term of a word containing `s (a u e)` or `s (b u e)` is `0`. -/
@[tmio T, powerlib_foundation] theorem ev_vanish (G : IData Y) :
    ∀ w : HWord, dead w = true → ∀ (x : w.Sl) (m : ℤ), w.ev G x m = 0 := by
  intro w
  induction w with
  | e => intro h; simp [dead] at h
  | k g w ih =>
    intro h x m
    show G.K g x.1 *ᵥ w.ev G x.2 (m - 2 * x.1) = 0
    rw [ih h, Matrix.mulVec_zero]
  | s w ih =>
    intro h x m
    simp only [dead, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ev_s_isAE G w h x m
    · show G.base.solve m (w.ev G x m) = 0
      rw [ih h x m, HData.solve_zero]
  | a u w ihu ihw =>
    intro h x m
    simp only [dead, Bool.or_eq_true] at h
    show -(u.ev G x.1 1 (Sum.inl 0)) • w.ev G x.2 m = 0
    rcases h with h | h
    · rw [ihu h]; simp
    · rw [ihw h, smul_zero]
  | b u w ihu ihw =>
    intro h x m
    simp only [dead, Bool.or_eq_true] at h
    show -(u.ev G x.1 (-1) (Sum.inl 1)) • cj (w.ev G x.2 (-m)) = 0
    rcases h with h | h
    · rw [ihu h]; simp
    · rw [ihw h, cj_zero, smul_zero]

/-- **The pruned words of `c_n`**: the recursion of `CoupledWordSeries.cW` with `j < n` in place
of `j ≤ n`. -/
def cP : ℕ → List HWord
  | 0 => [.e]
  | n + 1 =>
    let C : ℕ → List HWord := fun i => if _ : i ≤ n then cP i else []
    let D : ℕ → List HWord := fun j =>
      (List.range (j + 1)).flatMap fun g => (C (j - g)).map (.k g)
    (D n).map .s ++ (List.range n).flatMap fun j =>
      (D j).flatMap fun u => (C (n - j)).flatMap fun w => [.s (.a u w), .s (.b u w)]
termination_by n => n
decreasing_by omega

/-- **The pruned words of the forcing `d_n`**: `k g w` for `g ≤ n` and `w ∈ cP (n − g)`. -/
def dP (n : ℕ) : List HWord := (List.range (n + 1)).flatMap fun g => (cP (n - g)).map (.k g)

/-- The pruned words of `c_{n+1}`. -/
@[tmio T, powerlib_foundation] theorem cP_succ (n : ℕ) :
    cP (n + 1) = (dP n).map .s ++ (List.range n).flatMap fun j =>
      (dP j).flatMap fun u => (cP (n - j)).flatMap fun w => [.s (.a u w), .s (.b u w)] := by
  rw [cP]
  simp only [dP]
  congr 1
  · congr 1
    refine List.flatMap_congr fun g hg => ?_
    have := List.mem_range.1 hg
    simp [show n - g ≤ n by omega]
  · refine List.flatMap_congr fun j hj => ?_
    have := List.mem_range.1 hj
    rw [dite_eq_left_iff.2 fun h => absurd (by omega : n - j ≤ n) h]
    congr 1
    refine List.flatMap_congr fun g hg => ?_
    have := List.mem_range.1 hg
    simp [show j - g ≤ n by omega]

/-- The words of `c_{n+1}` are solves, not the leaf `e`. -/
@[tmio T, powerlib_foundation] private theorem cW_succ_ne (n : ℕ) :
    ∀ w ∈ cW (n + 1), w ≠ .e := by
  intro w hw
  rw [cW_succ] at hw
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with ⟨u, -, rfl⟩ | ⟨j, -, u, -, w', -, rfl | rfl⟩ <;> simp

/-- The words of the forcing are letters, not shift or pump terms. -/
@[tmio T, powerlib_foundation] private theorem dW_isAE (n : ℕ) :
    ∀ u ∈ dW n, isAE u = false := by
  intro u hu
  simp only [dW, List.mem_flatMap, List.mem_range, List.mem_map] at hu
  obtain ⟨g, -, w, -, rfl⟩ := hu
  rfl

/-- Filtering a list of solves of shift and pump terms. -/
@[tmio T, powerlib_foundation] private theorem filter_ab (l₁ l₂ : List HWord)
    (h₂ : ∀ w ∈ l₂, w ≠ .e) :
    (l₁.flatMap fun u => l₂.flatMap fun w => [.s (.a u w), .s (.b u w)]).filter
        (fun w => !dead w) =
      (l₁.filter fun w => !dead w).flatMap fun u =>
        (l₂.filter fun w => !dead w).flatMap fun w => [.s (.a u w), .s (.b u w)] := by
  have hAE : ∀ u, ∀ w ∈ l₂, isAE (.a u w) = false ∧ isAE (.b u w) = false := by
    intro u w hw
    have := h₂ w hw
    cases w <;> simp_all [isAE]
  induction l₁ with
  | nil => simp
  | cons u l₁ ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    by_cases hu : dead u = true
    · have hz : (l₂.flatMap fun w => [HWord.s (.a u w), .s (.b u w)]).filter
          (fun w => !dead w) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨w, -, rfl | rfl⟩ := hx <;> simp [dead, hu]
      rw [ite_eq_right (by simp [hu]), hz, List.nil_append]
    · have hu' : dead u = false := by simpa using hu
      rw [ite_eq_left (by simp [hu']), List.flatMap_cons]
      congr 1
      clear ih
      induction l₂ with
      | nil => simp
      | cons w l₂ ih2 =>
        have hw := hAE u w (by simp)
        have ih2' := ih2 (fun w' hw' => h₂ w' (by simp [hw']))
          (fun u w' hw' => hAE u w' (by simp [hw']))
        simp only [List.flatMap_cons, List.filter_append, ih2']
        by_cases hd : dead w = true
        · simp [dead, hw.1, hw.2, hu', hd]
        · have hd' : dead w = false := by simpa using hd
          simp [dead, hw.1, hw.2, hu', hd']

/-- **Pruning**: the pruned word sets are the word sets with the vanishing words removed, in
the same order. -/
@[tmio T, powerlib_foundation] theorem prune_eq (n : ℕ) :
    (cW n).filter (fun w => !dead w) = cP n ∧ (dW n).filter (fun w => !dead w) = dP n := by
  have hD : ∀ n, (∀ k ≤ n, (cW k).filter (fun w => !dead w) = cP k) →
      (dW n).filter (fun w => !dead w) = dP n := by
    intro n hc
    simp only [dW, dP, List.filter_flatMap]
    refine List.flatMap_congr fun g hg => ?_
    rw [List.filter_map]
    have e : ((fun w => !dead w) ∘ HWord.k g) = fun w => !dead w := by
      funext w; simp [dead]
    rw [e, hc (n - g) (Nat.sub_le _ _)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : (cW n).filter (fun w => !dead w) = cP n := by
    rcases n with _ | n
    · simp [cW, cP, dead]
    · rw [cW_succ, cP_succ, List.filter_append]
      congr 1
      · rw [List.filter_map]
        have e : ∀ u ∈ dW n, ((fun w => !dead w) ∘ HWord.s) u = !dead u := by
          intro u hu
          simp [dead, dW_isAE n u hu]
        rw [List.filter_congr e, (ih n (by omega)).2]
      · rw [List.range_succ, List.flatMap_append, List.filter_append]
        have hz : (([n] : List ℕ).flatMap fun j => (dW j).flatMap fun u =>
            (cW (n - j)).flatMap fun w => [HWord.s (.a u w), .s (.b u w)]).filter
              (fun w => !dead w) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.sub_self, cW,
            List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
          obtain ⟨u, -, rfl | rfl⟩ := hx <;> simp [dead, isAE]
        rw [hz, List.append_nil, List.filter_flatMap]
        refine List.flatMap_congr fun j hj => ?_
        have hj' := List.mem_range.1 hj
        obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
        rw [filter_ab _ _ (by rw [hk]; exact cW_succ_ne k), (ih j (by omega)).2,
          (ih (n - j) (by omega)).1]
  exact ⟨hc, hD n fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (ih k hk).1
    · exact hc⟩

/-- Dropping summands that vanish. -/
@[tmio T, powerlib_foundation] private theorem sum_filter_of_zero {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : α → Bool) (f : α → M) (h : ∀ x ∈ l, p x = false → f x = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    have ih' := ih fun x hx => h x (by simp [hx])
    by_cases hp : p a = true
    · simp [hp, ih']
    · have hp' : p a = false := by simpa using hp
      simp [hp', ih', h a (by simp) hp']

/-- **`c_n` over the pruned words**: under the hypotheses of `CoupledWordSeries.cG_words`,
`c_n(m) = ∑_{w ∈ cP n} ∑'_x w(x, m)`. -/
@[tmio T, powerlib_foundation] theorem cG_pruned (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g < n, Summable fun h => ‖G.K g h‖ ^ 2) (m : ℤ) :
    G.cG n m = wordSum G (cP n) m := by
  rw [(cG_words G hν n hK).2 m, ← (prune_eq n).1, wordSum, wordSum]
  refine sum_filter_of_zero _ _ _ fun w _ hw => ?_
  have hd : dead w = true := by simpa using hw
  simp [ev_vanish G w hd]

/-- **`a_j`, `b_j` over the pruned words**: under the hypotheses of
`CoupledWordSeries.coeffs_words`, `a_{n+1} = ∑_{u ∈ dP n} ∑'_x (u(x, 1))_p` and
`b_{n+1} = ∑_{u ∈ dP n} ∑'_x (u(x, −1))_q`. -/
@[tmio T, powerlib_foundation] theorem coeffs_pruned (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g ≤ n, Summable fun h => ‖G.K g h‖ ^ 2) :
    G.aG (n + 1) = ((dP n).map fun u => ∑' x : u.Sl, u.ev G x 1 (Sum.inl 0)).sum ∧
    G.bG (n + 1) = ((dP n).map fun u => ∑' x : u.Sl, u.ev G x (-1) (Sum.inl 1)).sum := by
  obtain ⟨-, ha, hb⟩ := coeffs_words G hν n hK
  refine ⟨?_, ?_⟩
  · rw [ha, ← (prune_eq n).2]
    refine sum_filter_of_zero _ _ _ fun w _ hw => ?_
    have hd : dead w = true := by simpa using hw
    simp [ev_vanish G w hd]
  · rw [hb, ← (prune_eq n).2]
    refine sum_filter_of_zero _ _ _ fun w _ hw => ?_
    have hd : dead w = true := by simpa using hw
    simp [ev_vanish G w hd]

/-! ## Word counts -/

/-- The sum `∑_{g ≤ j} c (j − g)` (the count of the forcing words from the counts of `cP`). -/
def dsum (c : ℕ → ℕ) (j : ℕ) : ℕ := ((List.range (j + 1)).map fun g => c (j - g)).sum

/-- The counts `|cP k|` for `k ≤ n`, by the recursion of the pruned word sets. -/
def cc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => if k ≤ n then cc n k else
      dsum (cc n) n + ((List.range n).map fun j => dsum (cc n) j * (2 * cc n (n - j))).sum

/-- The table of counts is stable. -/
@[tmio T, powerlib_foundation] private theorem cc_le {n k : ℕ} (h : k ≤ n) : cc n k = cc k k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [cc, ite_eq_left (by omega), ih (by omega)]
    · rfl

/-- A sum of a constant over a list. -/
@[tmio T, powerlib_foundation] private theorem sum_map_const_nat {α : Type*} (l : List α)
    (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-- **Word counts**: `|cP n| = cc n n` and `|dP n| = ∑_{g ≤ n} |cP (n − g)|`, with
`|cP (n+1)| = |dP n| + 2 ∑_{j<n} |dP j| |cP (n − j)|` (`cc`). -/
@[tmio T, powerlib_foundation] theorem length_words (n : ℕ) :
    (cP n).length = cc n n ∧ (dP n).length = dsum (cc n) n := by
  have hD : ∀ n, (∀ k ≤ n, (cP k).length = cc k k) → (dP n).length = dsum (cc n) n := by
    intro n hc
    rw [dP, List.length_flatMap, dsum]
    congr 1
    refine List.map_congr_left fun g hg => ?_
    rw [List.length_map, hc _ (Nat.sub_le _ _), cc_le (Nat.sub_le _ _)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : (cP n).length = cc n n := by
    rcases n with _ | n
    · rw [cP]; rfl
    · rw [cP_succ, List.length_append, List.length_map, List.length_flatMap,
        (ih n (by omega)).2, cc, ite_eq_right (by omega)]
      congr 2
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.1 hj
      have hl : ∀ u : HWord, ((cP (n - j)).flatMap fun w =>
          [HWord.s (.a u w), .s (.b u w)]).length = 2 * cc n (n - j) := by
        intro u
        rw [List.length_flatMap]
        simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
        rw [sum_map_const_nat, (ih (n - j) (by omega)).1, cc_le (show n - j ≤ n by omega)]
        ring
      rw [List.length_flatMap]
      simp only [hl]
      rw [sum_map_const_nat, (ih j (by omega)).2]
      congr 1
      simp only [dsum]
      congr 1
      refine List.map_congr_left fun g hg => ?_
      have := List.mem_range.1 hg
      rw [cc_le (show j - g ≤ j by omega), cc_le (show j - g ≤ n by omega)]
  exact ⟨hc, hD n fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (ih k hk).1
    · exact hc⟩

/-- **The word counts to order `6`**: `|dP n| = 1, 2, 6, 24, 112, 568, 3032` and
`|cP n| = 1, 1, 4, 18, 88, 456, 2464` for `n ≤ 6`. -/
@[tmio T, powerlib_foundation] theorem length_table :
    (List.range 7).map (fun n => (dP n).length) = [1, 2, 6, 24, 112, 568, 3032] ∧
    (List.range 7).map (fun n => (cP n).length) = [1, 1, 4, 18, 88, 456, 2464] := by
  rw [List.map_congr_left fun n _ => (length_words n).2,
    List.map_congr_left fun n _ => (length_words n).1]
  decide

/-! ## The value of a word -/

/-- The letters `k` of a word: the words whose series must be summable. -/
def ksub : HWord → List HWord
  | .e => []
  | .k g w => .k g w :: ksub w
  | .s w => ksub w
  | .a u w => ksub u ++ ksub w
  | .b u w => ksub u ++ ksub w

/-- **The value of a word**: its series computed letter by letter, `c₀(m)` for `e`,
`∑'_h K_{g,h} (w at m − 2h)` for `k g w`, `S_m (w at m)` for `s w`, `−(u at 1)_p (w at m)` for
`a u w`, `−(u at −1)_q cj (w at −m)` for `b u w`. -/
def wval (G : IData Y) : HWord → ℤ → Fin 2 ⊕ Y → ℂ
  | .e, m => c0 m
  | .k g w, m => ∑' h, G.K g h *ᵥ wval G w (m - 2 * h)
  | .s w, m => G.base.solve m (wval G w m)
  | .a u w, m => -(wval G u 1 (Sum.inl 0)) • wval G w m
  | .b u w, m => -(wval G u (-1) (Sum.inl 1)) • cj (wval G w (-m))

/-- `s (a u e)` and `s (b u e)` have value `0`. -/
@[tmio T, powerlib_foundation] private theorem wval_s_isAE (G : IData Y) (w : HWord)
    (h : isAE w = true) (m : ℤ) : wval G (.s w) m = 0 := by
  match w, h with
  | .a u .e, _ => exact solve_c0 G.base m _
  | .b u .e, _ => exact solve_cj_c0 G.base m _
  | .e, h | .k _ _, h | .s _, h | .a _ (.k _ _), h | .a _ (.s _), h | .a _ (.a _ _), h
  | .a _ (.b _ _), h | .b _ (.k _ _), h | .b _ (.s _), h | .b _ (.a _ _), h
  | .b _ (.b _ _), h => simp [isAE] at h

/-- **Vanishing words have value `0`.** -/
@[tmio T, powerlib_foundation] theorem wval_vanish (G : IData Y) :
    ∀ w : HWord, dead w = true → ∀ m : ℤ, wval G w m = 0 := by
  intro w
  induction w with
  | e => intro h; simp [dead] at h
  | k g w ih =>
    intro h m
    simp only [wval, ih h, Matrix.mulVec_zero, tsum_zero]
  | s w ih =>
    intro h m
    simp only [dead, Bool.or_eq_true] at h
    rcases h with h | h
    · exact wval_s_isAE G w h m
    · simp only [wval, ih h, HData.solve_zero]
  | a u w ihu ihw =>
    intro h m
    simp only [dead, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [wval, ihu h]
    · simp [wval, ihw h]
  | b u w ihu ihw =>
    intro h m
    simp only [dead, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [wval, ihu h]
    · simp [wval, ihw h, cj_zero]

/-- The letters of the words of `c_n` are words of `d_j`, `j < n`; those of the words of `d_n`
are words of `d_j`, `j ≤ n`. -/
@[tmio T, powerlib_foundation] theorem ksub_mem (n : ℕ) :
    (∀ w ∈ cW n, ∀ v ∈ ksub w, ∃ j < n, v ∈ dW j) ∧
      ∀ u ∈ dW n, ∀ v ∈ ksub u, ∃ j ≤ n, v ∈ dW j := by
  have hD : ∀ n, (∀ k ≤ n, ∀ w ∈ cW k, ∀ v ∈ ksub w, ∃ j < k, v ∈ dW j) →
      ∀ u ∈ dW n, ∀ v ∈ ksub u, ∃ j ≤ n, v ∈ dW j := by
    intro n hc u hu v hv
    have hu' := hu
    simp only [dW, List.mem_flatMap, List.mem_range, List.mem_map] at hu'
    obtain ⟨g, hg, w, hw, rfl⟩ := hu'
    simp only [ksub, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨n, le_rfl, hu⟩
    · obtain ⟨j, hj, hvj⟩ := hc (n - g) (Nat.sub_le _ _) w hw v hv
      exact ⟨j, by omega, hvj⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : ∀ w ∈ cW n, ∀ v ∈ ksub w, ∃ j < n, v ∈ dW j := by
    rcases n with _ | n
    · intro w hw v hv
      simp only [cW, List.mem_singleton] at hw
      subst hw
      simp [ksub] at hv
    · intro w hw v hv
      rw [cW_succ] at hw
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, w', hw', rfl | rfl⟩
      · obtain ⟨i, hi, hvi⟩ := hD n (fun k hk => (ih k (by omega)).1) u hu v hv
        exact ⟨i, by omega, hvi⟩
      all_goals
        simp only [ksub, List.mem_append] at hv
        rcases hv with hv | hv
        · obtain ⟨i, hi, hvi⟩ := hD j (fun k hk => (ih k (by omega)).1) u hu v hv
          exact ⟨i, by omega, hvi⟩
        · obtain ⟨i, hi, hvi⟩ := (ih (n - j) (by omega)).1 w' hw' v hv
          exact ⟨i, by omega, hvi⟩
  exact ⟨hc, hD n fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (ih k hk).1
    · exact hc⟩

/-- **The series of a word is its value**: if the series of every letter `k` of `w` is absolutely
summable at every harmonic, so is that of `w`, and `∑'_x w(x, m) = wval w m`
(`CoupledWordSeries.val_k`, `val_s`, `val_a`, `val_b`). -/
@[tmio T, powerlib_foundation] theorem tsum_ev_eq_wval (G : IData Y) (hν : G.ν ≠ 0) :
    ∀ w : HWord, (∀ v ∈ ksub w, ∀ r : ℤ, Summable fun x => ‖v.ev G x r‖) →
      ∀ m : ℤ, (Summable fun x => ‖w.ev G x m‖) ∧ ∑' x, w.ev G x m = wval G w m := by
  obtain ⟨C, hC0, hC⟩ := CoupledUnboundedCoeffs.solve_decay G.base hν
  have hS : ∀ (m : ℤ) (v : Fin 2 ⊕ Y → ℂ), ‖G.base.solve m v‖ ≤ C * ‖v‖ := fun m v =>
    le_trans (le_mul_of_one_le_left (norm_nonneg _) (by have := abs_nonneg (m : ℝ); linarith))
      (hC m v)
  intro w
  induction w with
  | e =>
    intro _ m
    refine ⟨(Summable.of_finite : Summable fun _ : Unit => ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖), ?_⟩
    show ∑' _x : Unit, (c0 m : Fin 2 ⊕ Y → ℂ) = c0 m
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  | k g w ih =>
    intro hk m
    have hs := hk (.k g w) (by simp [ksub]) m
    have ihw := ih fun v hv => hk v (by simp [ksub, hv])
    refine ⟨hs, ?_⟩
    rw [(val_k G m (fun r => (ihw r).1) hs).2]
    show _ = ∑' h, G.K g h *ᵥ wval G w (m - 2 * h)
    congr 1
    funext h
    rw [(ihw (m - 2 * h)).2]
  | s w ih =>
    intro hk m
    have ihw := ih hk m
    refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hS m _)
      (ihw.1.mul_left C), ?_⟩
    show ∑' x, (HWord.s w).ev G x m = G.base.solve m (wval G w m)
    rw [val_s G m ihw.1, ihw.2]
  | a u w ihu ihw =>
    intro hk m
    have hu := ihu fun v hv => hk v (by simp [ksub, hv])
    have hw := ihw fun v hv => hk v (by simp [ksub, hv])
    refine ⟨?_, ?_⟩
    · have h3 := (hu 1).1.mul_of_nonneg (hw m).1 (fun x => norm_nonneg (u.ev G x 1))
        (fun x => norm_nonneg (w.ev G x m))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h3
      show ‖-(u.ev G p.1 1 (Sum.inl 0)) • w.ev G p.2 m‖ ≤ _
      rw [norm_smul, norm_neg]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
    · show ∑' x, (HWord.a u w).ev G x m = -(wval G u 1 (Sum.inl 0)) • wval G w m
      rw [val_a G m (hu 1).1 (hw m).1, (hu 1).2, (hw m).2]
  | b u w ihu ihw =>
    intro hk m
    have hu := ihu fun v hv => hk v (by simp [ksub, hv])
    have hw := ihw fun v hv => hk v (by simp [ksub, hv])
    refine ⟨?_, ?_⟩
    · have h3 := (hu (-1)).1.mul_of_nonneg (hw (-m)).1 (fun x => norm_nonneg (u.ev G x (-1)))
        (fun x => norm_nonneg (w.ev G x (-m)))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) h3
      show ‖-(u.ev G p.1 (-1) (Sum.inl 1)) • cj (w.ev G p.2 (-m))‖ ≤ _
      rw [norm_smul, norm_neg]
      exact mul_le_mul (norm_le_pi_norm _ _) (BlockThirdOrderClosedForm.norm_cj_le _)
        (norm_nonneg _) (norm_nonneg _)
    · show ∑' x, (HWord.b u w).ev G x m =
        -(wval G u (-1) (Sum.inl 1)) • cj (wval G w (-(m)))
      rw [val_b G m (hu (-1)).1 (hw (-m)).1, (hu (-1)).2, (hw (-m)).2]

/-! ## Skeletons, atoms and the merged form -/

/-- **Skeletons**: the leaf `e`, the letters `K_g` (`k g t`), the solve (`s t`) and the
conjugate reflection (`r t`). -/
inductive Sk
  /-- The leading coefficient `c₀`. -/
  | e : Sk
  /-- The letter `K_{g,h}` summed over `h`. -/
  | k (g : ℕ) (t : Sk) : Sk
  /-- The harmonic solve. -/
  | s (t : Sk) : Sk
  /-- The conjugate reflection `m ↦ cj (t at −m)`. -/
  | r (t : Sk) : Sk
  deriving DecidableEq

/-- The value of a skeleton at the harmonic `m`. -/
def skval (G : IData Y) : Sk → ℤ → Fin 2 ⊕ Y → ℂ
  | .e, m => c0 m
  | .k g t, m => ∑' h, G.K g h *ᵥ skval G t (m - 2 * h)
  | .s t, m => G.base.solve m (skval G t m)
  | .r t, m => cj (skval G t (-m))

/-- The conjugate reflection in normal form: `R R = 1`, `R S = S R`. -/
def rf : Sk → Sk
  | .r t => t
  | .s t => .s (rf t)
  | t => .r t

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` is an involution. -/
@[tmio T, powerlib_foundation] private theorem cj_cj' (v : Fin 2 ⊕ Y → ℂ) : cj (cj v) = v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [cj]
  · simp [cj]

/-- **The normal form of the reflection** has the value of the reflection. -/
@[tmio T, powerlib_foundation] theorem rf_val (G : IData Y) :
    ∀ (t : Sk) (m : ℤ), skval G (rf t) m = cj (skval G t (-m)) := by
  intro t
  induction t with
  | e => intro m; rfl
  | k g t _ => intro m; rfl
  | s t ih =>
    intro m
    show G.base.solve m (skval G (rf t) m) = cj (G.base.solve (-m) (skval G t (-m)))
    rw [ih, cj_solve_neg]
  | r t _ =>
    intro m
    show skval G t m = cj (cj (skval G t (-(-m))))
    rw [neg_neg, cj_cj']

/-- The value of an atom: `(t at 1)_p` (`true`) or `(t at −1)_q` (`false`). -/
def atval (G : IData Y) (a : Sk × Bool) : ℂ :=
  if a.2 then skval G a.1 1 (Sum.inl 0) else skval G a.1 (-1) (Sum.inl 1)

/-- The conjugate atom. -/
def atstar (a : Sk × Bool) : Sk × Bool := (rf a.1, !a.2)

/-- **The conjugate of an atom is an atom.** -/
@[tmio T, powerlib_foundation] theorem star_atval (G : IData Y) (a : Sk × Bool) :
    star (atval G a) = atval G (atstar a) := by
  obtain ⟨t, b⟩ := a
  cases b
  · show star (skval G t (-1) (Sum.inl 1)) = skval G (rf t) 1 (Sum.inl 0)
    rw [rf_val]
    rfl
  · show star (skval G t 1 (Sum.inl 0)) = skval G (rf t) (-1) (Sum.inl 1)
    rw [rf_val, neg_neg]
    rfl

/-- The sign of a word in its merged form. -/
def wsgn : HWord → ℤ
  | .e => 1
  | .k _ w => wsgn w
  | .s w => wsgn w
  | .a u w => -(wsgn u * wsgn w)
  | .b u w => -(wsgn u * wsgn w)

/-- The skeleton of a word in its merged form. -/
def wsk : HWord → Sk
  | .e => .e
  | .k g w => .k g (wsk w)
  | .s w => .s (wsk w)
  | .a _ w => wsk w
  | .b _ w => rf (wsk w)

/-- The atoms of a word in its merged form. -/
def wat : HWord → Multiset (Sk × Bool)
  | .e => 0
  | .k _ w => wat w
  | .s w => wat w
  | .a u w => (wsk u, true) ::ₘ (wat u + wat w)
  | .b u w => (wsk u, false) ::ₘ (wat u + (wat w).map atstar)

/-- The key of a word: its atoms and its skeleton. -/
def wkey (w : HWord) : Multiset (Sk × Bool) × Sk := (wat w, wsk w)

/-- The value of a key at the harmonic `m`: the product of the atoms times the skeleton. -/
def keyVal (G : IData Y) (κ : Multiset (Sk × Bool) × Sk) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  (κ.1.map (atval G)).prod • skval G κ.2 m

/-- **The merged form of a word**: `wval w m = sgn w · keyVal (key w) m`. -/
@[tmio T, powerlib_foundation] theorem wval_key (G : IData Y) :
    ∀ (w : HWord) (m : ℤ), wval G w m = ((wsgn w : ℤ) : ℂ) • keyVal G (wkey w) m := by
  intro w
  induction w with
  | e => intro m; simp [wval, wsgn, wkey, wat, wsk, keyVal, skval]
  | k g w ih =>
    intro m
    show ∑' h, G.K g h *ᵥ wval G w (m - 2 * h) = ((wsgn w : ℤ) : ℂ) •
      ((wat w).map (atval G)).prod • ∑' h, G.K g h *ᵥ skval G (wsk w) (m - 2 * h)
    simp only [ih, keyVal, wkey, Matrix.mulVec_smul]
    rw [tsum_const_smul'', tsum_const_smul'']
  | s w ih =>
    intro m
    show G.base.solve m (wval G w m) = ((wsgn w : ℤ) : ℂ) •
      ((wat w).map (atval G)).prod • G.base.solve m (skval G (wsk w) m)
    simp only [ih, keyVal, wkey, solve_smul]
  | a u w ihu ihw =>
    intro m
    show -(wval G u 1 (Sum.inl 0)) • wval G w m = ((-(wsgn u * wsgn w) : ℤ) : ℂ) •
      (((wsk u, true) ::ₘ (wat u + wat w)).map (atval G)).prod • skval G (wsk w) m
    rw [ihu, ihw]
    simp only [keyVal, wkey, Pi.smul_apply, smul_eq_mul, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_add, Multiset.prod_add, smul_smul]
    rw [show atval G (wsk u, true) = skval G (wsk u) 1 (Sum.inl 0) from rfl]
    congr 1
    push_cast
    ring
  | b u w ihu ihw =>
    intro m
    have hs : star ((wat w).map (atval G)).prod = (((wat w).map atstar).map (atval G)).prod := by
      have h := map_multiset_prod (starRingEnd ℂ) ((wat w).map (atval G))
      rw [Multiset.map_map] at h
      show (starRingEnd ℂ) _ = _
      rw [h, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a _ => star_atval G a
    show -(wval G u (-1) (Sum.inl 1)) • cj (wval G w (-m)) = ((-(wsgn u * wsgn w) : ℤ) : ℂ) •
      (((wsk u, false) ::ₘ (wat u + (wat w).map atstar)).map (atval G)).prod •
        skval G (rf (wsk w)) m
    rw [ihu, ihw, rf_val]
    simp only [keyVal, wkey, Pi.smul_apply, smul_eq_mul, cj_smul, star_mul', star_intCast, hs,
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add, smul_smul]
    rw [show atval G (wsk u, false) = skval G (wsk u) (-1) (Sum.inl 1) from rfl]
    congr 1
    push_cast
    ring

/-- The distinct keys of a list of words. -/
def wkeys (l : List HWord) : Finset (Multiset (Sk × Bool) × Sk) := (l.map wkey).toFinset

/-- The merged integer coefficient of a key: the sum of the signs of the words with that key. -/
def wcoef (l : List HWord) (κ : Multiset (Sk × Bool) × Sk) : ℤ :=
  ((l.filter fun w => wkey w = κ).map wsgn).sum

/-- **Merging**: a signed sum over words is the sum over the distinct keys with the merged
integer coefficients. -/
@[tmio T, powerlib_foundation] theorem sum_regroup {E : Type*} [AddCommGroup E] (l : List HWord)
    (f : Multiset (Sk × Bool) × Sk → E) :
    (l.map fun w => wsgn w • f (wkey w)).sum = ∑ κ ∈ wkeys l, wcoef l κ • f κ := by
  induction l with
  | nil => simp [wkeys]
  | cons w l ih =>
    have hz : ∀ κ ∉ wkeys l, wcoef l κ = 0 := by
      intro κ hκ
      rw [wcoef, List.filter_eq_nil_iff.2 fun x hx => by
        have : wkey x ∈ wkeys l := List.mem_toFinset.2 (List.mem_map_of_mem hx)
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hκ this]
      rfl
    have hc : ∀ κ, wcoef (w :: l) κ = (if wkey w = κ then wsgn w else 0) + wcoef l κ := by
      intro κ
      simp only [wcoef, List.filter_cons, decide_eq_true_eq]
      split_ifs <;> simp
    rw [List.map_cons, List.sum_cons, ih,
      show wkeys (w :: l) = insert (wkey w) (wkeys l) by simp [wkeys]]
    simp only [hc, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_insert_self _ _)]
    congr 1
    by_cases hm : wkey w ∈ wkeys l
    · rw [Finset.insert_eq_of_mem hm]
    · rw [Finset.sum_insert hm, hz _ hm, zero_smul, zero_add]

/-- The values of the words of a list, merged. -/
@[tmio T, powerlib_foundation] private theorem sum_wval_regroup (G : IData Y) (l : List HWord)
    (m : ℤ) : (l.map fun w => wval G w m).sum =
      ∑ κ ∈ wkeys l, ((wcoef l κ : ℤ) : ℂ) • keyVal G κ m := by
  rw [List.map_congr_left fun w _ => wval_key G w m]
  simp only [Int.cast_smul_eq_zsmul]
  exact sum_regroup l fun κ => keyVal G κ m

/-- **`c_n` over all harmonics, collected**: under the hypotheses of
`CoupledWordSeries.cG_words`, `c_n(m) = ∑_{κ ∈ keys (cP n)} coef κ · keyVal κ m`, a sum over the
distinct keys (atoms and skeleton) of the pruned words with integer coefficients. -/
@[tmio T, powerlib_foundation] theorem cG_collected (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g < n, Summable fun h => ‖G.K g h‖ ^ 2) (m : ℤ) :
    G.cG n m = ∑ κ ∈ wkeys (cP n), ((wcoef (cP n) κ : ℤ) : ℂ) • keyVal G κ m := by
  rw [(cG_words G hν n hK).2 m, wordSum]
  have hs : ∀ w ∈ cW n, ∑' x : w.Sl, w.ev G x m = wval G w m := by
    intro w hw
    refine (tsum_ev_eq_wval G hν w (fun v hv r => ?_) m).2
    obtain ⟨j, hj, hvj⟩ := (ksub_mem n).1 w hw v hv
    exact (coeffs_words G hν j fun g hg => hK g (by omega)).1 v hvj r
  rw [List.map_congr_left hs, ← (prune_eq n).1, ← sum_wval_regroup]
  exact sum_filter_of_zero _ _ _ fun w _ hw => wval_vanish G w (by simpa using hw) m

/-- **`a_j`, `b_j` over all harmonics, collected, for every `j`**: under the hypotheses of
`CoupledWordSeries.coeffs_words`,
`a_{n+1} = ∑_{κ ∈ keys (dP n)} coef κ · (keyVal κ 1)_p` and
`b_{n+1} = ∑_{κ ∈ keys (dP n)} coef κ · (keyVal κ (−1))_q`. -/
@[tmio T, powerlib_foundation] theorem coeffs_collected (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g ≤ n, Summable fun h => ‖G.K g h‖ ^ 2) :
    G.aG (n + 1) = ∑ κ ∈ wkeys (dP n), ((wcoef (dP n) κ : ℤ) : ℂ) * keyVal G κ 1 (Sum.inl 0) ∧
    G.bG (n + 1) = ∑ κ ∈ wkeys (dP n), ((wcoef (dP n) κ : ℤ) : ℂ) *
      keyVal G κ (-1) (Sum.inl 1) := by
  obtain ⟨hsum, ha, hb⟩ := coeffs_words G hν n hK
  have hs : ∀ u ∈ dW n, ∀ m, ∑' x : u.Sl, u.ev G x m = wval G u m := by
    intro u hu m
    refine (tsum_ev_eq_wval G hν u (fun v hv r => ?_) m).2
    obtain ⟨j, hj, hvj⟩ := (ksub_mem n).2 u hu v hv
    exact (coeffs_words G hν j fun g hg => hK g (by omega)).1 v hvj r
  have hcomp : ∀ (m : ℤ) (i : Fin 2 ⊕ Y),
      ((dW n).map fun u => ∑' x : u.Sl, u.ev G x m i).sum =
        ∑ κ ∈ wkeys (dP n), ((wcoef (dP n) κ : ℤ) : ℂ) * keyVal G κ m i := by
    intro m i
    have e1 : ((dW n).map fun u => ∑' x : u.Sl, u.ev G x m i) =
        (dW n).map fun u => wval G u m i := by
      refine List.map_congr_left fun u hu => ?_
      rw [← Pi.tsum_apply (hsum u hu m).of_norm, hs u hu m]
    have e2 : ((dW n).map fun u => wval G u m i).sum =
        ((dW n).map fun u => wval G u m).sum i := by
      have h := map_list_sum (Pi.evalAddMonoidHom (fun _ : Fin 2 ⊕ Y => ℂ) i)
        ((dW n).map fun u => wval G u m)
      rw [List.map_map] at h
      exact h.symm
    have hz : ((dW n).map fun u => wval G u m).sum = ((dP n).map fun u => wval G u m).sum := by
      rw [← (prune_eq n).2]
      exact sum_filter_of_zero _ _ _ fun w _ hw => wval_vanish G w (by simpa using hw) m
    rw [e1, e2, hz, sum_wval_regroup, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨by rw [ha, hcomp], by rw [hb, hcomp]⟩

/-- **`a_j`, `b_j` of the coupled block core over all harmonics, collected, for every `j`**: for
`ω ≠ 0` and remainder harmonics `R̂_g` in `ℓ²` for `g < n`, `a_{n+1}`, `b_{n+1}` of
`physCoupledI P Q A_s ω A₀' A₁ R̂` are the sums over the distinct keys of `dP n` of
`coef κ · (keyVal κ (±1))_{p,q}`. -/
@[tmio T, powerlib_foundation] theorem coeffs_collected_physCoupledI {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (n : ℕ)
    (hR : ∀ g < n, Summable fun h => ‖Rh g h‖ ^ 2) :
    (physCoupledI P Q As ω A0' A1 Rh).aG (n + 1) = ∑ κ ∈ wkeys (dP n),
      ((wcoef (dP n) κ : ℤ) : ℂ) * keyVal (physCoupledI P Q As ω A0' A1 Rh) κ 1 (Sum.inl 0) ∧
    (physCoupledI P Q As ω A0' A1 Rh).bG (n + 1) = ∑ κ ∈ wkeys (dP n),
      ((wcoef (dP n) κ : ℤ) : ℂ) * keyVal (physCoupledI P Q As ω A0' A1 Rh) κ (-1)
        (Sum.inl 1) :=
  coeffs_collected _ (div_ne_zero hω two_ne_zero) n (phys_l2 P Q As ω A0' A1 Rh hR)

/-! ## The recursion of the pruned word sums; finite truncations -/

/-- The sum of the values of a list of words at the harmonic `m`. -/
def wvSum (G : IData Y) (l : List HWord) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  (l.map fun w => wval G w m).sum

/-- A sum over a `flatMap` is the sum of the sums. -/
@[tmio T, powerlib_foundation] private theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The values of the solves of shift and pump terms, summed. -/
@[tmio T, powerlib_foundation] private theorem wv_ab (G : IData Y) (l₁ l₂ : List HWord)
    (m : ℤ) : wvSum G (l₁.flatMap fun u => l₂.flatMap fun w => [.s (.a u w), .s (.b u w)]) m =
      G.base.solve m (-(wvSum G l₁ 1 (Sum.inl 0)) • wvSum G l₂ m +
        -(wvSum G l₁ (-1) (Sum.inl 1)) • cj (wvSum G l₂ (-m))) := by
  have hadd : ∀ v v', G.base.solve m v + G.base.solve m v' = G.base.solve m (v + v') :=
    fun v v' => ((solveHom G.base m).map_add v v').symm
  have e : ∀ l l' : List HWord, wvSum G (l ++ l') m = wvSum G l m + wvSum G l' m := by
    intro l l'; simp [wvSum]
  induction l₁ with
  | nil =>
    simp only [wvSum, List.flatMap_nil, List.map_nil, List.sum_nil, Pi.zero_apply, neg_zero,
      zero_smul, add_zero]
    exact (HData.solve_zero _ m).symm
  | cons u l ih =>
    have h1 : wvSum G (l₂.flatMap fun w => [HWord.s (.a u w), .s (.b u w)]) m =
        G.base.solve m (-(wval G u 1 (Sum.inl 0)) • wvSum G l₂ m +
          -(wval G u (-1) (Sum.inl 1)) • cj (wvSum G l₂ (-m))) := by
      clear ih
      induction l₂ with
      | nil =>
        simp only [wvSum, List.flatMap_nil, List.map_nil, List.sum_nil, smul_zero, cj_zero,
          add_zero]
        exact (HData.solve_zero _ m).symm
      | cons w l₂ ih2 =>
        rw [List.flatMap_cons, e, ih2]
        simp only [wvSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          wval]
        rw [hadd, hadd]
        congr 1
        simp only [cj_add, smul_add]
        abel
    rw [List.flatMap_cons, e, ih, h1, hadd]
    congr 1
    simp only [wvSum, List.map_cons, List.sum_cons, Pi.add_apply, neg_add, add_smul]
    abel

/-- The solve of a list sum. -/
@[tmio T, powerlib_foundation] private theorem solve_list_sum (D : HData Y) (m : ℤ) {α : Type*}
    (l : List α) (F : α → Fin 2 ⊕ Y → ℂ) :
    (l.map fun j => D.solve m (F j)).sum = D.solve m (l.map F).sum := by
  have h := map_list_sum (solveHom D m) (l.map F)
  rw [List.map_map] at h
  exact h.symm

/-- A list sum of finite sums is the finite sum of the list sums. -/
@[tmio T, powerlib_foundation] private theorem list_sum_finset_sum {α ι M : Type*}
    [AddCommMonoid M] (l : List α) (s : Finset ι) (F : ι → α → M) :
    (l.map fun a => ∑ i ∈ s, F i a).sum = ∑ i ∈ s, (l.map (F i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

/-- **The recursion of the pruned word sums.** For kernels supported on the harmonics
`|h| ≤ L`, the sums `C_n(m) = ∑_{w ∈ cP n} wval w m` and `D_n(m) = ∑_{u ∈ dP n} wval u m` satisfy
`C₀ = c₀`, `D_n(m) = ∑_{g ≤ n} ∑_{|h| ≤ L} K_{g,h} C_{n−g}(m − 2h)` and
`C_{n+1}(m) = S_m (D_n(m) − ∑_{j<n} ((D_j(1))_p C_{n−j}(m) + (D_j(−1))_q cj C_{n−j}(−m)))`,
derived from the words alone. -/
@[tmio T, powerlib_foundation] theorem wordSum_pruned_rec (G : IData Y) (L : ℕ)
    (hfin : ∀ g h, h ∉ hR L → G.K g h = 0) (n : ℕ) (m : ℤ) :
    wvSum G (cP 0) m = c0 m ∧
    wvSum G (dP n) m = ∑ g ∈ range (n + 1), ∑ h ∈ hR L,
      G.K g h *ᵥ wvSum G (cP (n - g)) (m - 2 * h) ∧
    wvSum G (cP (n + 1)) m = G.base.solve m (wvSum G (dP n) m - ∑ j ∈ range n,
      (wvSum G (dP j) 1 (Sum.inl 0) • wvSum G (cP (n - j)) m +
        wvSum G (dP j) (-1) (Sum.inl 1) • cj (wvSum G (cP (n - j)) (-m)))) := by
  have hk : ∀ g w r, wval G (.k g w) r = ∑ h ∈ hR L, G.K g h *ᵥ wval G w (r - 2 * h) := by
    intro g w r
    show ∑' h, G.K g h *ᵥ wval G w (r - 2 * h) = _
    exact tsum_eq_sum fun h hh => by rw [hfin g h hh, Matrix.zero_mulVec]
  have hD : ∀ n r, wvSum G (dP n) r = ∑ g ∈ range (n + 1), ∑ h ∈ hR L,
      G.K g h *ᵥ wvSum G (cP (n - g)) (r - 2 * h) := by
    intro n r
    have hr : ∀ F : ℕ → Fin 2 ⊕ Y → ℂ,
        ∑ g ∈ range (n + 1), F g = ((List.range (n + 1)).map F).sum := fun F => by
      rw [Finset.sum_eq_multiset_sum]; rfl
    rw [wvSum, dP, sum_map_flatMap, hr]
    congr 1
    refine List.map_congr_left fun g _ => ?_
    rw [List.map_map]
    simp only [Function.comp_def, hk]
    rw [list_sum_finset_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have := map_list_sum (Matrix.mulVecLin (G.K g h))
      ((cP (n - g)).map fun w => wval G w (r - 2 * h))
    rw [List.map_map] at this
    exact this.symm
  refine ⟨by simp [wvSum, cP, wval], hD n m, ?_⟩
  have hr : ∀ F : ℕ → Fin 2 ⊕ Y → ℂ,
      ∑ j ∈ range n, F j = ((List.range n).map F).sum := fun F => by
    rw [Finset.sum_eq_multiset_sum]; rfl
  rw [wvSum, cP_succ, List.map_append, List.sum_append, List.map_map, sum_map_flatMap]
  have hs : ((dP n).map ((fun w => wval G w m) ∘ HWord.s)).sum =
      G.base.solve m (wvSum G (dP n) m) := by
    have := map_list_sum (solveHom G.base m) ((dP n).map fun w => wval G w m)
    rw [List.map_map] at this
    exact this.symm
  rw [hs]
  have hj : ∀ j, (((dP j).flatMap fun u => (cP (n - j)).flatMap fun w =>
      [HWord.s (.a u w), .s (.b u w)]).map (fun w => wval G w m)).sum =
      G.base.solve m (-(wvSum G (dP j) 1 (Sum.inl 0) • wvSum G (cP (n - j)) m +
        wvSum G (dP j) (-1) (Sum.inl 1) • cj (wvSum G (cP (n - j)) (-m)))) := by
    intro j
    rw [← wvSum, wv_ab]
    congr 1
    simp only [neg_smul]
    abel
  rw [List.map_congr_left fun j _ => hj j, solve_list_sum]
  have hadd : ∀ v v', G.base.solve m v + G.base.solve m v' = G.base.solve m (v + v') :=
    fun v v' => ((solveHom G.base m).map_add v v').symm
  rw [hadd, ← hr, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The solve absorbs the leading terms: `S_m (v − (x c₀(m) + y cj c₀(−m))) = S_m v`. -/
@[tmio T, powerlib_foundation] private theorem solve_sub_lead (D : HData Y) (m : ℤ)
    (v : Fin 2 ⊕ Y → ℂ) (x y : ℂ) :
    D.solve m (v - (x • (c0 m : Fin 2 ⊕ Y → ℂ) + y • cj (c0 (-m)))) = D.solve m v := by
  have hadd : ∀ v v', D.solve m (v + v') = D.solve m v + D.solve m v' :=
    fun v v' => (solveHom D m).map_add v v'
  rw [sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul, hadd, hadd, solve_c0, solve_cj_c0,
    add_zero, add_zero]

/-- **The pruned word sums are the coefficients of the finite truncation.** For kernels supported
on the harmonics `|h| ≤ L`, `∑_{w ∈ cP n} wval w m` is `c_n(m)` of the finite graded recursion
`IData.trunc L`, and `(∑_{u ∈ dP n} wval u 1)_p`, `(∑_{u ∈ dP n} wval u (−1))_q` are its
`a_{n+1}`, `b_{n+1}` (by induction through `wordSum_pruned_rec`, without `IData.cG`). -/
@[tmio T, powerlib_foundation] theorem wordSum_trunc (G : IData Y) (L : ℕ)
    (hfin : ∀ g h, h ∉ hR L → G.K g h = 0) (n : ℕ) :
    (∀ m, wvSum G (cP n) m = (G.trunc L).cG n m) ∧
    (G.trunc L).aG (n + 1) = wvSum G (dP n) 1 (Sum.inl 0) ∧
    (G.trunc L).bG (n + 1) = wvSum G (dP n) (-1) (Sum.inl 1) := by
  set T := G.trunc L with hT
  have hdrive : ∀ n, (∀ k ≤ n, ∀ m, wvSum G (cP k) m = T.cG k m) →
      ∀ m, T.drive T.cG n m = wvSum G (dP n) m := by
    intro n hc m
    rw [(wordSum_pruned_rec G L hfin n m).2.1, GData.drive]
    refine Finset.sum_congr rfl fun g hg => ?_
    have := Finset.mem_range.1 hg
    show ∑ h ∈ hR L, G.K g h *ᵥ T.cG (n - g) (m - 2 * h) = _
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hc (n - g) (by omega)]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc : ∀ m, wvSum G (cP n) m = T.cG n m := by
    intro m
    rcases n with _ | n
    · rw [(wordSum_pruned_rec G L hfin 0 m).1, GData.cG_zero]
    · have hck : ∀ k ≤ n, ∀ m, wvSum G (cP k) m = T.cG k m := fun k hk => (ih k (by omega)).1
      rw [(wordSum_pruned_rec G L hfin n m).2.2, GData.cG_succ, GData.rhsG, GData.rhsD,
        Finset.sum_range_succ, Finset.sum_range_succ', hdrive n hck m]
      simp only [GData.aD, GData.bD, zero_smul, add_zero, Nat.sub_self, GData.cG_zero]
      rw [show (T.base : HData Y) = G.base from rfl, sub_add_eq_sub_sub, solve_sub_lead]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [show n + 1 - (j + 1) = n - j by omega, hdrive j (fun k hk => hck k (by omega)) 1,
        hdrive j (fun k hk => hck k (by omega)) (-1), hck (n - j) (by omega) m,
        hck (n - j) (by omega) (-m)]
  have hck : ∀ k ≤ n, ∀ m, wvSum G (cP k) m = T.cG k m := fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact (ih k hk).1
    · exact hc
  refine ⟨hc, ?_, ?_⟩
  · show T.drive T.cG n 1 (Sum.inl 0) = _
    rw [hdrive n hck]
  · show T.drive T.cG n (-1) (Sum.inl 1) = _
    rw [hdrive n hck]

end powerlib.ParametricResonance.CoupledWordCollected
