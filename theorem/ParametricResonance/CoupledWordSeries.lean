import theorem.ParametricResonance.CoupledFourthSeries

/-! # Coupled block cores over all harmonics: every `a_j`, `b_j` as a series over words

`CoupledUnboundedLimits.coupled_unbounded_tendsto` identifies the limits of `a_j`, `b_j` along
approximants with unbounded harmonic order as `a_j`, `b_j` of the recursion over all harmonics
(`IData.aG`, `IData.bG` of `physCoupledI … R̂`), and `CoupledFourthSeries` writes `a₄`, `b₄` as the
truncation `|h| ≤ 3` plus an explicit series. This file expands the recursion for every order:
`c_n`, `a_j`, `b_j` are finite sums, over an explicit finite set of words, of absolutely
convergent series whose terms are products of the kernels `K_{g,h}`, the harmonic solve and
conjugations.

* Words (`HWord`, `HWord.Sl`, `HWord.ev`): `e` (the leading coefficient `c₀`), `k g w` (a letter
  `K_{g,h}` acting on `w` at the harmonic `m − 2h`, with a new summation index `h ∈ ℤ`), `s w`
  (the harmonic solve `S_m`), `a u w` (`−(u at 1)_p · w`), `b u w` (`−(u at −1)_q · cj (w at −m)`).
  The indices of a word are one harmonic per letter `k` (`HWord.Sl`, an iterated product of `ℤ`);
  each leaf `e` pins one of them (`c₀(m) ≠ 0` only at `m = 1`), so a word with `r` letters and
  `ℓ` leaves is an `(r − ℓ)`-fold series; the words of `d_{j−1}` have at most `j` letters
  (`HWord.letters`, `letters_le`), so `a_j`, `b_j` are at most `(j − 1)`-fold series.
* Word sets (`cW`, `dW`, `cW_succ`): `cW 0 = [e]`, `dW n = [k g w | g ≤ n, w ∈ cW (n − g)]`,
  `cW (n+1) = [s u | u ∈ dW n] ++ [s (a u w), s (b u w) | j ≤ n, u ∈ dW j, w ∈ cW (n − j)]`, the
  shape of the recursion `c_{n+1}(m) = S_m(d_n(m) − ∑_j (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m)))`.
  Their sizes are `|cW n| = 1, 3, 18, 126, 972, …` and `|dW n| = 1, 4, 22, 148, 1120, …`.
* `cG_words`, `coeffs_words`: for `ν ≠ 0` and the kernels of the grades `g ≤ n` in `ℓ²`, every
  word series is absolutely summable (with `(1 + |m|) ∑'‖·‖` bounded for the words of `c_n`) and
  `c_n(m) = ∑_{w∈cW n} ∑'_x w(x, m)`, `a_{n+1} = ∑_{u∈dW n} ∑'_x (u(x, 1))_p`,
  `b_{n+1} = ∑_{u∈dW n} ∑'_x (u(x, −1))_q`. `coeffs_words_physCoupledI`: the same for the coupled
  block core, letters `K_{0,0} = C`, `K_{0,±1} = A_±` and `K_{g+1,h} = modU Q R̂_{g,h} P modV`, for
  every `j`, with `R̂_g` in `ℓ²` for `g < j − 1`.
* `coeffs_words_tail`, `coeffs_words_tail_physCoupledI`: for every harmonic order `L`,
  `a_{n+1} = a_{n+1}^{(L)} + ∑_{u∈dW n} ∑'_{x outside} (u(x, 1))_p` (and `b`), the truncation
  `|h| ≤ L` (`IData.trunc L`, `physCoupledN … L R̂`) plus the word series over the indices with
  a harmonic `|h| > L` (`HWord.inside`, `cutI`).
* Checks against the existing closed forms: `coeffs_two_words_physCoupledI` derives from the four
  words of `d₁` (`dW_one`) the formulas `a₂ = a₂⁰ + (modU Q R̂_{0,0} P modV)_{pp}`,
  `b₂ = b₂⁰ + (modU Q R̂_{0,−1} P modV)_{qp}` of `CoupledSecondCoeffs.aG_two_physCoupledN`,
  `bG_two_physCoupledN` over all harmonics (with `coeffs_eq_of_lin`: data over all harmonics with
  finitely many harmonics is graded data of finite order); `coeffs_four_words`,
  `coeffs_four_words_physCoupledI`: at `j = 4`, `L = 3` the word tail is the quadratic series of
  `CoupledFourthSeries.aG_four_series`, `bG_four_series`.

Scope.
* Generic mathematics; no model family.
* Hypotheses: `ν ≠ 0` and `∑_h ‖K_{g,h}‖² < ∞` for the grades `g ≤ n` that `a_{n+1}`, `b_{n+1}`
  read (for `physCoupledI`: `ω ≠ 0`, `R̂_g` in `ℓ²` for `g < n`). The series are absolutely
  convergent over the full index type of each word, terms that vanish by a pin included. The
  `a₄`, `b₄` check `coeffs_four_words` assumes grades `1, 2, 3` in `ℓ²` (`aG_four_series` needs
  grade `1` only).
* The words are not collected here: equal monomials of different words are not merged, and words
  whose terms vanish identically (e.g. `s` of a term at `m = 1` along `p`) are kept. The number of
  words grows geometrically with the order (see above). The pruned and merged form, for every
  order, is in `CoupledWordCollected` (`cG_collected`, `coeffs_collected`).
* Vectors carry the sup norm and matrices the `ℓ∞` operator norm.

Source: the wave-16 question of this library (closed limits `a_j`, `b_j` of `physCoupledI` for
`j ≥ 5`, left open in `theorem/ParametricResonance/CoupledFourthSeries.lean`, Scope);
`CoupledUnboundedLimits.IData.cG_zero_succ`, `CoupledUnboundedCoeffs.solve_decay`,
`CoupledUnboundedCoeffs.exists_weight_bound`, `CoupledSecondCoeffs.continuous_solve`,
`CoupledFourthSeries.aG_four_series`, `CoupledFourthSeries.bG_four_series`
(`theorem/ParametricResonance/CoupledUnboundedLimits.lean`,
`theorem/ParametricResonance/CoupledUnboundedCoeffs.lean`,
`theorem/ParametricResonance/CoupledSecondCoeffs.lean`,
`theorem/ParametricResonance/CoupledFourthSeries.lean`); Mathlib's `Summable.tsum_prod`,
`summable_prod_of_nonneg`, `tsum_smul_tsum`, `Summable.map_tsum`; Yakubovich–Starzhinskii,
*Linear Differential Equations with Periodic Coefficients* (harmonic balance).

Results.
* `HWord` (inductive), `HWord.Sl`, `HWord.ev`, `HWord.letters`, `HWord.inside`, `cW`, `dW`,
  `wordSum`, `solveHom`, `cjHom`, `cutI` — words, their indices, terms and word sets
  (definitions).
* `cW_succ`, `dW_one`, `letters_le` — the word sets and the word lengths.
* `cG_words`, `coeffs_words` — `c_n`, `a_j`, `b_j` over all harmonics as series over words, with
  absolute summability.
* `val_k`, `val_s`, `val_a`, `val_b`, `phys_l2` — the series of one letter; the kernels of the
  coupled block core in `ℓ²`.
* `coeffs_words_physCoupledI` — the same for the coupled block core, every `j`.
* `coeffs_eq_of_lin` — data over all harmonics acting as graded data of finite order has its
  recursion.
* `coeffs_words_tail`, `coeffs_words_tail_physCoupledI` — finite truncation plus word tail.
* `coeffs_two_words_physCoupledI` — `a₂`, `b₂` from the words.
* `coeffs_four_words`, `coeffs_four_words_physCoupledI` — at fourth order the word tail is the
  series of `CoupledFourthSeries`.

Corrections.
None: an explicit form of `CoupledUnboundedLimits.IData.aG j`, `IData.bG j` for every `j`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledWordSeries

open Matrix Complex Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData coreData modU modV c0 cj c0_ne cj_add cj_zero norm_cj_le)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (grade0)
open CoupledAllOrders (physCoupledN)
open CoupledUnboundedLimits (IData physCoupledI)
open CoupledUnboundedCoeffs (solve_decay exists_weight_bound)
open CoupledSecondCoeffs (continuous_solve)

set_option linter.unusedSimpArgs false

/-- **Harmonic words**: the shapes of the terms of the recursion over all harmonics. `e` is the
leading coefficient `c₀`; `k g w` the letter `K_{g,h}` of grade `g` applied to `w` at the harmonic
`m − 2h` (`h` a new summation index); `s w` the harmonic solve `S_m`; `a u w` the shift term
`−(u at 1)_p · w`; `b u w` the pump term `−(u at −1)_q · cj (w at −m)`. -/
inductive HWord
  /-- The leading coefficient `c₀`. -/
  | e : HWord
  /-- A letter `K_{g,h}` of grade `g` applied to `w` at `m − 2h`. -/
  | k (g : ℕ) (w : HWord) : HWord
  /-- The harmonic solve `S_m` of `w`. -/
  | s (w : HWord) : HWord
  /-- The shift term `−(u at 1)_p · (w at m)`. -/
  | a (u w : HWord) : HWord
  /-- The pump term `−(u at −1)_q · cj (w at −m)`. -/
  | b (u w : HWord) : HWord

namespace HWord

/-- The summation indices of a word: one harmonic `h ∈ ℤ` for every letter `k`. -/
def Sl : HWord → Type
  | e => Unit
  | k _ w => ℤ × w.Sl
  | s w => w.Sl
  | a u w => u.Sl × w.Sl
  | b u w => u.Sl × w.Sl

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The term of a word** at the indices `x` and the harmonic `m`: `c₀(m)` for `e`,
`K_{g,h} (w at m − 2h)` for `k g w`, `S_m (w at m)` for `s w`, `−(u at 1)_p · (w at m)` for
`a u w` and `−(u at −1)_q · cj (w at −m)` for `b u w`. -/
def ev (G : IData Y) : (w : HWord) → w.Sl → ℤ → Fin 2 ⊕ Y → ℂ
  | e, _, m => c0 m
  | k g w, x, m => G.K g x.1 *ᵥ w.ev G x.2 (m - 2 * x.1)
  | s w, x, m => G.base.solve m (w.ev G x m)
  | a u w, x, m => -(u.ev G x.1 1 (Sum.inl 0)) • w.ev G x.2 m
  | b u w, x, m => -(u.ev G x.1 (-1) (Sum.inl 1)) • cj (w.ev G x.2 (-m))

/-- The number of letters `k` of a word: the number of its harmonic indices. -/
def letters : HWord → ℕ
  | e => 0
  | k _ w => w.letters + 1
  | s w => w.letters
  | a u w => u.letters + w.letters
  | b u w => u.letters + w.letters

/-- Whether every harmonic index of `x` lies in `|h| ≤ L`. -/
def inside (L : ℕ) : (w : HWord) → w.Sl → Bool
  | e, _ => true
  | k _ w, x => decide (x.1 ∈ hR L) && w.inside L x.2
  | s w, x => w.inside L x
  | a u w, x => u.inside L x.1 && w.inside L x.2
  | b u w, x => u.inside L x.1 && w.inside L x.2

end HWord

/-- **The words of the harmonic coefficients `c_n`**: `c₀` is the word `e`; the words of `c_{n+1}`
are `s u` for the words `u` of the forcing `d_n`, and `s (a u w)`, `s (b u w)` for the words `u`
of `d_j` and `w` of `c_{n−j}`, `j ≤ n`. -/
def cW : ℕ → List HWord
  | 0 => [.e]
  | n + 1 =>
    let C : ℕ → List HWord := fun i => if _ : i ≤ n then cW i else []
    let D : ℕ → List HWord := fun j =>
      (List.range (j + 1)).flatMap fun g => (C (j - g)).map (.k g)
    (D n).map .s ++ (List.range (n + 1)).flatMap fun j =>
      (D j).flatMap fun u => (C (n - j)).flatMap fun w => [.s (.a u w), .s (.b u w)]
termination_by n => n
decreasing_by omega

/-- **The words of the forcing `d_n`**: `k g w` for `g ≤ n` and the words `w` of `c_{n−g}`. -/
def dW (n : ℕ) : List HWord := (List.range (n + 1)).flatMap fun g => (cW (n - g)).map (.k g)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The sum of the series of a list of words at the harmonic `m`. -/
def wordSum (G : IData Y) (l : List HWord) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  (l.map fun w => ∑' x : w.Sl, w.ev G x m).sum

/-- The words of `c_{n+1}`. -/
@[tmio T, powerlib_foundation] theorem cW_succ (n : ℕ) :
    cW (n + 1) = (dW n).map .s ++ (List.range (n + 1)).flatMap fun j =>
      (dW j).flatMap fun u => (cW (n - j)).flatMap fun w => [.s (.a u w), .s (.b u w)] := by
  rw [cW]
  simp only [dW]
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

/-- **Word lengths**: a word of `c_n` has at most `n` letters, a word of `d_n` at most `n + 1`;
so `a_j`, `b_j` are series over at most `j` harmonic indices, one of which is pinned by the
leaf `e`. -/
@[tmio T, powerlib_foundation] theorem letters_le (n : ℕ) :
    (∀ w ∈ cW n, w.letters ≤ n) ∧ ∀ u ∈ dW n, u.letters ≤ n + 1 := by
  have hd : ∀ n, (∀ k ≤ n, ∀ w ∈ cW k, w.letters ≤ k) → ∀ u ∈ dW n, u.letters ≤ n + 1 := by
    intro n hc u hu
    simp only [dW, List.mem_flatMap, List.mem_range, List.mem_map] at hu
    obtain ⟨g, hg, w, hw, rfl⟩ := hu
    have := hc (n - g) (Nat.sub_le _ _) w hw
    show w.letters + 1 ≤ n + 1
    omega
  have hc : ∀ n, ∀ w ∈ cW n, w.letters ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · intro w hw
      rw [cW, List.mem_singleton] at hw
      subst hw
      exact le_rfl
    · intro w hw
      rw [cW_succ] at hw
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, w', hw', rfl | rfl⟩
      · exact hd n (fun k hk => ih k (by omega)) u hu
      · have h1 := hd j (fun k hk => ih k (by omega)) u hu
        have h2 := ih (n - j) (by omega) w' hw'
        show u.letters + w'.letters ≤ n + 1
        omega
      · have h1 := hd j (fun k hk => ih k (by omega)) u hu
        have h2 := ih (n - j) (by omega) w' hw'
        show u.letters + w'.letters ≤ n + 1
        omega
  exact ⟨hc n, hd n fun k _ => hc k⟩

/-! ## Absolute summability of the word series -/

/-- The leading word `e` decays: `(1 + |m|) ‖c₀(m)‖ ≤ 2 ‖e_p‖`. -/
@[tmio T, powerlib_foundation] private theorem dec_e (G : IData Y) :
    ∃ W, ∀ m : ℤ, Summable (fun x => ‖HWord.e.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖HWord.e.ev G x m‖ ≤ W := by
  refine ⟨2 * ‖(c0 1 : Fin 2 ⊕ Y → ℂ)‖, fun m => ⟨?_, ?_⟩⟩
  · exact (Summable.of_finite : Summable fun _ : Unit => ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖)
  show (1 + |(m : ℝ)|) * ∑' _x : Unit, ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖ ≤ _
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  by_cases hm : m = 1
  · subst hm; norm_num
  · rw [c0_ne hm, norm_zero, mul_zero]; positivity

/-- A letter `k g` on a decaying word gives a bounded word, for `K_g` in `ℓ²`. -/
@[tmio T, powerlib_foundation] private theorem bnd_k (G : IData Y) {g : ℕ}
    (hK : Summable fun h => ‖G.K g h‖ ^ 2) {w : HWord} {W : ℝ}
    (hw : ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) :
    ∃ B, ∀ m : ℤ, Summable (fun x => ‖(HWord.k g w).ev G x m‖) ∧
      ∑' x, ‖(HWord.k g w).ev G x m‖ ≤ B := by
  have hW0 : 0 ≤ W := (mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)).trans
    (hw 0).2
  obtain ⟨ζ, hζ0, hζ⟩ := exists_weight_bound
  refine ⟨(∑' h, ‖G.K g h‖ ^ 2 + W ^ 2 * ζ ^ 2) / 2, fun m => ?_⟩
  set wt : ℤ → ℝ := fun h => 1 / (1 + |((m - 2 * h : ℤ) : ℝ)|) with hwt
  have hw0 : ∀ h, 0 ≤ wt h := fun h => by positivity
  have hsw : Summable fun h => wt h ^ 2 := by
    refine summable_of_sum_le (c := ζ ^ 2) (fun h => by positivity) fun T => ?_
    have hinj : Set.InjOn (fun h : ℤ => m - 2 * h) T := fun a _ b _ hab => by
      simp only at hab; omega
    calc ∑ h ∈ T, wt h ^ 2 = ∑ k ∈ T.image (fun h => m - 2 * h), (1 / (1 + |(k : ℝ)|)) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ζ ^ 2 := hζ _
  have hswle : ∑' h, wt h ^ 2 ≤ ζ ^ 2 := by
    refine hsw.tsum_le_of_sum_le fun T => ?_
    have hinj : Set.InjOn (fun h : ℤ => m - 2 * h) T := fun a _ b _ hab => by
      simp only at hab; omega
    calc ∑ h ∈ T, wt h ^ 2 = ∑ k ∈ T.image (fun h => m - 2 * h), (1 / (1 + |(k : ℝ)|)) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ζ ^ 2 := hζ _
  -- the majorant `‖K_h‖ ‖w at m − 2h‖`
  have hf0 : ∀ p : ℤ × w.Sl, 0 ≤ ‖G.K g p.1‖ * ‖w.ev G p.2 (m - 2 * p.1)‖ := fun p => by
    positivity
  have hfib : ∀ h, ∑' x, ‖G.K g h‖ * ‖w.ev G x (m - 2 * h)‖ ≤
      (‖G.K g h‖ ^ 2 + W ^ 2 * wt h ^ 2) / 2 := by
    intro h
    rw [tsum_mul_left]
    have h1 : (1 + |((m - 2 * h : ℤ) : ℝ)|) * ∑' x, ‖w.ev G x (m - 2 * h)‖ ≤ W := (hw _).2
    have h2 : ∑' x, ‖w.ev G x (m - 2 * h)‖ ≤ W * wt h := by
      rw [hwt]; simp only
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    have h3 : ‖G.K g h‖ * ∑' x, ‖w.ev G x (m - 2 * h)‖ ≤ ‖G.K g h‖ * (W * wt h) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    nlinarith [sq_nonneg (‖G.K g h‖ - W * wt h)]
  have hbs : Summable fun h => (‖G.K g h‖ ^ 2 + W ^ 2 * wt h ^ 2) / 2 :=
    (hK.add (hsw.mul_left (W ^ 2))).div_const 2
  have hfs : Summable fun p : ℤ × w.Sl => ‖G.K g p.1‖ * ‖w.ev G p.2 (m - 2 * p.1)‖ := by
    refine (summable_prod_of_nonneg hf0).2 ⟨fun h => (hw (m - 2 * h)).1.mul_left ‖G.K g h‖, ?_⟩
    exact Summable.of_nonneg_of_le (fun h => tsum_nonneg fun x => hf0 (h, x)) hfib hbs
  have hle : ∀ p : ℤ × w.Sl, ‖(HWord.k g w).ev G p m‖ ≤
      ‖G.K g p.1‖ * ‖w.ev G p.2 (m - 2 * p.1)‖ := fun p =>
    Matrix.linfty_opNorm_mulVec _ _
  have hs : Summable fun p : ℤ × w.Sl => ‖(HWord.k g w).ev G p m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hfs
  refine ⟨hs, ?_⟩
  calc ∑' p : ℤ × w.Sl, ‖(HWord.k g w).ev G p m‖
      ≤ ∑' p : ℤ × w.Sl, ‖G.K g p.1‖ * ‖w.ev G p.2 (m - 2 * p.1)‖ := hs.tsum_le_tsum hle hfs
    _ = ∑' h, ∑' x, ‖G.K g h‖ * ‖w.ev G x (m - 2 * h)‖ := hfs.tsum_prod
    _ ≤ ∑' h, (‖G.K g h‖ ^ 2 + W ^ 2 * wt h ^ 2) / 2 := hfs.prod.tsum_le_tsum hfib hbs
    _ ≤ (∑' h, ‖G.K g h‖ ^ 2 + W ^ 2 * ζ ^ 2) / 2 := by
        rw [tsum_div_const, hK.tsum_add (hsw.mul_left _), tsum_mul_left]
        have := mul_le_mul_of_nonneg_left hswle (sq_nonneg W)
        linarith

/-- The solve `s` turns a bounded word into a decaying one
(`CoupledUnboundedCoeffs.solve_decay`). -/
@[tmio T, powerlib_foundation] private theorem dec_s (G : IData Y) (hν : G.ν ≠ 0) {w : HWord}
    {B : ℝ} (hw : ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧ ∑' x, ‖w.ev G x m‖ ≤ B) :
    ∃ W, ∀ m : ℤ, Summable (fun x => ‖(HWord.s w).ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖(HWord.s w).ev G x m‖ ≤ W := by
  obtain ⟨C, hC0, hC⟩ := solve_decay G.base hν
  refine ⟨C * B, fun m => ?_⟩
  have hp : 0 < 1 + |(m : ℝ)| := by positivity
  have hle : ∀ x : w.Sl, ‖(HWord.s w).ev G x m‖ ≤ C / (1 + |(m : ℝ)|) * ‖w.ev G x m‖ := by
    intro x
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
    exact hC m _
  have hs : Summable fun x : w.Sl => ‖(HWord.s w).ev G x m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle ((hw m).1.mul_left _)
  refine ⟨hs, ?_⟩
  calc (1 + |(m : ℝ)|) * ∑' x : w.Sl, ‖(HWord.s w).ev G x m‖
      ≤ (1 + |(m : ℝ)|) * ∑' x, C / (1 + |(m : ℝ)|) * ‖w.ev G x m‖ :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle ((hw m).1.mul_left _)) hp.le
    _ = C * ∑' x, ‖w.ev G x m‖ := by rw [tsum_mul_left]; field_simp
    _ ≤ C * B := mul_le_mul_of_nonneg_left (hw m).2 hC0

/-- The shift term `a u w` of a bounded `u` and a decaying `w` decays. -/
@[tmio T, powerlib_foundation] private theorem dec_a (G : IData Y) {u w : HWord} {B W : ℝ}
    (hu : ∀ m : ℤ, Summable (fun x => ‖u.ev G x m‖) ∧ ∑' x, ‖u.ev G x m‖ ≤ B)
    (hw : ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) :
    ∃ W', ∀ m : ℤ, Summable (fun x => ‖(HWord.a u w).ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖(HWord.a u w).ev G x m‖ ≤ W' := by
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => norm_nonneg _).trans (hu 0).2
  refine ⟨B * W, fun m => ?_⟩
  have hfs : Summable fun p : u.Sl × w.Sl => ‖u.ev G p.1 1‖ * ‖w.ev G p.2 m‖ := by
    have h1 := (hu 1).1
    have h2 := (hw m).1
    have h3 := h1.mul_of_nonneg h2 (fun x => norm_nonneg (u.ev G x 1))
      (fun x => norm_nonneg (w.ev G x m))
    exact h3
  have hle : ∀ p : u.Sl × w.Sl, ‖(HWord.a u w).ev G p m‖ ≤
      ‖u.ev G p.1 1‖ * ‖w.ev G p.2 m‖ := by
    intro p
    show ‖-(u.ev G p.1 1 (Sum.inl 0)) • w.ev G p.2 m‖ ≤ _
    rw [norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
  have hs : Summable fun p : u.Sl × w.Sl => ‖(HWord.a u w).ev G p m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hfs
  refine ⟨hs, ?_⟩
  have e : ∑' p : u.Sl × w.Sl, ‖u.ev G p.1 1‖ * ‖w.ev G p.2 m‖ =
      (∑' x, ‖u.ev G x 1‖) * ∑' y, ‖w.ev G y m‖ := by
    have h := (hu 1).1.tsum_mul_tsum (hw m).1 hfs
    exact h.symm
  calc (1 + |(m : ℝ)|) * ∑' p : u.Sl × w.Sl, ‖(HWord.a u w).ev G p m‖
      ≤ (1 + |(m : ℝ)|) * ∑' p : u.Sl × w.Sl, ‖u.ev G p.1 1‖ * ‖w.ev G p.2 m‖ :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle hfs) (by positivity)
    _ = (∑' x, ‖u.ev G x 1‖) * ((1 + |(m : ℝ)|) * ∑' y, ‖w.ev G y m‖) := by rw [e]; ring
    _ ≤ B * W := mul_le_mul (hu 1).2 (hw m).2 (by positivity) hB0

/-- The pump term `b u w` of a bounded `u` and a decaying `w` decays. -/
@[tmio T, powerlib_foundation] private theorem dec_b (G : IData Y) {u w : HWord} {B W : ℝ}
    (hu : ∀ m : ℤ, Summable (fun x => ‖u.ev G x m‖) ∧ ∑' x, ‖u.ev G x m‖ ≤ B)
    (hw : ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) :
    ∃ W', ∀ m : ℤ, Summable (fun x => ‖(HWord.b u w).ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖(HWord.b u w).ev G x m‖ ≤ W' := by
  have hB0 : 0 ≤ B := (tsum_nonneg fun _ => norm_nonneg _).trans (hu 0).2
  refine ⟨B * W, fun m => ?_⟩
  have hfs : Summable fun p : u.Sl × w.Sl => ‖u.ev G p.1 (-1)‖ * ‖w.ev G p.2 (-m)‖ := by
    have h1 := (hu (-1)).1
    have h2 := (hw (-m)).1
    have h3 := h1.mul_of_nonneg h2 (fun x => norm_nonneg (u.ev G x (-1)))
      (fun x => norm_nonneg (w.ev G x (-m)))
    exact h3
  have hle : ∀ p : u.Sl × w.Sl, ‖(HWord.b u w).ev G p m‖ ≤
      ‖u.ev G p.1 (-1)‖ * ‖w.ev G p.2 (-m)‖ := by
    intro p
    show ‖-(u.ev G p.1 (-1) (Sum.inl 1)) • cj (w.ev G p.2 (-m))‖ ≤ _
    rw [norm_smul, norm_neg]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_cj_le _) (norm_nonneg _) (norm_nonneg _)
  have hs : Summable fun p : u.Sl × w.Sl => ‖(HWord.b u w).ev G p m‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hfs
  refine ⟨hs, ?_⟩
  have e : ∑' p : u.Sl × w.Sl, ‖u.ev G p.1 (-1)‖ * ‖w.ev G p.2 (-m)‖ =
      (∑' x, ‖u.ev G x (-1)‖) * ∑' y, ‖w.ev G y (-m)‖ := by
    have h := (hu (-1)).1.tsum_mul_tsum (hw (-m)).1 hfs
    exact h.symm
  have hm := (hw (-m)).2
  push_cast at hm
  rw [abs_neg] at hm
  calc (1 + |(m : ℝ)|) * ∑' p : u.Sl × w.Sl, ‖(HWord.b u w).ev G p m‖
      ≤ (1 + |(m : ℝ)|) * ∑' p : u.Sl × w.Sl, ‖u.ev G p.1 (-1)‖ * ‖w.ev G p.2 (-m)‖ :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hle hfs) (by positivity)
    _ = (∑' x, ‖u.ev G x (-1)‖) * ((1 + |(m : ℝ)|) * ∑' y, ‖w.ev G y (-m)‖) := by rw [e]; ring
    _ ≤ B * W := mul_le_mul (hu (-1)).2 hm (by positivity) hB0

/-! ## The series of a word -/

/-- The harmonic solve `HData.solve m` as an additive map. -/
def solveHom (D : HData Y) (m : ℤ) : (Fin 2 ⊕ Y → ℂ) →+ (Fin 2 ⊕ Y → ℂ) where
  toFun := D.solve m
  map_zero' := D.solve_zero m
  map_add' v w := by
    funext i
    rcases i with i | y
    · fin_cases i <;> simp [HData.solve, add_div]
    · simp only [HData.solve, Sum.elim_inr, Pi.add_apply]
      rw [← Pi.add_apply, ← Matrix.mulVec_add]; rfl

/-- The conjugation `cj` as an additive map. -/
def cjHom : (Fin 2 ⊕ Y → ℂ) →+ (Fin 2 ⊕ Y → ℂ) where
  toFun := cj
  map_zero' := cj_zero
  map_add' := cj_add

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` is continuous. -/
@[tmio T, powerlib_foundation] private theorem continuous_cjHom :
    Continuous (cjHom : (Fin 2 ⊕ Y → ℂ) →+ (Fin 2 ⊕ Y → ℂ)) :=
  continuous_pi fun _ => continuous_star.comp (continuous_apply _)

/-- The series of `k g w`: `∑'_{(h, x)} K_{g,h} (w at m − 2h) = ∑'_h K_{g,h} ∑'_x (w at m − 2h)`,
and the right-hand series is summable. -/
@[tmio T, powerlib_foundation] theorem val_k (G : IData Y) {g : ℕ} {w : HWord} (m : ℤ)
    (hw : ∀ r : ℤ, Summable fun x => ‖w.ev G x r‖)
    (hs : Summable fun p : ℤ × w.Sl => ‖(HWord.k g w).ev G p m‖) :
    (Summable fun h => G.K g h *ᵥ ∑' x, w.ev G x (m - 2 * h)) ∧
    ∑' p : (HWord.k g w).Sl, (HWord.k g w).ev G p m =
      ∑' h, G.K g h *ᵥ ∑' x, w.ev G x (m - 2 * h) := by
  have hv : Summable fun p : ℤ × w.Sl => (HWord.k g w).ev G p m := hs.of_norm
  have e : ∀ h, ∑' x, (HWord.k g w).ev G (h, x) m = G.K g h *ᵥ ∑' x, w.ev G x (m - 2 * h) := by
    intro h
    have hf : Summable fun x => w.ev G x (m - 2 * h) := (hw _).of_norm
    have := hf.map_tsum (Matrix.mulVecLin (G.K g h))
      (Matrix.mulVecLin (G.K g h)).continuous_of_finiteDimensional
    exact this.symm
  have h1 := hv.prod
  have h2 := hv.tsum_prod
  simp only [e] at h1 h2
  exact ⟨h1, h2⟩

/-- The series of `s w`: `∑'_x S_m (w at m) = S_m ∑'_x (w at m)`. -/
@[tmio T, powerlib_foundation] theorem val_s (G : IData Y) {w : HWord} (m : ℤ)
    (hw : Summable fun x => ‖w.ev G x m‖) :
    ∑' x : (HWord.s w).Sl, (HWord.s w).ev G x m = G.base.solve m (∑' x, w.ev G x m) := by
  have := hw.of_norm.map_tsum (solveHom G.base m) (continuous_solve G.base m)
  exact this.symm

/-- The series of `a u w`: `−(∑' u at 1)_p · ∑' (w at m)`. -/
@[tmio T, powerlib_foundation] theorem val_a (G : IData Y) {u w : HWord} (m : ℤ)
    (hu : Summable fun x => ‖u.ev G x 1‖) (hw : Summable fun x => ‖w.ev G x m‖) :
    ∑' p : (HWord.a u w).Sl, (HWord.a u w).ev G p m =
      -((∑' x, u.ev G x 1) (Sum.inl 0)) • ∑' y, w.ev G y m := by
  have hf : Summable fun x => -(u.ev G x 1 (Sum.inl 0)) := by
    refine Summable.of_norm_bounded hu fun x => ?_
    rw [norm_neg]; exact norm_le_pi_norm _ _
  have hg : Summable fun y => w.ev G y m := hw.of_norm
  have hfg : Summable fun p : u.Sl × w.Sl => -(u.ev G p.1 1 (Sum.inl 0)) • w.ev G p.2 m := by
    have h3 := hu.mul_of_nonneg hw (fun x => norm_nonneg (u.ev G x 1))
      (fun x => norm_nonneg (w.ev G x m))
    refine Summable.of_norm_bounded h3 fun p => ?_
    rw [norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
  have e := tsum_smul_tsum hf hg hfg
  rw [tsum_neg, ← Pi.tsum_apply hu.of_norm] at e
  exact e.symm

/-- The series of `b u w`: `−(∑' u at −1)_q · cj ∑' (w at −m)`. -/
@[tmio T, powerlib_foundation] theorem val_b (G : IData Y) {u w : HWord} (m : ℤ)
    (hu : Summable fun x => ‖u.ev G x (-1)‖) (hw : Summable fun x => ‖w.ev G x (-m)‖) :
    ∑' p : (HWord.b u w).Sl, (HWord.b u w).ev G p m =
      -((∑' x, u.ev G x (-1)) (Sum.inl 1)) • cj (∑' y, w.ev G y (-m)) := by
  have hf : Summable fun x => -(u.ev G x (-1) (Sum.inl 1)) := by
    refine Summable.of_norm_bounded hu fun x => ?_
    rw [norm_neg]; exact norm_le_pi_norm _ _
  have hg : Summable fun y => cj (w.ev G y (-m)) :=
    Summable.of_norm_bounded hw fun y => norm_cj_le _
  have hfg : Summable fun p : u.Sl × w.Sl =>
      -(u.ev G p.1 (-1) (Sum.inl 1)) • cj (w.ev G p.2 (-m)) := by
    have h3 := hu.mul_of_nonneg hw (fun x => norm_nonneg (u.ev G x (-1)))
      (fun x => norm_nonneg (w.ev G x (-m)))
    refine Summable.of_norm_bounded h3 fun p => ?_
    rw [norm_smul, norm_neg]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_cj_le _) (norm_nonneg _) (norm_nonneg _)
  have e := tsum_smul_tsum hf hg hfg
  have hc := hw.of_norm.map_tsum cjHom continuous_cjHom
  rw [tsum_neg, ← Pi.tsum_apply hu.of_norm] at e
  change cj (∑' y, w.ev G y (-m)) = ∑' y, cj (w.ev G y (-m)) at hc
  rw [hc]
  exact e.symm

/-! ## The closed form -/

/-- A decaying word is bounded. -/
@[tmio T, powerlib_foundation] private theorem bdd_of_dec (G : IData Y) {w : HWord} {W : ℝ}
    (hw : ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) :
    ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧ ∑' x, ‖w.ev G x m‖ ≤ W := by
  intro m
  refine ⟨(hw m).1, le_trans ?_ (hw m).2⟩
  exact le_mul_of_one_le_left (tsum_nonneg fun _ => norm_nonneg _) (by
    have := abs_nonneg (m : ℝ); linarith)

omit [Fintype Y] [DecidableEq Y] in
/-- A series of a finite sum of summable families is the sum of the series. -/
@[tmio T, powerlib_foundation] private theorem hasSum_lsum {ι β : Type*} (l : List ι)
    {f : ι → β → Fin 2 ⊕ Y → ℂ} (h : ∀ i ∈ l, Summable (f i)) :
    HasSum (fun b => (l.map fun i => f i b).sum) ((l.map fun i => ∑' b, f i b).sum) := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact hasSum_zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).hasSum.add (ih fun i hi => h i (by simp [hi]))

/-- The words `s u`: `∑_{u∈l} ∑' S_m (u at m) = S_m ∑_{u∈l} ∑' (u at m)`. -/
@[tmio T, powerlib_foundation] private theorem wsum_s (G : IData Y) (l : List HWord) (m : ℤ)
    (h : ∀ u ∈ l, Summable fun x => ‖u.ev G x m‖) :
    wordSum G (l.map .s) m = G.base.solve m (wordSum G l m) := by
  induction l with
  | nil =>
    simp only [wordSum, List.map_nil, List.sum_nil]
    exact (G.base.solve_zero m).symm
  | cons u l ih =>
    have ih' := ih fun u' hu' => h u' (by simp [hu'])
    simp only [wordSum, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', val_s G m (h u (by simp))]
    exact ((solveHom G.base m).map_add _ _).symm

/-- The words `s (a u w)`, `s (b u w)` of one `u`: they sum to
`S_m (−(∑' u at 1)_p · ∑_{w∈l} ∑' (w at m) − (∑' u at −1)_q · cj ∑_{w∈l} ∑' (w at −m))`. -/
@[tmio T, powerlib_foundation] private theorem wsum_ab1 (G : IData Y) (u : HWord) (l : List HWord)
    (m : ℤ) (hu : ∀ r : ℤ, Summable fun x => ‖u.ev G x r‖)
    (hw : ∀ w ∈ l, ∀ r : ℤ, Summable fun x => ‖w.ev G x r‖)
    (hab : ∀ w ∈ l, (Summable fun x => ‖(HWord.a u w).ev G x m‖) ∧
      Summable fun x => ‖(HWord.b u w).ev G x m‖) :
    wordSum G (l.flatMap fun w => [.s (.a u w), .s (.b u w)]) m =
      G.base.solve m (-((∑' x, u.ev G x 1) (Sum.inl 0)) • wordSum G l m +
        -((∑' x, u.ev G x (-1)) (Sum.inl 1)) • cj (wordSum G l (-m))) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, wordSum, List.map_nil, List.sum_nil, smul_zero, cj_zero,
      add_zero]
    exact (G.base.solve_zero m).symm
  | cons w l ih =>
    have ih' := ih (fun w' hw' => hw w' (by simp [hw'])) (fun w' hw' => hab w' (by simp [hw']))
    have hw0 := hw w (by simp)
    have hab0 := hab w (by simp)
    simp only [wordSum, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih' ⊢
    rw [ih', val_s G m hab0.1, val_s G m hab0.2, val_a G m (hu 1) (hw0 m),
      val_b G m (hu (-1)) (hw0 (-m))]
    have hadd : ∀ v v', G.base.solve m v + G.base.solve m v' = G.base.solve m (v + v') :=
      fun v v' => ((solveHom G.base m).map_add v v').symm
    rw [hadd, hadd, cj_add]
    congr 1
    simp only [smul_add]
    abel

/-- The series sum of a `flatMap` of word lists is the sum of the series sums. -/
@[tmio T, powerlib_foundation] private theorem wsum_flatMap (G : IData Y) {ι : Type*}
    (l : List ι) (f : ι → List HWord) (m : ℤ) :
    wordSum G (l.flatMap f) m = (l.map fun i => wordSum G (f i) m).sum := by
  induction l with
  | nil => simp [wordSum]
  | cons a l ih =>
    simp only [wordSum, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

/-- The words `s (a u w)`, `s (b u w)` for `u ∈ l₁`, `w ∈ l₂`: they sum to
`S_m (−(∑_{l₁} at 1)_p · ∑_{l₂} at m − (∑_{l₁} at −1)_q · cj ∑_{l₂} at −m)`. -/
@[tmio T, powerlib_foundation] private theorem wsum_ab (G : IData Y) (l₁ l₂ : List HWord)
    (m : ℤ) (h₁ : ∀ u ∈ l₁, ∀ r : ℤ, Summable fun x => ‖u.ev G x r‖)
    (h₂ : ∀ w ∈ l₂, ∀ r : ℤ, Summable fun x => ‖w.ev G x r‖)
    (hab : ∀ u ∈ l₁, ∀ w ∈ l₂, (Summable fun x => ‖(HWord.a u w).ev G x m‖) ∧
      Summable fun x => ‖(HWord.b u w).ev G x m‖) :
    wordSum G (l₁.flatMap fun u => l₂.flatMap fun w => [.s (.a u w), .s (.b u w)]) m =
      G.base.solve m (-(wordSum G l₁ 1 (Sum.inl 0)) • wordSum G l₂ m +
        -(wordSum G l₁ (-1) (Sum.inl 1)) • cj (wordSum G l₂ (-m))) := by
  have hadd : ∀ v v', G.base.solve m v + G.base.solve m v' = G.base.solve m (v + v') :=
    fun v v' => ((solveHom G.base m).map_add v v').symm
  induction l₁ with
  | nil =>
    simp only [List.flatMap_nil, wordSum, List.map_nil, List.sum_nil, Pi.zero_apply, neg_zero,
      zero_smul, add_zero]
    exact (G.base.solve_zero m).symm
  | cons u l ih =>
    have ih' := ih (fun u' hu' => h₁ u' (by simp [hu'])) (fun u' hu' => hab u' (by simp [hu']))
    rw [List.flatMap_cons, show ∀ l l' : List HWord, wordSum G (l ++ l') m =
      wordSum G l m + wordSum G l' m from fun l l' => by simp [wordSum], ih',
      wsum_ab1 G u l₂ m (h₁ u (by simp)) h₂ (hab u (by simp)), hadd]
    congr 1
    simp only [wordSum, List.map_cons, List.sum_cons, Pi.add_apply, neg_add, add_smul]
    abel

/-- **One order of the forcing**: the words of `d_n` are bounded and their series sum to `d_n`,
given the words of `c_k`, `k ≤ n`. -/
@[tmio T, powerlib_foundation] private theorem drive_step (G : IData Y) {n : ℕ}
    (hK : ∀ g ≤ n, Summable fun h => ‖G.K g h‖ ^ 2)
    (hc : ∀ k ≤ n, (∀ w ∈ cW k, ∃ W, ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) ∧ ∀ m, G.cG k m = wordSum G (cW k) m) :
    (∀ u ∈ dW n, ∃ B, ∀ m : ℤ, Summable (fun x => ‖u.ev G x m‖) ∧
      ∑' x, ‖u.ev G x m‖ ≤ B) ∧ ∀ m, G.drive G.cG n m = wordSum G (dW n) m := by
  have hb : ∀ g ≤ n, ∀ w ∈ cW (n - g), ∃ B, ∀ m : ℤ,
      Summable (fun x => ‖(HWord.k g w).ev G x m‖) ∧ ∑' x, ‖(HWord.k g w).ev G x m‖ ≤ B := by
    intro g hg w hw
    obtain ⟨W, hW⟩ := (hc (n - g) (Nat.sub_le _ _)).1 w hw
    exact bnd_k G (hK g hg) hW
  refine ⟨fun u hu => ?_, fun m => ?_⟩
  · simp only [dW, List.mem_flatMap, List.mem_range, List.mem_map] at hu
    obtain ⟨g, hg, w, hw, rfl⟩ := hu
    exact hb g (by omega) w hw
  · have hr : ∀ F : ℕ → Fin 2 ⊕ Y → ℂ,
        ∑ g ∈ range (n + 1), F g = ((List.range (n + 1)).map F).sum := fun F => by
      rw [Finset.sum_eq_multiset_sum]; rfl
    rw [IData.drive, hr, dW, wsum_flatMap]
    congr 1
    refine List.map_congr_left fun g hg => ?_
    have hg' : g ≤ n := by have := List.mem_range.1 hg; omega
    have hcg : G.cG (n - g) = fun r => wordSum G (cW (n - g)) r :=
      funext (hc (n - g) (Nat.sub_le _ _)).2
    have hsw : ∀ w ∈ cW (n - g), ∀ r : ℤ, Summable fun x => ‖w.ev G x r‖ := fun w hw r => by
      obtain ⟨W, hW⟩ := (hc (n - g) (Nat.sub_le _ _)).1 w hw
      exact (hW r).1
    have hk : ∀ w ∈ cW (n - g), (Summable fun h => G.K g h *ᵥ ∑' x, w.ev G x (m - 2 * h)) ∧
        ∑' p : (HWord.k g w).Sl, (HWord.k g w).ev G p m =
          ∑' h, G.K g h *ᵥ ∑' x, w.ev G x (m - 2 * h) := fun w hw => by
      obtain ⟨B, hB⟩ := hb g hg' w hw
      exact val_k G m (hsw w hw) (hB m).1
    rw [IData.lin, hcg]
    simp only [wordSum]
    have e1 : ∀ h : ℤ,
        G.K g h *ᵥ ((cW (n - g)).map fun w => ∑' x : w.Sl, w.ev G x (m - 2 * h)).sum =
        ((cW (n - g)).map fun w => G.K g h *ᵥ ∑' x : w.Sl, w.ev G x (m - 2 * h)).sum := by
      intro h
      have := map_list_sum (Matrix.mulVecLin (G.K g h))
        ((cW (n - g)).map fun w => ∑' x : w.Sl, w.ev G x (m - 2 * h))
      rw [List.map_map] at this
      exact this
    simp only [e1]
    rw [(hasSum_lsum (cW (n - g)) fun w hw => (hk w hw).1).tsum_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    exact ((hk w hw).2).symm

/-- **The harmonic coefficients over all harmonics as series over words.** For graded data over
all harmonics with `ν ≠ 0` and the kernels of the grades `g < n` in `ℓ²`
(`∑_h ‖K_{g,h}‖² < ∞`), every word `w` of `c_n` (`cW n`) has an absolutely summable series with
`(1 + |m|) ∑'_x ‖w(x, m)‖ ≤ W` uniformly in `m`, and
`c_n(m) = ∑_{w ∈ cW n} ∑'_x w(x, m)` (`wordSum`) for every harmonic `m`. -/
@[tmio T, powerlib_foundation] theorem cG_words (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g < n, Summable fun h => ‖G.K g h‖ ^ 2) :
    (∀ w ∈ cW n, ∃ W, ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
      (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) ∧ ∀ m, G.cG n m = wordSum G (cW n) m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · refine ⟨fun w hw => ?_, fun m => ?_⟩
    · rw [cW, List.mem_singleton] at hw
      subst hw
      exact dec_e G
    · rw [(G.cG_zero_succ 0 0).1, cW]
      show c0 m = ((([HWord.e] : List HWord).map fun w => ∑' x : w.Sl, w.ev G x m)).sum
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      show c0 m = ∑' _x : Unit, (c0 m : Fin 2 ⊕ Y → ℂ)
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · have hc : ∀ k ≤ n, (∀ w ∈ cW k, ∃ W, ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
        (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W) ∧ ∀ m, G.cG k m = wordSum G (cW k) m :=
      fun k hk => ih k (by omega) fun g hg => hK g (by omega)
    have hD : ∀ j ≤ n, (∀ u ∈ dW j, ∃ B, ∀ m : ℤ, Summable (fun x => ‖u.ev G x m‖) ∧
        ∑' x, ‖u.ev G x m‖ ≤ B) ∧ ∀ m, G.drive G.cG j m = wordSum G (dW j) m :=
      fun j hj => drive_step G (fun g hg => hK g (by omega)) fun k hk => hc k (by omega)
    have hdec : ∀ w ∈ cW (n + 1), ∃ W, ∀ m : ℤ, Summable (fun x => ‖w.ev G x m‖) ∧
        (1 + |(m : ℝ)|) * ∑' x, ‖w.ev G x m‖ ≤ W := by
      intro w hw
      rw [cW_succ] at hw
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨j, hj, u, hu, w', hw', rfl | rfl⟩
      · obtain ⟨B, hB⟩ := (hD n le_rfl).1 u hu
        exact dec_s G hν hB
      · obtain ⟨B, hB⟩ := (hD j (by omega)).1 u hu
        obtain ⟨W, hW⟩ := (hc (n - j) (Nat.sub_le _ _)).1 w' hw'
        obtain ⟨W', hW'⟩ := dec_a G hB hW
        exact dec_s G hν (bdd_of_dec G hW')
      · obtain ⟨B, hB⟩ := (hD j (by omega)).1 u hu
        obtain ⟨W, hW⟩ := (hc (n - j) (Nat.sub_le _ _)).1 w' hw'
        obtain ⟨W', hW'⟩ := dec_b G hB hW
        exact dec_s G hν (bdd_of_dec G hW')
    refine ⟨hdec, fun m => ?_⟩
    have hr : ∀ F : ℕ → Fin 2 ⊕ Y → ℂ,
        ∑ j ∈ range (n + 1), F j = ((List.range (n + 1)).map F).sum := fun F => by
      rw [Finset.sum_eq_multiset_sum]; rfl
    have hsD : ∀ j ≤ n, ∀ u ∈ dW j, ∀ r : ℤ, Summable fun x => ‖u.ev G x r‖ :=
      fun j hj u hu r => by
        obtain ⟨B, hB⟩ := (hD j hj).1 u hu
        exact (hB r).1
    have hsC : ∀ k ≤ n, ∀ w ∈ cW k, ∀ r : ℤ, Summable fun x => ‖w.ev G x r‖ :=
      fun k hk w hw r => by
        obtain ⟨W, hW⟩ := (hc k hk).1 w hw
        exact (hW r).1
    have hab : ∀ j ≤ n, ∀ u ∈ dW j, ∀ w ∈ cW (n - j),
        (Summable fun x => ‖(HWord.a u w).ev G x m‖) ∧
          Summable fun x => ‖(HWord.b u w).ev G x m‖ := by
      intro j hj u hu w hw
      obtain ⟨B, hB⟩ := (hD j hj).1 u hu
      obtain ⟨W, hW⟩ := (hc (n - j) (Nat.sub_le _ _)).1 w hw
      obtain ⟨Wa, hWa⟩ := dec_a G hB hW
      obtain ⟨Wb, hWb⟩ := dec_b G hB hW
      exact ⟨(hWa m).1, (hWb m).1⟩
    have hadd : ∀ v v', G.base.solve m v + G.base.solve m v' = G.base.solve m (v + v') :=
      fun v v' => ((solveHom G.base m).map_add v v').symm
    rw [(G.cG_zero_succ n m).2, cW_succ, show ∀ l l' : List HWord, wordSum G (l ++ l') m =
      wordSum G l m + wordSum G l' m from fun l l' => by simp [wordSum],
      wsum_s G _ m fun u hu => hsD n le_rfl u hu m, wsum_flatMap]
    rw [List.map_congr_left fun j hj => wsum_ab G (dW j) (cW (n - j)) m
      (hsD j (by have := List.mem_range.1 hj; omega))
      (hsC (n - j) (Nat.sub_le _ _)) (hab j (by have := List.mem_range.1 hj; omega))]
    have hl := map_sum (solveHom G.base m) (fun j =>
      -(wordSum G (dW j) 1 (Sum.inl 0)) • wordSum G (cW (n - j)) m +
        -(wordSum G (dW j) (-1) (Sum.inl 1)) • cj (wordSum G (cW (n - j)) (-m))) (range (n + 1))
    change G.base.solve m _ = ∑ j ∈ range (n + 1), G.base.solve m _ at hl
    rw [← hr, ← hl, hadd]
    congr 1
    rw [IData.rhsD, Finset.sum_range_succ', (hD n le_rfl).2 m]
    simp only [IData.aD, IData.bD, zero_smul, add_zero, Nat.add_sub_add_right]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
    rw [(hD j hj').2 1, (hD j hj').2 (-1), (hc (n - j) (Nat.sub_le _ _)).2 m,
      (hc (n - j) (Nat.sub_le _ _)).2 (-m), neg_add, neg_smul, neg_smul]

/-- **`a_j`, `b_j` over all harmonics as series over words.** For graded data over all harmonics
with `ν ≠ 0` and the kernels of the grades `g ≤ n` in `ℓ²`, every word `u` of the forcing `d_n`
(`dW n`) has an absolutely summable series and
`a_{n+1} = ∑_{u ∈ dW n} ∑'_x (u(x, 1))_p`, `b_{n+1} = ∑_{u ∈ dW n} ∑'_x (u(x, −1))_q`. -/
@[tmio T, powerlib_foundation] theorem coeffs_words (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g ≤ n, Summable fun h => ‖G.K g h‖ ^ 2) :
    (∀ u ∈ dW n, ∀ m : ℤ, Summable fun x => ‖u.ev G x m‖) ∧
    G.aG (n + 1) = ((dW n).map fun u => ∑' x : u.Sl, u.ev G x 1 (Sum.inl 0)).sum ∧
    G.bG (n + 1) = ((dW n).map fun u => ∑' x : u.Sl, u.ev G x (-1) (Sum.inl 1)).sum := by
  obtain ⟨hb, hd⟩ := drive_step G hK fun k hk =>
    cG_words G hν k fun g hg => hK g (by omega)
  have hs : ∀ u ∈ dW n, ∀ m : ℤ, Summable fun x => ‖u.ev G x m‖ := fun u hu m => by
    obtain ⟨B, hB⟩ := hb u hu
    exact (hB m).1
  have hi : ∀ (m : ℤ) (i : Fin 2 ⊕ Y), wordSum G (dW n) m i =
      ((dW n).map fun u => ∑' x : u.Sl, u.ev G x m i).sum := by
    intro m i
    rw [wordSum, Pi.list_sum_apply, List.map_map]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    exact Pi.tsum_apply (hs u hu m).of_norm
  refine ⟨hs, ?_, ?_⟩
  · rw [show G.aG (n + 1) = G.drive G.cG n 1 (Sum.inl 0) from rfl, hd, hi]
  · rw [show G.bG (n + 1) = G.drive G.cG n (-1) (Sum.inl 1) from rfl, hd, hi]

/-- The kernels of the coupled block core over all harmonics are in `ℓ²` up to grade `n` when
the remainder harmonics `R̂_g`, `g < n`, are. -/
@[tmio T, powerlib_foundation] theorem phys_l2 {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) {n : ℕ}
    (hR : ∀ g < n, Summable fun h => ‖Rh g h‖ ^ 2) :
    ∀ g ≤ n, Summable fun h => ‖(physCoupledI P Q As ω A0' A1 Rh).K g h‖ ^ 2 := by
  intro g hg
  rcases g with _ | g
  · refine summable_of_ne_finset_zero (s := {-1, 0, 1}) fun h hh => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    simp [physCoupledI, grade0, hh.1, hh.2.1, hh.2.2]
  · set Q' : Matrix (Fin 2 ⊕ Y) X ℂ := Q.map (algebraMap ℝ ℂ)
    set P' : Matrix X (Fin 2 ⊕ Y) ℂ := P.map (algebraMap ℝ ℂ)
    set c := ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * ‖Q'‖ * ‖P'‖ *
      ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun h => ?_)
      ((hR g (by omega)).mul_left (c ^ 2))
    have hk : ‖(physCoupledI P Q As ω A0' A1 Rh).K (g + 1) h‖ ≤ c * ‖Rh g h‖ := by
      show ‖modU * (Q' * Rh g h * P') * modV‖ ≤ c * ‖Rh g h‖
      calc ‖modU * (Q' * Rh g h * P') * modV‖
          ≤ ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * (‖Q'‖ * ‖Rh g h‖ * ‖P'‖) *
            ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ := by
            refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
                ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                  (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _)))
              (norm_nonneg _))
        _ = c * ‖Rh g h‖ := by ring
    calc ‖(physCoupledI P Q As ω A0' A1 Rh).K (g + 1) h‖ ^ 2 ≤ (c * ‖Rh g h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hk 2
      _ = c ^ 2 * ‖Rh g h‖ ^ 2 := by ring

/-- **`a_j`, `b_j` of the coupled block core over all harmonics, for every `j`, as series over
words.** For `ω ≠ 0` and remainder harmonics with `R̂_g` in `ℓ²` for `g < n`, the coefficients
`a_{n+1}`, `b_{n+1}` of `physCoupledI P Q A_s ω A₀' A₁ R̂` (the limits of
`CoupledUnboundedLimits.coupled_unbounded_tendsto`) are the finite sums over the words `u` of
`d_n` of absolutely convergent series `∑'_x (u(x, ±1))_{p,q}`, whose terms are products of the
letters `K_{0,0} = C`, `K_{0,1} = A₊`, `K_{0,−1} = A₋` (`coreData`), `K_{g+1,h} = modU Q R̂_{g,h} P
modV`, the harmonic resolvents of `(ω/2, A_s)` and conjugations. -/
@[tmio T, powerlib_foundation] theorem coeffs_words_physCoupledI {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (n : ℕ)
    (hR : ∀ g < n, Summable fun h => ‖Rh g h‖ ^ 2) :
    (∀ u ∈ dW n, ∀ m : ℤ, Summable fun x => ‖u.ev (physCoupledI P Q As ω A0' A1 Rh) x m‖) ∧
    (physCoupledI P Q As ω A0' A1 Rh).aG (n + 1) = ((dW n).map fun u =>
      ∑' x : u.Sl, u.ev (physCoupledI P Q As ω A0' A1 Rh) x 1 (Sum.inl 0)).sum ∧
    (physCoupledI P Q As ω A0' A1 Rh).bG (n + 1) = ((dW n).map fun u =>
      ∑' x : u.Sl, u.ev (physCoupledI P Q As ω A0' A1 Rh) x (-1) (Sum.inl 1)).sum :=
  coeffs_words _ (div_ne_zero hω two_ne_zero) n (phys_l2 P Q As ω A0' A1 Rh hR)

/-! ## Specialisations: finitely many harmonics, `a₂`, `b₂` -/

/-- **Finitely many harmonics.** If the action of every grade of graded data over all harmonics
agrees with that of graded data `T` of finite harmonic order, with the same `ν`, `A_s`, then the
two recursions agree: `c_n`, `a_j`, `b_j` coincide. -/
@[tmio T, powerlib_foundation] theorem coeffs_eq_of_lin (G : IData Y) (T : GData Y)
    (hb : G.base = T.base) (hl : ∀ g c m, G.lin g c m = T.linG g c m) :
    (∀ n, G.cG n = T.cG n) ∧ (∀ j, G.aG j = T.aG j) ∧ ∀ j, G.bG j = T.bG j := by
  have hd : ∀ c n, G.drive c n = T.drive c n := by
    intro c n; funext m; simp only [IData.drive, GData.drive, hl]
  have ha : ∀ c j, G.aD c j = T.aD c j := by
    intro c j; cases j <;> simp only [IData.aD, GData.aD, hd]
  have hbD : ∀ c j, G.bD c j = T.bD c j := by
    intro c j; cases j <;> simp only [IData.bD, GData.bD, hd]
  have hr : ∀ c n, G.rhsD c n = T.rhsD c n := by
    intro c n; funext m; simp only [IData.rhsD, GData.rhsD, hd, ha, hbD]
  have hc : ∀ n, G.cG n = T.cG n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases n with _ | n
    · rw [(G.cG_zero_succ 0 0).1, GData.cG_zero]
    · funext m
      rw [(G.cG_zero_succ n m).2, GData.cG_succ, GData.rhsG, hb, hr,
        GData.rhsD_congr fun i hi => ih i (by omega)]
  have hcf : G.cG = T.cG := funext hc
  refine ⟨hc, fun j => ?_, fun j => ?_⟩
  · rw [IData.aG, GData.aG, ha, hcf]
  · rw [IData.bG, GData.bG, hbD, hcf]

/-- The words of `d₁`. -/
@[tmio T, powerlib_foundation] theorem dW_one :
    dW 1 = [.k 0 (.s (.k 0 .e)), .k 0 (.s (.a (.k 0 .e) .e)), .k 0 (.s (.b (.k 0 .e) .e)),
      .k 1 .e] := by
  simp [dW, cW_succ, cW, List.range_succ]

/-- The core of `physCoupledI` without remainders is the finite graded data `physCoupledN … 1 0`:
its kernels vanish outside `|h| ≤ 1`. -/
@[tmio T, powerlib_foundation] private theorem phys_zero_lin {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    (physCoupledI P Q As ω A0' A1 0).lin g c m = (physCoupledN P Q As ω A0' A1 1 0).linG g c m := by
  rw [IData.lin, tsum_eq_sum (s := hR 1) fun h hh => ?_]
  · rfl
  · have h0 : h ≠ 0 := fun e => hh (by simp [hR, e])
    have h1 : h ≠ 1 := fun e => hh (by simp [hR, e])
    have h2 : h ≠ -1 := fun e => hh (by simp [hR, e])
    rcases g with _ | g
    · simp [physCoupledI, grade0, h0, h1, h2]
    · simp [physCoupledI]

/-- The word `k 1 e` at `m = ±1`: its series is the single entry `(K_{1,0})_{pp}`, resp.
`(K_{1,−1})_{qp}`. -/
@[tmio T, powerlib_foundation] private theorem val_k1e {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    ∑' x : (HWord.k 1 .e).Sl, (HWord.k 1 .e).ev (physCoupledI P Q As ω A0' A1 Rh) x 1 (Sum.inl 0) =
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 0 * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 0) (Sum.inl 0) ∧
    ∑' x : (HWord.k 1 .e).Sl,
      (HWord.k 1 .e).ev (physCoupledI P Q As ω A0' A1 Rh) x (-1) (Sum.inl 1) =
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-1) * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 1) (Sum.inl 0) := by
  constructor
  · show ∑' x : ℤ × Unit, (HWord.k 1 .e).ev (physCoupledI P Q As ω A0' A1 Rh) x 1 (Sum.inl 0) = _
    rw [tsum_eq_single ((0 : ℤ), ())]
    · simp [HWord.ev, physCoupledI, c0, Matrix.mulVec_single]
    · rintro ⟨h, u⟩ hx
      have h0 : h ≠ 0 := fun e => hx (by rw [e])
      have : (1 : ℤ) - 2 * h ≠ 1 := by omega
      simp [HWord.ev, c0, this]
  · show ∑' x : ℤ × Unit,
      (HWord.k 1 .e).ev (physCoupledI P Q As ω A0' A1 Rh) x (-1) (Sum.inl 1) = _
    rw [tsum_eq_single ((-1 : ℤ), ())]
    · simp [HWord.ev, physCoupledI, c0, Matrix.mulVec_single]
    · rintro ⟨h, u⟩ hx
      have h0 : h ≠ -1 := fun e => hx (by rw [e])
      have : (-1 : ℤ) - 2 * h ≠ 1 := by omega
      simp [HWord.ev, c0, this]

/-- **`a₂`, `b₂` of the coupled block core over all harmonics, from the words.** For `ω ≠ 0` and
`R̂₀` in `ℓ²`: `a₂ = a₂⁰ + (modU Q R̂_{0,0} P modV)_{pp}` and
`b₂ = b₂⁰ + (modU Q R̂_{0,−1} P modV)_{qp}`, with `a₂⁰`, `b₂⁰` those of `physCoupledN … 1 0`. Of
the four words of `d₁` (`dW_one`) the first three carry grade `0` only and the fourth, `k 1 e`, is
the single entry; this is `CoupledSecondCoeffs.aG_two_physCoupledN`, `bG_two_physCoupledN` over
all harmonics. -/
@[tmio T, powerlib_foundation] theorem coeffs_two_words_physCoupledI {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ)
    (hR0 : Summable fun h => ‖Rh 0 h‖ ^ 2) :
    (physCoupledI P Q As ω A0' A1 Rh).aG 2 = (physCoupledN P Q As ω A0' A1 1 0).aG 2 +
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 0 * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 0) (Sum.inl 0) ∧
    (physCoupledI P Q As ω A0' A1 Rh).bG 2 = (physCoupledN P Q As ω A0' A1 1 0).bG 2 +
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-1) * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 1) (Sum.inl 0) := by
  obtain ⟨-, ha, hb⟩ := coeffs_words_physCoupledI P Q As hω A0' A1 Rh 1 fun g hg => by
    obtain rfl : g = 0 := by omega
    exact hR0
  obtain ⟨-, ha0, hb0⟩ := coeffs_words_physCoupledI P Q As hω A0' A1 0 1 fun g hg => by
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact summable_zero
  obtain ⟨-, ht, htb⟩ := coeffs_eq_of_lin (physCoupledI P Q As ω A0' A1 0)
    (physCoupledN P Q As ω A0' A1 1 0) rfl (phys_zero_lin P Q As ω A0' A1)
  have k1 := val_k1e P Q As ω A0' A1 Rh
  have k0 := val_k1e P Q As ω A0' A1 0
  rw [dW_one] at ha hb ha0 hb0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ha hb ha0 hb0
  rw [k1.1] at ha
  rw [k1.2] at hb
  rw [k0.1] at ha0
  rw [k0.2] at hb0
  have e1 : HWord.ev (physCoupledI P Q As ω A0' A1 Rh) (.k 0 (.s (.k 0 .e))) =
      HWord.ev (physCoupledI P Q As ω A0' A1 0) (.k 0 (.s (.k 0 .e))) := by
    funext x m
    simp only [HWord.ev, physCoupledI, IData.base, ↓reduceIte]
  have e2 : HWord.ev (physCoupledI P Q As ω A0' A1 Rh) (.k 0 (.s (.a (.k 0 .e) .e))) =
      HWord.ev (physCoupledI P Q As ω A0' A1 0) (.k 0 (.s (.a (.k 0 .e) .e))) := by
    funext x m
    simp only [HWord.ev, physCoupledI, IData.base, ↓reduceIte]
  have e3 : HWord.ev (physCoupledI P Q As ω A0' A1 Rh) (.k 0 (.s (.b (.k 0 .e) .e))) =
      HWord.ev (physCoupledI P Q As ω A0' A1 0) (.k 0 (.s (.b (.k 0 .e) .e))) := by
    funext x m
    simp only [HWord.ev, physCoupledI, IData.base, ↓reduceIte]
  rw [← ht 2, ← htb 2, ha, hb, ha0, hb0, e1, e2, e3]
  simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, add_zero,
    add_assoc]
  exact ⟨trivial, trivial⟩

/-! ## The remainder of a finite truncation; `a₄`, `b₄` -/

/-- The graded data over all harmonics with the kernels cut to `|h| ≤ L`. -/
def cutI (G : IData Y) (L : ℕ) : IData Y := ⟨G.ν, G.As, fun g h => if h ∈ hR L then G.K g h else 0⟩

/-- A term of the cut data is the term of the data when all its harmonics lie in `|h| ≤ L`, and
`0` otherwise. -/
@[tmio T, powerlib_foundation] private theorem ev_cutI (G : IData Y) (L : ℕ) (w : HWord) :
    ∀ (x : w.Sl) (m : ℤ), w.ev (cutI G L) x m = if w.inside L x then w.ev G x m else 0 := by
  induction w with
  | e => intro x m; rfl
  | k g w ih =>
    intro x m
    show (if x.1 ∈ hR L then G.K g x.1 else 0) *ᵥ w.ev (cutI G L) x.2 (m - 2 * x.1) =
      if (decide (x.1 ∈ hR L) && w.inside L x.2) then G.K g x.1 *ᵥ w.ev G x.2 (m - 2 * x.1) else 0
    rw [ih]
    by_cases h1 : x.1 ∈ hR L <;> by_cases h2 : w.inside L x.2 <;> simp [h1, h2]
  | s w ih =>
    intro x m
    show (cutI G L).base.solve m (w.ev (cutI G L) x m) =
      if w.inside L x then G.base.solve m (w.ev G x m) else 0
    rw [ih x m, show (cutI G L).base = G.base from rfl]
    split_ifs
    · rfl
    · exact G.base.solve_zero m
  | a u w ihu ihw =>
    intro x m
    show -(u.ev (cutI G L) x.1 1 (Sum.inl 0)) • w.ev (cutI G L) x.2 m =
      if (u.inside L x.1 && w.inside L x.2) then
        -(u.ev G x.1 1 (Sum.inl 0)) • w.ev G x.2 m else 0
    rw [ihu, ihw]
    by_cases h1 : u.inside L x.1 <;> by_cases h2 : w.inside L x.2 <;> simp [h1, h2]
  | b u w ihu ihw =>
    intro x m
    show -(u.ev (cutI G L) x.1 (-1) (Sum.inl 1)) • cj (w.ev (cutI G L) x.2 (-m)) =
      if (u.inside L x.1 && w.inside L x.2) then
        -(u.ev G x.1 (-1) (Sum.inl 1)) • cj (w.ev G x.2 (-m)) else 0
    rw [ihu, ihw]
    by_cases h1 : u.inside L x.1 <;> by_cases h2 : w.inside L x.2 <;> simp [h1, h2, cj_zero]

/-- The truncation `|h| ≤ L` of graded data over all harmonics is the cut data. -/
@[tmio T, powerlib_foundation] private theorem cutI_trunc (G : IData Y) (L : ℕ) :
    (∀ j, (cutI G L).aG j = (G.trunc L).aG j) ∧ ∀ j, (cutI G L).bG j = (G.trunc L).bG j := by
  obtain ⟨-, ha, hb⟩ := coeffs_eq_of_lin (cutI G L) (G.trunc L) rfl fun g c m => by
    rw [IData.lin, tsum_eq_sum (s := hR L) fun h hh => by
      show (if h ∈ hR L then G.K g h else 0) *ᵥ c (m - 2 * h) = 0
      rw [ite_eq_right hh, Matrix.zero_mulVec]]
    refine Finset.sum_congr rfl fun h hh => ?_
    show (if h ∈ hR L then G.K g h else 0) *ᵥ c (m - 2 * h) = G.K g h *ᵥ c (m - 2 * h)
    rw [ite_eq_left (show h ∈ hR L from hh)]
  exact ⟨ha, hb⟩

/-- **The remainder of a finite truncation, for every `j`.** Under the hypotheses of
`coeffs_words`, for every harmonic order `L`: `a_{n+1}` (resp. `b_{n+1}`) over all harmonics is
`a_{n+1}` of the truncation `|h| ≤ L` (`IData.trunc L`) plus the series of the words of `d_n` over
the indices with at least one harmonic `|h| > L` (`HWord.inside`). -/
@[tmio T, powerlib_foundation] theorem coeffs_words_tail (G : IData Y) (hν : G.ν ≠ 0) (n : ℕ)
    (hK : ∀ g ≤ n, Summable fun h => ‖G.K g h‖ ^ 2) (L : ℕ) :
    G.aG (n + 1) = (G.trunc L).aG (n + 1) + ((dW n).map fun u => ∑' x : u.Sl,
      if u.inside L x then 0 else u.ev G x 1 (Sum.inl 0)).sum ∧
    G.bG (n + 1) = (G.trunc L).bG (n + 1) + ((dW n).map fun u => ∑' x : u.Sl,
      if u.inside L x then 0 else u.ev G x (-1) (Sum.inl 1)).sum := by
  have hKc : ∀ g ≤ n, Summable fun h => ‖(cutI G L).K g h‖ ^ 2 := by
    intro g hg
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun h => ?_) (hK g hg)
    show ‖(if h ∈ hR L then G.K g h else 0)‖ ^ 2 ≤ _
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  obtain ⟨hs, ha, hb⟩ := coeffs_words G hν n hK
  obtain ⟨-, hac, hbc⟩ := coeffs_words (cutI G L) hν n hKc
  obtain ⟨ht, htb⟩ := cutI_trunc G L
  have split : ∀ (u : HWord) (m : ℤ) (i : Fin 2 ⊕ Y), Summable (fun x => ‖u.ev G x m‖) →
      ∑' x : u.Sl, u.ev G x m i = ∑' x : u.Sl, u.ev (cutI G L) x m i +
        ∑' x : u.Sl, (if u.inside L x then 0 else u.ev G x m i) := by
    intro u m i hu
    have hc : ∀ x, u.ev (cutI G L) x m i = if u.inside L x then u.ev G x m i else 0 := by
      intro x; rw [ev_cutI]; split_ifs <;> rfl
    simp only [hc]
    have h1 : Summable fun x => if u.inside L x then u.ev G x m i else 0 :=
      Summable.of_norm_bounded hu fun x => by
        split_ifs
        · exact norm_le_pi_norm _ _
        · rw [norm_zero]; exact norm_nonneg _
    have h2 : Summable fun x => if u.inside L x then 0 else u.ev G x m i :=
      Summable.of_norm_bounded hu fun x => by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact norm_le_pi_norm _ _
    rw [← h1.tsum_add h2]
    congr 1
    funext x
    split_ifs <;> simp
  constructor
  · rw [ha, ← ht, hac, ← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun u hu => split u 1 _ (hs u hu 1)
  · rw [hb, ← htb, hbc, ← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun u hu => split u (-1) _ (hs u hu (-1))

/-- **`a₄`, `b₄`: the word tails are the quadratic series.** For graded data over all harmonics
with `ν ≠ 0`, grade `0` on the harmonics `|h| ≤ 1` and grades `1, 2, 3` in `ℓ²`, the tail of the
words of `d₃` outside `|h| ≤ 3` (`coeffs_words_tail` at `L = 3`) equals the series of
`CoupledFourthSeries.aG_four_series`, `bG_four_series`:
`∑'_{|h| > 3} (K_{1,h} S_{1−2h}(K_{1,−h} e_p))_p`, resp.
`∑'_{h ∉ [−3, 2]} (K_{1,h} S_{−1−2h}(K_{1,−1−h} e_p))_q`. -/
@[tmio T, powerlib_foundation] theorem coeffs_four_words (G : IData Y) (hν : G.ν ≠ 0)
    (h0 : ∀ h : ℤ, G.K 0 h ≠ 0 → |h| ≤ 1) (hK : ∀ g ≤ 3, 1 ≤ g → Summable fun h => ‖G.K g h‖ ^ 2) :
    ((dW 3).map fun u => ∑' x : u.Sl, if u.inside 3 x then 0 else u.ev G x 1 (Sum.inl 0)).sum =
      ∑' h : ℤ, (if |h| ≤ 3 then 0 else
        (G.K 1 h *ᵥ G.base.solve (1 - 2 * h) (G.K 1 (-h) *ᵥ c0 1)) (Sum.inl 0)) ∧
    ((dW 3).map fun u => ∑' x : u.Sl, if u.inside 3 x then 0 else u.ev G x (-1) (Sum.inl 1)).sum =
      ∑' h : ℤ, (if -3 ≤ h ∧ h ≤ 2 then 0 else
        (G.K 1 h *ᵥ G.base.solve (-1 - 2 * h) (G.K 1 (-1 - h) *ᵥ c0 1)) (Sum.inl 1)) := by
  have hK' : ∀ g ≤ 3, Summable fun h => ‖G.K g h‖ ^ 2 := by
    intro g hg
    rcases g with _ | g
    · refine summable_of_ne_finset_zero (s := {-1, 0, 1}) fun h hh => ?_
      by_contra hne
      have hne' : G.K 0 h ≠ 0 := fun e => hne (by rw [e, norm_zero, zero_pow two_ne_zero])
      have := h0 h hne'
      rw [abs_le] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      omega
    · exact hK (g + 1) hg (by omega)
  obtain ⟨ha, hb⟩ := coeffs_words_tail G hν 3 hK' 3
  have ha4 := CoupledFourthSeries.aG_four_series G hν h0 (hK 1 (by norm_num) le_rfl)
  have hb4 := CoupledFourthSeries.bG_four_series G hν h0 (hK 1 (by norm_num) le_rfl)
  rw [ha4] at ha
  rw [hb4] at hb
  exact ⟨(add_left_cancel ha).symm, (add_left_cancel hb).symm⟩

/-- **`a_j`, `b_j` of the coupled block core over all harmonics: finite truncation plus word
tail, for every `j`.** Under the hypotheses of `coeffs_words_physCoupledI`, for every harmonic
order `L`, `a_{n+1}` (resp. `b_{n+1}`) of `physCoupledI … R̂` is that of `physCoupledN … L R̂`
plus the series of the words of `d_n` over the indices with a harmonic `|h| > L`. -/
@[tmio T, powerlib_foundation] theorem coeffs_words_tail_physCoupledI {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ) (n : ℕ)
    (hR : ∀ g < n, Summable fun h => ‖Rh g h‖ ^ 2) (L : ℕ) :
    (physCoupledI P Q As ω A0' A1 Rh).aG (n + 1) = (physCoupledN P Q As ω A0' A1 L Rh).aG (n + 1) +
      ((dW n).map fun u => ∑' x : u.Sl, if u.inside L x then 0 else
        u.ev (physCoupledI P Q As ω A0' A1 Rh) x 1 (Sum.inl 0)).sum ∧
    (physCoupledI P Q As ω A0' A1 Rh).bG (n + 1) = (physCoupledN P Q As ω A0' A1 L Rh).bG (n + 1) +
      ((dW n).map fun u => ∑' x : u.Sl, if u.inside L x then 0 else
        u.ev (physCoupledI P Q As ω A0' A1 Rh) x (-1) (Sum.inl 1)).sum :=
  coeffs_words_tail _ (div_ne_zero hω two_ne_zero) n (phys_l2 P Q As ω A0' A1 Rh hR) L

/-- **`a₄`, `b₄` of the coupled block core: the word tails are the quadratic series.** For
`ω ≠ 0` and `R̂₀, R̂₁, R̂₂` in `ℓ²`, the tails of `coeffs_words_tail_physCoupledI` at `n = L = 3`
are the series of `CoupledFourthSeries.aG_four_physCoupledI`, `bG_four_physCoupledI`. -/
@[tmio T, powerlib_foundation] theorem coeffs_four_words_physCoupledI {X : Type*} [Fintype X]
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rh : ℕ → ℤ → Matrix X X ℂ)
    (hR : ∀ g < 3, Summable fun h => ‖Rh g h‖ ^ 2) :
    ((dW 3).map fun u => ∑' x : u.Sl, if u.inside 3 x then 0 else
      u.ev (physCoupledI P Q As ω A0' A1 Rh) x 1 (Sum.inl 0)).sum =
      ∑' h : ℤ, (if |h| ≤ 3 then 0 else
        ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 h * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
          (⟨ω / 2, As, 0, 0, 0⟩ : HData Y).solve (1 - 2 * h)
            ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-h) * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
              c0 1)) (Sum.inl 0)) ∧
    ((dW 3).map fun u => ∑' x : u.Sl, if u.inside 3 x then 0 else
      u.ev (physCoupledI P Q As ω A0' A1 Rh) x (-1) (Sum.inl 1)).sum =
      ∑' h : ℤ, (if -3 ≤ h ∧ h ≤ 2 then 0 else
        ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 h * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
          (⟨ω / 2, As, 0, 0, 0⟩ : HData Y).solve (-1 - 2 * h)
            ((modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-1 - h) * P.map (algebraMap ℝ ℂ)) * modV) *ᵥ
              c0 1)) (Sum.inl 1)) := by
  refine coeffs_four_words _ (div_ne_zero hω two_ne_zero) (fun h hh => ?_)
    fun g hg _ => phys_l2 P Q As ω A0' A1 Rh hR g hg
  by_contra hc
  rw [abs_le, not_and_or, not_le, not_le] at hc
  have h1 : h ≠ 0 := by omega
  have h2 : h ≠ 1 := by omega
  have h3 : h ≠ -1 := by omega
  exact hh (by simp [physCoupledI, grade0, h1, h2, h3])

end powerlib.ParametricResonance.CoupledWordSeries
