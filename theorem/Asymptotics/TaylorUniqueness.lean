import dependencies.Mathlib
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import theorem.Attributes

/-! # Uniqueness of the Taylor polynomial and derivative bounds from a vanishing jet

Real analysis between normed spaces, no model: a `C^N` map that is `o(‖x‖^N)` at `0` has a
vanishing `N`-jet at `0`, and a `C^{N+1}` map with a vanishing jet of orders `1, …, N` at `0` has
`‖Dg(z)‖ = O(‖z‖^N)`. Together they turn a value bound `g = O(‖x‖^{N+1})` of a smooth map into a
derivative bound, i.e. a local Lipschitz bound of order `N`.

Scope.
* `g : E → G` between real normed spaces (`E` finite-dimensional for the derivative bound), of
  class `C^n` for a finite `n`. Mathlib proves the symmetry of iterated derivatives for analytic
  maps (`ContDiffAt.iteratedFDeriv_comp_perm`, class `C^ω`) and for the second derivative
  (`ContDiffAt.isSymmSndFDerivAt`); here it is proved for every finite order.
* Generic; nothing here describes a physical system (foundation).

Source: Schwarz's theorem on mixed partials and the polarization identity for symmetric
multilinear maps (Dieudonné, *Foundations of Modern Analysis*, (8.12.1)–(8.12.4)); Taylor's
theorem with the Peano remainder (`taylor_isLittleO_univ`). Moved from
`theorem/Map/StrongResonanceFastCurve.lean`, which uses them for the Lipschitz hypotheses of the
fast curve of the `1:4` resonance (`lipschitz_of_jet` there).

Results.
* `iteratedFDeriv_comp_perm_of_contDiff` — `Dⁿ g(x)` is symmetric for `g` of class `Cⁿ`
  (`comp_perm_mul`, private).
* `eq_zero_of_symm_of_diag` — polarization: a symmetric continuous multilinear map vanishing on
  the diagonal is zero.
* `iteratedFDeriv_eq_zero_of_isLittleO` — a `C^N` map that is `o(‖x‖^N)` at `0` has vanishing
  derivatives of orders `0, …, N` at `0` (`iteratedDeriv_eq_zero_of_isLittleO`, the line,
  private).
* `norm_fderiv_le_of_iteratedFDeriv_eq_zero` — `‖Dg(z)‖ ≤ K ‖z‖^N` on the unit ball for a
  `C^{N+1}` map whose derivatives of orders `1, …, N` vanish at `0`.

Corrections.
None.

Family and connection conclusions.
None: real analysis.
-/

noncomputable section

namespace powerlib.Asymptotics

open Filter Topology

/-- **A derivative bound from a vanishing jet.** If `g : E → G` (`E` finite-dimensional) is of
class `C^{N+1}` and its derivatives of orders `1, …, N` vanish at `0`, then
`‖Dg(z)‖ ≤ K ‖z‖^N` for `‖z‖ ≤ 1`, with `K` a bound of `‖D^{N+1} g‖` on the closed unit ball
(the mean value inequality applied to `D^j g`, `j = N, …, 1`: `‖D^j g(z)‖ ≤ K ‖z‖^{N+1−j}`). -/
@[tmio T, powerlib_foundation] theorem norm_fderiv_le_of_iteratedFDeriv_eq_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} {N : ℕ} (hg : ContDiff ℝ (N + 1) g)
    (h0 : ∀ j : ℕ, 1 ≤ j → j ≤ N → iteratedFDeriv ℝ j g 0 = 0) :
    ∃ K : ℝ, ∀ z : E, ‖z‖ ≤ 1 → ‖fderiv ℝ g z‖ ≤ K * ‖z‖ ^ N := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hg.continuous_iteratedFDeriv (m := N + 1) (by norm_cast)).continuousOn)
  have hstep : ∀ i : ℕ, i ≤ N → ∀ z : E, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (N + 1 - i) g z‖ ≤ K * ‖z‖ ^ i := by
    intro i
    induction i with
    | zero =>
      intro _ z hz
      simpa using hK z (mem_closedBall_zero_iff.2 hz)
    | succ i ih =>
      intro hi z hz
      have hj : N + 1 - i = N - i + 1 := by omega
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ (N - i) g) :=
        hg.differentiable_iteratedFDeriv (by norm_cast; omega)
      have hz0 : iteratedFDeriv ℝ (N - i) g 0 = 0 := h0 _ (by omega) (by omega)
      have hmv := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ (N - i) g) (C := K * ‖z‖ ^ i)
        (fun w _ => hdiff.differentiableAt) (fun w hw => ?_)
        (Metric.mem_closedBall_self (norm_nonneg z) : (0 : E) ∈ Metric.closedBall 0 ‖z‖)
        (mem_closedBall_zero_iff.2 le_rfl : z ∈ Metric.closedBall (0 : E) ‖z‖)
      · rw [hz0, sub_zero, sub_zero] at hmv
        rw [show N + 1 - (i + 1) = N - i by omega, pow_succ, ← mul_assoc]
        exact hmv
      · have hw' : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 hw
        rw [norm_fderiv_iteratedFDeriv, ← hj]
        refine (ih (by omega) w (hw'.trans hz)).trans ?_
        have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
        gcongr
  refine ⟨K, fun z hz => ?_⟩
  have h := hstep N le_rfl z hz
  rwa [show N + 1 - N = 0 + 1 by omega, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_zero] at h

/-- Invariance of a multilinear map under two permutations of its arguments passes to their
product. -/
@[tmio T, powerlib_foundation] private theorem comp_perm_mul
    {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} (f : E [×n]→L[ℝ] G)
    {σ τ : Equiv.Perm (Fin n)}
    (hσ : ∀ v, f (v ∘ σ) = f v) (hτ : ∀ v, f (v ∘ τ) = f v) (v : Fin n → E) :
    f (v ∘ ⇑(σ * τ)) = f v := by
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]

/-- **Symmetry of iterated derivatives (Schwarz).** If `g : E → G` is of class `Cⁿ`, then
`Dⁿ g(x)` is a symmetric multilinear map: `Dⁿ g(x)(v ∘ σ) = Dⁿ g(x)(v)` for every permutation `σ`.
Induction on `n` over transpositions: a transposition fixing the first slot is the symmetry of
`Dⁿ⁻¹ g` differentiated once (`iteratedFDeriv_succ_apply_left`), one fixing the last slot is the
symmetry of `Dⁿ⁻¹` of the directional derivative `y ↦ Dg(y) w` (`iteratedFDeriv_succ_apply_right`),
the swap of the first and the last slot is a product of these when `n ≥ 3` and the symmetry of the
second derivative (`ContDiffAt.isSymmSndFDerivAt`) when `n = 2`. -/
@[tmio T, powerlib_foundation] theorem iteratedFDeriv_comp_perm_of_contDiff
    {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :
    ∀ {g : E → G}, ContDiff ℝ n g → ∀ (x : E) (v : Fin n → E) (σ : Equiv.Perm (Fin n)),
      iteratedFDeriv ℝ n g x (v ∘ σ) = iteratedFDeriv ℝ n g x v := by
  induction n with
  | zero => intro g _ x v σ; rw [Subsingleton.elim σ 1]; rfl
  | succ n ih =>
    intro g hg x
    have ha : ∀ i j : Fin n, ∀ v : Fin (n + 1) → E,
        iteratedFDeriv ℝ (n + 1) g x (v ∘ Equiv.swap i.succ j.succ) =
          iteratedFDeriv ℝ (n + 1) g x v := by
      intro i j v
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) x :=
        (hg.differentiable_iteratedFDeriv (by norm_cast; omega)).differentiableAt
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have h0 : (v ∘ Equiv.swap i.succ j.succ) 0 = v 0 := by
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      have ht : Fin.tail (v ∘ Equiv.swap i.succ j.succ) = Fin.tail v ∘ Equiv.swap i j := by
        ext k; simp [Fin.tail, (Fin.succ_injective n).swap_apply]
      rw [h0, ht, ← fderiv_continuousMultilinear_apply_const_apply hd,
        ← fderiv_continuousMultilinear_apply_const_apply hd]
      congr 2
      funext y
      exact ih (hg.of_le (by norm_cast; omega)) y _ _
    have hb : ∀ i j : Fin n, ∀ v : Fin (n + 1) → E,
        iteratedFDeriv ℝ (n + 1) g x (v ∘ Equiv.swap i.castSucc j.castSucc) =
          iteratedFDeriv ℝ (n + 1) g x v := by
      intro i j v
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
      have hl : (v ∘ Equiv.swap i.castSucc j.castSucc) (Fin.last n) = v (Fin.last n) := by
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
          (Fin.castSucc_ne_last j).symm]
      have hi : Fin.init (v ∘ Equiv.swap i.castSucc j.castSucc) = Fin.init v ∘ Equiv.swap i j := by
        ext k; simp [Fin.init, (Fin.castSucc_injective n).swap_apply]
      rw [hl, hi]
      have hf : ContDiff ℝ n (fun y => fderiv ℝ g y) := hg.fderiv_right (by norm_cast)
      have key : ∀ u : Fin n → E,
          iteratedFDeriv ℝ n (fun y => fderiv ℝ g y) x u (v (Fin.last n)) =
          iteratedFDeriv ℝ n (fun y => fderiv ℝ g y (v (Fin.last n))) x u := by
        intro u
        have := (ContinuousLinearMap.apply ℝ G (v (Fin.last n))).iteratedFDeriv_comp_left
          (hf.contDiffAt (x := x)) (i := n) le_rfl
        rw [show (fun y => fderiv ℝ g y (v (Fin.last n))) =
          (ContinuousLinearMap.apply ℝ G (v (Fin.last n))) ∘ (fun y => fderiv ℝ g y) from rfl,
          this]
        rfl
      rw [key, key]
      exact ih ((ContinuousLinearMap.apply ℝ G _).contDiff.comp hf) x _ _
    have hs : ∀ i j : Fin (n + 1), ∀ v : Fin (n + 1) → E,
        iteratedFDeriv ℝ (n + 1) g x (v ∘ Equiv.swap i j) = iteratedFDeriv ℝ (n + 1) g x v := by
      intro i j
      by_cases hij : i = j
      · subst hij; intro v; rw [Equiv.swap_self]; rfl
      by_cases h0 : i ≠ 0 ∧ j ≠ 0
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 h0.1
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 h0.2
        exact ha i' j'
      by_cases hL : i ≠ Fin.last n ∧ j ≠ Fin.last n
      · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hL.1
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hL.2
        exact hb i' j'
      -- the swap of `0` and `last n`
      have hn : n ≠ 0 := by
        rintro rfl; exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
      have h0L : (0 : Fin (n + 1)) ≠ Fin.last n := by
        rw [Ne, Fin.ext_iff]; simpa using hn.symm
      have hsw : Equiv.swap i j = Equiv.swap 0 (Fin.last n) := by
        rw [not_and_or, not_not, not_not] at h0 hL
        rcases h0 with h0 | h0 <;> rcases hL with hL | hL
        · exact absurd (h0.symm.trans hL) h0L
        · rw [h0, hL]
        · rw [h0, hL, Equiv.swap_comm]
        · exact absurd (h0.symm.trans hL) h0L
      rw [hsw]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rcases m with _ | m
      · -- `n + 1 = 2`: the symmetry of the second derivative
        intro v
        have h2 : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
        have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
        have hv' : v ∘ Equiv.swap 0 (Fin.last 1) = ![v 1, v 0] := by
          ext k; fin_cases k <;> rfl
        rw [hv', hv]
        exact (IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := h2)).symm
      · -- `n + 1 ≥ 3`: `swap 0 last = swap 1 0 * swap last 1 * swap 1 0`
        have h1L : (1 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
          rw [Ne, Fin.ext_iff]; simp
        have h0L : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
          rw [Ne, Fin.ext_iff]; simp
        rw [← Equiv.swap_mul_swap_mul_swap (x := Fin.last (m + 2)) (y := 1) (z := 0)
          h1L.symm h0L.symm]
        have e1 : ∀ v : Fin (m + 3) → E, iteratedFDeriv ℝ (m + 3) g x (v ∘ Equiv.swap 1 0) =
            iteratedFDeriv ℝ (m + 3) g x v := by
          intro v
          have := hb 1 0 v
          simpa using this
        have e2 : ∀ v : Fin (m + 3) → E,
            iteratedFDeriv ℝ (m + 3) g x (v ∘ Equiv.swap (Fin.last (m + 2)) 1) =
            iteratedFDeriv ℝ (m + 3) g x v := by
          intro v
          have := ha (Fin.last (m + 1)) 0 v
          simpa using this
        exact comp_perm_mul _ (comp_perm_mul _ e1 e2) e1
    intro v σ
    induction σ using Equiv.Perm.swap_induction_on generalizing v with
    | one => rfl
    | swap_mul f a b hab ihf =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ihf, hs]

/-- **Polarization.** A symmetric continuous multilinear map that vanishes on the diagonal,
`f(y, …, y) = 0` for all `y`, is zero (the `n`-th derivative of `y ↦ f(y, …, y)` is
`∑_σ f(v ∘ σ) = n! f(v)`, `ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal`). -/
@[tmio T, powerlib_foundation] theorem eq_zero_of_symm_of_diag
    {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} (f : E [×n]→L[ℝ] G)
    (hs : ∀ (v : Fin n → E) (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = f v)
    (hd : ∀ y : E, f (fun _ => y) = 0) : f = 0 := by
  ext v
  have h := f.iteratedFDeriv_comp_diagonal 0 v
  have hz : (fun x : E => f (fun _ => x)) = fun _ => 0 := funext hd
  rw [hz, iteratedFDeriv_fun_zero] at h
  have hσ : ∀ σ : Equiv.Perm (Fin n), f (fun i => v (σ i)) = f v := fun σ => hs v σ
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Pi.zero_apply, ← Nat.cast_smul_eq_nsmul ℝ] at h
  simp only [zero_apply] at h ⊢
  exact (smul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)

/-- Taylor uniqueness on the line: a `C^N` map `f : ℝ → G` with `f(t) = o(t^N)` at `0` has
`f^{(j)}(0) = 0` for `j ≤ N` (by induction on `j`: the Taylor polynomial of order `j` is then
`t^j/j! f^{(j)}(0)`, and both `f` and `f − T_j f` are `o(t^j)`, `taylor_isLittleO_univ`). -/
@[tmio T, powerlib_foundation] private theorem iteratedDeriv_eq_zero_of_isLittleO
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G} {N : ℕ} (hf : ContDiff ℝ N f)
    (ho : f =o[𝓝 0] fun t => t ^ N) : ∀ j ≤ N, iteratedDeriv j f 0 = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hT := taylor_isLittleO_univ (x₀ := 0) (hf.of_le (m := j) (by exact_mod_cast hj))
  simp only [sub_zero] at hT
  have hTj : ∀ t, taylorWithinEval f j Set.univ 0 t =
      ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0 := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp [iteratedDerivWithin_univ]
    · intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [iteratedDerivWithin_univ, ih k hk' (by omega), smul_zero]
  have hNj : (fun t : ℝ => t ^ N) =O[𝓝 0] fun t => t ^ j := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [mem_ball_zero_iff] at ht
    rw [one_mul, norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) ht.le hj
  have hP : (fun t : ℝ => ((j.factorial : ℝ)⁻¹ * t ^ j) • iteratedDeriv j f 0) =o[𝓝 0]
      fun t => t ^ j := by
    refine ((ho.trans_isBigO hNj).sub hT).congr (fun t => ?_) (fun t => rfl)
    rw [sub_sub_cancel, hTj]
  by_contra hc
  have hcpos : 0 < ‖iteratedDeriv j f 0‖ := norm_pos_iff.2 hc
  have hjf : 0 < (j.factorial : ℝ)⁻¹ := by positivity
  have hε : 0 < (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j f 0‖ / 2 := by positivity
  obtain ⟨t, ht, ht0⟩ := ((hP.def hε).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
  rw [norm_smul, norm_mul, norm_inv, Real.norm_natCast] at ht
  have htj : 0 < ‖t ^ j‖ := norm_pos_iff.2 (pow_ne_zero _ ht0)
  nlinarith [mul_pos (mul_pos hjf hcpos) htj]

/-- **Uniqueness of the Taylor polynomial.** If `g : E → G` is of class `C^N` and
`g(x) = o(‖x‖^N)` at `0` (e.g. `g(x) = O(‖x‖^{N+1})`), then its derivatives of orders `0, …, N`
vanish at `0`: on each line, `t ↦ g(t v)` has `D^j g(0)(v, …, v)` as its `j`-th derivative at `0`,
which vanishes (Taylor's theorem on the line); `D^j g(0)` is symmetric
(`iteratedFDeriv_comp_perm_of_contDiff`), so it is zero by polarization
(`eq_zero_of_symm_of_diag`). -/
@[tmio T, powerlib_foundation] theorem iteratedFDeriv_eq_zero_of_isLittleO
    {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {N : ℕ}
    (hg : ContDiff ℝ N g)
    (ho : g =o[𝓝 0] fun x => ‖x‖ ^ N) : ∀ j ≤ N, iteratedFDeriv ℝ j g 0 = 0 := by
  intro j hj
  refine eq_zero_of_symm_of_diag _
    (iteratedFDeriv_comp_perm_of_contDiff j (hg.of_le (by exact_mod_cast hj)) 0) fun v => ?_
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hf : ContDiff ℝ N (g ∘ L) := hg.comp L.contDiff
  have hfo : (g ∘ L) =o[𝓝 0] fun t => t ^ N := by
    have h1 : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    refine (ho.comp_tendsto h1).trans_isBigO
      (Asymptotics.IsBigO.of_bound (‖v‖ ^ N) (Eventually.of_forall fun t => ?_))
    simp [L, norm_smul, mul_pow, mul_comm]
  have h := iteratedDeriv_eq_zero_of_isLittleO hf hfo j hj
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hg 0
    (by exact_mod_cast hj)] at h
  simpa [L] using h

end powerlib.Asymptotics
