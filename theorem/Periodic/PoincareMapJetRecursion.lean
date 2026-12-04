import theorem.Periodic.PoincareMapJetClosedForm

/-! # The Poincaré map and the return time at every order: the recursion on the diagonal

`theorem/Periodic/PoincareMapJet.lean` defines the coefficients `τ_N = returnTimeJet f x_* T N` and
`Π_N = poincareJet f x_* T N` of the return time and of the Poincaré map through the formal
composition of the section series with `(P(T), τ)` (`ImplicitJet.secJet`);
`theorem/Periodic/PoincareMapJetClosedForm.lean` writes them out up to the order three. This module
gives them at every order `N` on the diagonal. Let `p = x_*(0)`, `v = f(p)`, let
`u_j(e) = P_j(T)(e, …, e)` be the variations at time `T` (`flowDiag`: `u₁ = M e`, `u₂`, `u₃` the
second and third variations of `theorem/Periodic/JetVariation.lean`, `u₄`, `u₅` the fourth and
fifth of `theorem/Periodic/JetVariationHigher.lean`), and let `D^kF_m(p)` be the derivatives of
the iterated Lie derivatives `F_m` (`PoincareMapJet.lieDeriv`: the time derivatives of the flow,
`x(T + s; ξ) = ∑_m (s^m/m!) F_m(x(T; ξ))`). The Faà di Bruno expansion of `x(T + σ; p + e)` in
`σ = ∑_j t_j` and `x(T; p + e) − p = ∑_j u_j` has the coefficient of order `N`

`W_N(u, t) = ∑_c ∑_{m ≤ |c|} (m! (|c| − m)!)⁻¹ t_{c₁} ⋯ t_{c_m} D^{|c|−m}F_m(p)(u_{c_{m+1}}, …,
u_{c_{|c|}})`,

the sum over the compositions `c = (c₁, …, c_{|c|})` of `N` (`sectionCoeff`; it is the diagonal of
the composite of the section series, `comp_sectionSeries_diag`), and `t_N` enters only through
`t_N v` (`sectionCoeff_update`). With `R_N(e) = W_N(u(e), (τ₁(e), …, τ_{N−1}(e), 0, …))`
(`jetRemainder`: every term of order `N` but `τ_N v`), the section condition
`v ⬝ (Π(p + e) − p) = 0` gives, for every `N ≥ 1`,

`τ_N(e) = −(v ⬝ R_N(e))/(v ⬝ v)` and `Π_N(e) = R_N(e) + τ_N(e) v`

(`returnTimeJet_diag`, `poincareJet_diag`), and `Π_N(e) = W_N(u(e), τ(e))`
(`poincareJet_eq_sectionCoeff`). As `R_N` reads `τ_j` for `j < N` only, this is a recursion in
scalars: `secTimes`, `returnTimes` compute `τ₁(e), τ₂(e), …` from `u(e)` alone, and the diagonal
values of `returnTimeJet` are its values (`secJet_diag` for every jet of the state and every
section functional, `returnTimeJet_eq_returnTimes`). For `f` of class `C^{N+1}` the return time
and the Poincaré map of `PoincareSection.exists_poincareMap` have the expansion of order `N` with
these coefficients (`exists_poincareMap_jet_recursion`). The orders four and five are written out
in `theorem/Periodic/PoincareMapJetFourth.lean` and `theorem/Periodic/PoincareMapJetFifth.lean`.

Scope.
* The identities of the coefficients hold for every field `f` (Mathlib `fderiv`, `iteratedFDeriv`;
  no smoothness), every jet `U` of the state and every section functional `ℓ` (`secJet_diag`);
  the expansion needs `f` of class `C^{N+1}` and globally Lipschitz, as
  `PoincareMapJet.exists_poincareMap_jet`.
* On the diagonal `(e, …, e)`: the coefficients are not symmetric, and off the diagonal the
  recursion is `ImplicitJet.secJet` itself; the diagonal determines the symmetric part, which is
  what the reductions read (`DegenerateFlipClosedForm.linearDeriv_diag_congr`).
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (the Taylor
coefficients of a Poincaré map through those of the return time); the composition of formal
multilinear series (Mathlib `FormalMultilinearSeries.comp`, a sum over compositions: the
Faà di Bruno formula); the closed forms of `theorem/Periodic/PoincareMapJetClosedForm.lean`,
which stop at the order three.

Results.
* `comp_diag` — the composite coefficient on the diagonal.
* `sectionSeries_apply`, `sectionCoeff`, `sectionCoeff_eq_sum`, `comp_sectionSeries_diag`,
  `sectionCoeff_congr`, `sectionCoeff_update` — the coefficient `W_N` of the time-shifted flow.
* `secTimes`, `returnTimes`, `secTimes_of_lt`, `secTimes_of_le`, `returnTimes_succ`,
  `secJet_diag` — the recursion of the time coefficients.
* `flowDiag`, `flowDiag_one`, `jetRemainder`, `returnTimeJet_eq_returnTimes`,
  `poincareJet_eq_sectionCoeff`, **`returnTimeJet_diag`**, **`poincareJet_diag`**,
  **`exists_poincareMap_jet_recursion`** — the return time and the Poincaré map at every order.

Corrections.
None: an extension (the coefficients of `PoincareMapJet` in closed form at every order).

Family and connection conclusions.
None: static evidence on autonomous ODEs (the Taylor coefficients of a Poincaré map).
-/

noncomputable section
namespace powerlib.Periodic.PoincareMapJetRecursion

open Set Matrix Function Filter Topology
open scoped Nat
open FlowDerivative FlipOrbit PoincareSection ImplicitJet PoincareMapJet

/-! ## Composite coefficients on the diagonal -/

section Diag

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The composite coefficient on the diagonal** reads the inner coefficients on the diagonal:
`(q ∘ p)_N(e, …, e) = ∑_c q_{|c|}(p_{c₁}(e, …, e), …, p_{c_{|c|}}(e, …, e))`, the sum over the
compositions `c` of `N` (Mathlib `FormalMultilinearSeries.comp`). -/
@[tmio T, powerlib_foundation] theorem comp_diag (q : FormalMultilinearSeries ℝ F G)
    (p : FormalMultilinearSeries ℝ E F) (N : ℕ) (e : E) :
    q.comp p N (fun _ => e) =
      ∑ c : Composition N, q c.length (fun i => p (c.blocksFun i) (fun _ => e)) := by
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply]
  rfl

end Diag

/-! ## The coefficients of the section series along given jets -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The section series off the diagonal**: for `y = ((u₀, s₀), …, (u_{d−1}, s_{d−1}))`,
`h_d(y) = ∑_{m ≤ d} (m! (d − m)!)⁻¹ s₀ ⋯ s_{m−1} D^{d−m}F_m(p)(u_m, …, u_{d−1})`, `F_m` the
iterated Lie derivatives (`PoincareMapJet.lieDeriv`): the time shifts come first. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_apply (f : E → E) (p : E) (d : ℕ)
    (y : Fin d → E × ℝ) :
    sectionSeries f p d y = ∑ m ∈ Finset.range (d + 1), if hm : m ≤ d then
      (((m ! : ℝ)⁻¹ * ((d - m) ! : ℝ)⁻¹) * ∏ i : Fin m, (y (Fin.castLE hm i)).2) •
        iteratedFDeriv ℝ (d - m) (lieDeriv f m) p
          (fun j => (y ⟨m + j, by have := j.2; omega⟩).1)
    else 0 := by
  simp only [sectionSeries, _root_.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [_root_.smul_apply, ContinuousMultilinearMap.domDomCongr_apply,
      pairTerm_apply, smul_smul]
    rfl
  · rfl

/-- **The coefficient of order `N` of the time-shifted flow along given jets.** For jets `u_j`
of the state displacement and `t_j` of the time shift (`j ≥ 1`), the coefficient of order `N` of
`H(∑ⱼ u_j, ∑ⱼ t_j)`, `H(u, s) = ∑_{m, k} s^m/(m! k!) D^kF_m(p)(u, …, u)` the section series
(Faà di Bruno):
`W_N(u, t) = ∑_c ∑_{m ≤ |c|} (m! (|c| − m)!)⁻¹ t_{c₁} ⋯ t_{c_m} D^{|c|−m}F_m(p)(u_{c_{m+1}}, …,
u_{c_{|c|}})`, the sum over the compositions `c = (c₁, …, c_{|c|})` of `N`; `m` blocks go to the
time shift, the others to the state. -/
def sectionCoeff (f : E → E) (p : E) (N : ℕ) (u : ℕ → E) (t : ℕ → ℝ) : E :=
  ∑ c : Composition N, ∑ m ∈ Finset.range (c.length + 1), if hm : m ≤ c.length then
    (((m ! : ℝ)⁻¹ * ((c.length - m) ! : ℝ)⁻¹) * ∏ i : Fin m, t (c.blocksFun (Fin.castLE hm i))) •
      iteratedFDeriv ℝ (c.length - m) (lieDeriv f m) p
        (fun j => u (c.blocksFun ⟨m + j, by have := j.2; omega⟩))
  else 0

/-- `W_N(u, t) = ∑_c h_{|c|}((u_{c₁}, t_{c₁}), …, (u_{c_{|c|}}, t_{c_{|c|}}))`. -/
@[tmio T, powerlib_foundation] theorem sectionCoeff_eq_sum (f : E → E) (p : E) (N : ℕ)
    (u : ℕ → E) (t : ℕ → ℝ) :
    sectionCoeff f p N u t = ∑ c : Composition N,
      sectionSeries f p c.length (fun i => (u (c.blocksFun i), t (c.blocksFun i))) := by
  simp only [sectionCoeff, sectionSeries_apply]

/-- **The section series composed with given jets, on the diagonal**: `W_N`. -/
@[tmio T, powerlib_foundation] theorem comp_sectionSeries_diag (f : E → E) (p : E)
    (U : FormalMultilinearSeries ℝ E E) (S : FormalMultilinearSeries ℝ E ℝ) (N : ℕ) (e : E) :
    (sectionSeries f p).comp (pairSeries U S) N (fun _ => e) =
      sectionCoeff f p N (fun i => U i (fun _ => e)) (fun i => S i (fun _ => e)) := by
  rw [comp_diag, sectionCoeff_eq_sum]
  rfl

/-- `W_N(u, t)` reads `u_j`, `t_j` for `1 ≤ j ≤ N` only. -/
@[tmio T, powerlib_foundation] theorem sectionCoeff_congr (f : E → E) (p : E) {N : ℕ}
    {u u' : ℕ → E} {t t' : ℕ → ℝ} (hu : ∀ i, 1 ≤ i → i ≤ N → u i = u' i)
    (ht : ∀ i, 1 ≤ i → i ≤ N → t i = t' i) :
    sectionCoeff f p N u t = sectionCoeff f p N u' t' := by
  rw [sectionCoeff_eq_sum, sectionCoeff_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext i
  rw [hu _ (c.one_le_blocksFun i) (c.blocksFun_le i), ht _ (c.one_le_blocksFun i)
    (c.blocksFun_le i)]

/-- **The top time coefficient enters only through `t_N f(p)`**: for `N ≥ 1`,
`W_N(u, t) = W_N(u, t with t_N = 0) + t_N f(p)` (only the single block reads `t_N`, through
`h₁(u, s) = u + s f(p)`). -/
@[tmio T, powerlib_foundation] theorem sectionCoeff_update (f : E → E) (p : E) {N : ℕ}
    (hN : 1 ≤ N) (u : ℕ → E) (t : ℕ → ℝ) :
    sectionCoeff f p N u t = sectionCoeff f p N u (update t N 0) + t N • f p := by
  have hN0 : 0 < N := hN
  rw [sectionCoeff_eq_sum, sectionCoeff_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.single N hN0)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Composition.single N hN0))]
  have hrest : ∀ c ∈ Finset.univ.erase (Composition.single N hN0),
      sectionSeries f p c.length (fun i => (u (c.blocksFun i), t (c.blocksFun i))) =
        sectionSeries f p c.length
          (fun i => (u (c.blocksFun i), update t N 0 (c.blocksFun i))) := by
    intro c hc
    have hc2 : 2 ≤ c.length := by
      have h1 := c.length_pos_of_pos hN0
      have h2 : c.length ≠ 1 := fun h' =>
        Finset.ne_of_mem_erase hc ((Composition.eq_single_iff_length hN0).2 h')
      omega
    congr 1
    funext i
    rw [update_of_ne (PeriodMapJet.blocksFun_lt hc2 i).ne]
  rw [Finset.sum_congr rfl hrest]
  have hsingle : ∀ s : ℕ → ℝ, sectionSeries f p (Composition.single N hN0).length
      (fun i => (u ((Composition.single N hN0).blocksFun i),
        s ((Composition.single N hN0).blocksFun i))) = u N + s N • f p := by
    intro s
    rw [← sectionSeries_one]
    exact (sectionSeries f p).congr (Composition.single_length hN0) fun i _ _ => by
      rw [Composition.single_blocksFun]
  rw [hsingle, hsingle, update_self, zero_smul, add_zero]
  abel

end Series

/-! ## The recursion of the time coefficients -/

section Recursion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The time coefficients on the diagonal, order by order.** For a section functional `ℓ` and
jets `u_j` of the state: `secTimes ℓ f p u k` holds `τ₁, …, τ_k` and `0` above `k`; the next one
is `τ_{k+1} = −ℓ(W_{k+1}(u, (τ₁, …, τ_k, 0, …)))/ℓ(f(p))` (`sectionCoeff`). -/
def secTimes (ℓ : E →L[ℝ] ℝ) (f : E → E) (p : E) (u : ℕ → E) : ℕ → ℕ → ℝ
  | 0 => 0
  | k + 1 => update (secTimes ℓ f p u k) (k + 1)
      (-ℓ (sectionCoeff f p (k + 1) u (secTimes ℓ f p u k)) / ℓ (f p))

/-- The time coefficients `τ_j = secTimes ℓ f p u j j`. -/
def returnTimes (ℓ : E →L[ℝ] ℝ) (f : E → E) (p : E) (u : ℕ → E) : ℕ → ℝ :=
  fun j => secTimes ℓ f p u j j

variable (ℓ : E →L[ℝ] ℝ) (f : E → E) (p : E) (u : ℕ → E)

@[tmio T, powerlib_foundation] theorem secTimes_of_lt :
    ∀ {k j : ℕ}, k < j → secTimes ℓ f p u k j = 0
  | 0, _, _ => rfl
  | k + 1, j, hkj => (update_of_ne (by omega) _ _).trans (secTimes_of_lt (by omega))

@[tmio T, powerlib_foundation] theorem secTimes_of_le :
    ∀ {k j : ℕ}, j ≤ k → secTimes ℓ f p u k j = returnTimes ℓ f p u j
  | 0, j, hj => by
    obtain rfl : j = 0 := by omega
    rfl
  | k + 1, j, hj => by
    rcases eq_or_ne j (k + 1) with rfl | hne
    · rfl
    · exact (update_of_ne hne _ _).trans (secTimes_of_le (by omega))

/-- **The recursion**: `τ_N = −ℓ(R_N)/ℓ(f(p))` with `R_N = W_N(u, (τ₁, …, τ_{N−1}, 0, …))`. -/
@[tmio T, powerlib_foundation] theorem returnTimes_succ (k : ℕ) :
    returnTimes ℓ f p u (k + 1) =
      -ℓ (sectionCoeff f p (k + 1) u (update (returnTimes ℓ f p u) (k + 1) 0)) / ℓ (f p) := by
  have h : returnTimes ℓ f p u (k + 1) =
      -ℓ (sectionCoeff f p (k + 1) u (secTimes ℓ f p u k)) / ℓ (f p) := update_self _ _ _
  rw [h, sectionCoeff_congr f p (fun _ _ _ => rfl) fun i _ hi => ?_]
  rcases eq_or_ne i (k + 1) with rfl | hne
  · rw [update_self, secTimes_of_lt ℓ f p u (Nat.lt_succ_self k)]
  · rw [update_of_ne hne, secTimes_of_le ℓ f p u (by omega)]

/-- **The crossing jets of the section series on the diagonal are the recursion.** For every jet
`U` of the state and every functional `ℓ`, the diagonal values of
`ImplicitJet.secJet (sectionSeries f p) U ℓ f(p) k` are `secTimes ℓ f p u k` with
`u_j = U_j(e, …, e)`. -/
@[tmio T, powerlib_foundation] theorem secJet_diag (U : FormalMultilinearSeries ℝ E E) (e : E) :
    ∀ k j, secJet (sectionSeries f p) U ℓ (f p) k j (fun _ => e) =
      secTimes ℓ f p (fun i => U i (fun _ => e)) k j
  | 0, j => rfl
  | k + 1, j => by
    rcases eq_or_ne j (k + 1) with rfl | hne
    · have h1 : secJet (sectionSeries f p) U ℓ (f p) (k + 1) (k + 1) = -(ℓ (f p))⁻¹ •
          ℓ.compContinuousMultilinearMap ((sectionSeries f p).comp
            (pairSeries U (secJet (sectionSeries f p) U ℓ (f p) k)) (k + 1)) := update_self _ _ _
      have h2 : secTimes ℓ f p (fun i => U i (fun _ => e)) (k + 1) (k + 1) =
          -ℓ (sectionCoeff f p (k + 1) (fun i => U i (fun _ => e))
            (secTimes ℓ f p (fun i => U i (fun _ => e)) k)) / ℓ (f p) := update_self _ _ _
      rw [h1, h2, _root_.smul_apply,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        comp_sectionSeries_diag]
      have h3 : (fun i => secJet (sectionSeries f p) U ℓ (f p) k i (fun _ => e)) =
          secTimes ℓ f p (fun i => U i (fun _ => e)) k := funext (secJet_diag U e k)
      rw [h3, smul_eq_mul]
      ring
    · have h1 : secJet (sectionSeries f p) U ℓ (f p) (k + 1) j =
          secJet (sectionSeries f p) U ℓ (f p) k j := update_of_ne hne _ _
      have h2 : secTimes ℓ f p (fun i => U i (fun _ => e)) (k + 1) j =
          secTimes ℓ f p (fun i => U i (fun _ => e)) k j := update_of_ne hne _ _
      rw [h1, h2, secJet_diag U e k j]

end Recursion

/-! ## The Poincaré map of a periodic orbit -/

section Orbit

variable {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ)

/-- The jets of the flow at time `T` on the diagonal: `u_j(e) = P_j(T)(e, …, e)`
(`PeriodMapJet.flowJet`; `u₁(e) = M e`, `u_j` the `j`-th variation, `JetVariation`,
`JetVariationHigher`). -/
def flowDiag (e : Fin n → ℝ) : ℕ → Fin n → ℝ := fun j =>
  PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T j
    (fun _ => e)

@[tmio T, powerlib_foundation] theorem flowDiag_one (e : Fin n → ℝ) :
    flowDiag f xs T e 1 = monodromy (variationalMatrix f xs) T 0 *ᵥ e := by
  rw [flowDiag, PeriodMapJet.flowJet_one, monodromy, zero_add]

/-- **The remainder of order `N`**: `R_N(e) = W_N(u(e), (τ₁(e), …, τ_{N−1}(e), 0, …))`, every term
of order `N` of `x(T + σ(e); p + e)` but `τ_N(e) f(p)`. -/
def jetRemainder (N : ℕ) (e : Fin n → ℝ) : Fin n → ℝ :=
  sectionCoeff f (xs 0) N (flowDiag f xs T e)
    (update (fun j => returnTimeJet f xs T j (fun _ => e)) N 0)

/-- **The return time at every order on the diagonal is the recursion**:
`τ_j(e) = returnTimes (f(p) ⬝ ·) f p u(e) j` for every `j`, `u_j(e) = P_j(T)(e, …, e)`. -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_eq_returnTimes (e : Fin n → ℝ) (j : ℕ) :
    returnTimeJet f xs T j (fun _ => e) =
      returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e) j :=
  secJet_diag (dotCLM (f (xs 0))) f (xs 0) _ e j j

/-- **The Poincaré map at every order on the diagonal**: `Π_N(e) = W_N(u(e), τ(e))`, the
coefficient of order `N` of `x(T + σ(e); p + e)` with `σ(e) = ∑ⱼ τⱼ(e)`. -/
@[tmio T, powerlib_foundation] theorem poincareJet_eq_sectionCoeff (N : ℕ) (e : Fin n → ℝ) :
    poincareJet f xs T N (fun _ => e) =
      sectionCoeff f (xs 0) N (flowDiag f xs T e)
        (fun j => returnTimeJet f xs T j (fun _ => e)) := by
  rw [poincareJet, crossJet, comp_sectionSeries_diag]
  refine sectionCoeff_congr f (xs 0) (fun _ _ _ => rfl) fun i _ hi => ?_
  rw [secJet_of_le _ _ _ _ hi]
  rfl

/-- **The return time at every order `N ≥ 1` on the diagonal**:
`τ_N(e) = −(f(p) ⬝ R_N(e))/(f(p) ⬝ f(p))`. -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_diag {N : ℕ} (hN : 1 ≤ N) (e : Fin n → ℝ) :
    returnTimeJet f xs T N (fun _ => e) =
      -(f (xs 0) ⬝ᵥ jetRemainder f xs T N e) / (f (xs 0) ⬝ᵥ f (xs 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hR : sectionCoeff f (xs 0) (k + 1) (flowDiag f xs T e)
      (update (returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e)) (k + 1) 0) =
        jetRemainder f xs T (k + 1) e := by
    refine sectionCoeff_congr f (xs 0) (fun _ _ _ => rfl) fun i _ _ => ?_
    rcases eq_or_ne i (k + 1) with rfl | hne
    · rw [update_self, update_self]
    · rw [update_of_ne hne, update_of_ne hne, returnTimeJet_eq_returnTimes]
  rw [returnTimeJet_eq_returnTimes, returnTimes_succ, hR, dotCLM_apply, dotCLM_apply]

/-- **The Poincaré map at every order `N ≥ 1` on the diagonal**:
`Π_N(e) = R_N(e) + τ_N(e) f(p)`, the projection of `R_N(e)` along `f(p)` onto `f(p)^⊥`. -/
@[tmio T, powerlib_foundation] theorem poincareJet_diag {N : ℕ} (hN : 1 ≤ N) (e : Fin n → ℝ) :
    poincareJet f xs T N (fun _ => e) =
      jetRemainder f xs T N e + returnTimeJet f xs T N (fun _ => e) • f (xs 0) := by
  rw [poincareJet_eq_sectionCoeff, sectionCoeff_update f (xs 0) hN, jetRemainder]

/-- **The Poincaré map to order `N` with the coefficients of the recursion.** For `f` of class
`C^{N+1}` (`N ≥ 1`), globally `K`-Lipschitz, and a nonconstant `T`-periodic orbit `x_*`, the return
time `τ` of `PoincareSection.exists_poincareMap` and its Poincaré map `Π` satisfy, for `‖e‖ ≤ ρ`,
`|τ(p + e) − T − ∑_{1 ≤ j ≤ N} τ̂_j(e)| ≤ C ‖e‖^{N+1}` and
`‖Π(p + e) − p − ∑_{1 ≤ j ≤ N} W_j(u(e), τ̂(e))‖ ≤ C ‖e‖^{N+1}`, where `u_j(e) = P_j(T)(e, …, e)`
are the variations at time `T` and `τ̂(e) = returnTimes (f(p) ⬝ ·) f p u(e)` is computed by the
recursion `τ̂_j = −(f(p) ⬝ W_j(u, (τ̂₁, …, τ̂_{j−1}, 0, …)))/(f(p) ⬝ f(p))`
(`PoincareMapJet.exists_poincareMap_jet`, `returnTimeJet_eq_returnTimes`,
`poincareJet_eq_sectionCoeff`). -/
@[tmio T, powerlib_foundation] theorem exists_poincareMap_jet_recursion
    {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal} {N : ℕ} (hf : ContDiff ℝ (N + 1) f)
    (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) (hN : 1 ≤ N) :
    ∃ τ : (Fin n → ℝ) → ℝ, τ (xs 0) = T ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ - xs 0‖ < r → f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
      ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
        |τ (xs 0 + e) - T - ∑ j ∈ Finset.Icc 1 N,
          returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e) j| ≤ C * ‖e‖ ^ (N + 1) ∧
        ‖poincareMap hfK τ (xs 0 + e) - xs 0 - ∑ j ∈ Finset.Icc 1 N,
          sectionCoeff f (xs 0) j (flowDiag f xs T e)
            (returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e))‖ ≤
          C * ‖e‖ ^ (N + 1) := by
  obtain ⟨τ, hτp, ⟨r, s, hr, -, -, hsec⟩, -, -, C, ρ, hC, hρ, hb⟩ :=
    exists_poincareMap_jet hf hfK hxs hT hper hne hN
  refine ⟨τ, hτp, ⟨r, hr, fun ξ hξ => (hsec ξ hξ).2⟩, C, ρ, hC, hρ, fun e he => ?_⟩
  have hτ : ∀ j, returnTimeJet f xs T j (fun _ => e) =
      returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e) j :=
    returnTimeJet_eq_returnTimes f xs T e
  have hP : ∀ j, poincareJet f xs T j (fun _ => e) = sectionCoeff f (xs 0) j (flowDiag f xs T e)
      (returnTimes (dotCLM (f (xs 0))) f (xs 0) (flowDiag f xs T e)) := fun j => by
    rw [poincareJet_eq_sectionCoeff, funext hτ]
  obtain ⟨h1, h2⟩ := hb e he
  simp only [hτ, hP] at h1 h2
  exact ⟨h1, h2⟩

end Orbit

end powerlib.Periodic.PoincareMapJetRecursion
