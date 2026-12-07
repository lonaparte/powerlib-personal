import theorem.Periodic.ImplicitJet
import theorem.Periodic.PoincareSection

/-! # The Taylor expansion of the Poincaré map and of the return time, to any order

For `ẋ = f(x)` with a nonconstant `T`-periodic orbit `x_*`, `p = x_*(0)`, `v = f(p) ≠ 0`, the
Poincaré map of the section `Σ = {v ⬝ (ξ − p) = 0}` is `Π(ξ) = x(τ(ξ); ξ)`
(`theorem/Periodic/PoincareSection.lean`). Its expansion follows from that of the flow at the fixed
time `T` (`theorem/Periodic/PeriodMapJet.lean`: `x(T; p + e) = p + u(e)` with
`u(e) = ∑_{1 ≤ j ≤ N} P_j(T)(e, …, e) + O(‖e‖^{N+1})`) and from the expansion in time: along a
solution `d^m x/dt^m = F_m(x)` for the iterated Lie derivatives `F₀ = id`, `F_{m+1} = DF_m f`
(`lieDeriv`), so Taylor's theorem in time gives
`x(T + s; ξ) = ∑_{m ≤ N} (s^m/m!) F_m(x(T; ξ)) + O(|s|^{N+1})` uniformly near `(p, 0)`
(`norm_sub_sum_taylor_le`, `exists_flow_time_taylor`). With `F_m` expanded at `p`
(`exists_lieDeriv_taylor`), `Π(p + e) = H(u(e), σ(e)) + O(‖e‖^{N+1})`, `σ(e) = τ(p + e) − T`, for
the polynomial `H(u, s) = ∑_{m + k ≤ N} s^m/(m! k!) D^kF_m(p)(u, …, u)`, the partial sum of the
**section series** on `E × ℝ` (`sectionSeries`, `sectionSeries_partialSum`; `h₁(u, s) = u + s v`).
The section equation `v ⬝ (Π(p + e) − p) = 0` is solved order by order
(`ImplicitJet.implicit_jet`):
`τ(p + e) = T + ∑_{1 ≤ j ≤ N} τ_j(e, …, e) + O(‖e‖^{N+1})` and
`Π(p + e) = p + ∑_{1 ≤ j ≤ N} Π_j(e, …, e) + O(‖e‖^{N+1})`, with `τ_j = −(v ⬝ W_j)/(v ⬝ v)`,
`Π_j = W_j + τ_j v` (`returnTimeJet`, `poincareJet`), `W_j` the composite coefficient of order `j`
of the section series along `(P(T), τ_1, …, τ_{j−1}, 0, …)`: a recursion in the flow jets
`P_j(T)`, `v` and the derivatives at `p` of the Lie derivatives. At order one
`τ₁(e) = −(v ⬝ M e)/(v ⬝ v)` and `Π₁ = sectionMatrix M v` (`returnTimeJet_one`,
`poincareJet_one`); the orders two and three in closed form are
`theorem/Periodic/PoincareMapJetClosedForm.lean`, every order on the diagonal (`W_j` a sum over
the compositions of `j`, `τ_j` a scalar recursion) `theorem/Periodic/PoincareMapJetRecursion.lean`,
the orders four and five written out `theorem/Periodic/PoincareMapJetFourth.lean` and
`theorem/Periodic/PoincareMapJetFifth.lean`. This is the Taylor hypothesis of the critical
cases of `theorem/Periodic/AndronovWittCritical.lean`, derived from the field
(`exists_poincareMap_jet`; `theorem/Periodic/AndronovWittCriticalField.lean`).

Scope.
* `ẋ = f(x)` on `ℝ^{Fin n}` (sup norm), `f` of class `C^{N+1}` (`N ≥ 1`) and globally
  `K`-Lipschitz (the flow `FlowDerivative.flow` on `[0, ∞)`), `x_*` a global `T`-periodic solution
  with `f(x_*(0)) ≠ 0`. `C^{N+1}` is the regularity of the period-map expansion of order `N`
  (`PeriodMapJet.periodMap_jet_of_contDiff`); the Lie derivatives need `C^N` only.
* The return time is any `τ` with `τ(p) = T`, differentiable at `p`, whose Poincaré map lies on
  the section near `p` (`poincareMap_jet`), for instance that of
  `PoincareSection.exists_poincareMap` (`exists_poincareMap_jet`: remainder bounds `C ‖e‖^{N+1}`
  for `‖e‖ ≤ ρ`; the constants are stated to exist).
* The expansions hold for all displacements `e`, not only on the section; the coefficients are
  multilinear maps, not necessarily symmetric.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §1.5 (the Poincaré map of a
cycle) and §5.4 (its Taylor coefficients through the return time); Hartman, *Ordinary
Differential Equations*, Ch. V (the higher variational equations); the open item of
`theorem/Periodic/AndronovWittCritical.lean` (Scope: the cubic Taylor expansion of `Π` is a
hypothesis; "deriving it from the expansion of the flow (`PeriodMapJet`, `PeriodMapTaylor`)
through the return time is not done here").

Results.
* Time: `hasDerivAt_sum_pow_smul`, `norm_sub_sum_taylor_le` (Taylor's theorem in time).
* Lie derivatives: `lieDeriv`, `contDiff_lieDeriv`, `hasDerivAt_lieDeriv`, `lieDeriv_one`
  (`F₁ = f`).
* The section series: `pairTerm`, `pairTerm_apply`, `pairTerm_diag`, `sectionSeries`,
  `sectionSeries_diag`, `sectionSeries_partialSum`, `sectionSeries_zero`, `sectionSeries_one`.
* The orbit: `returnTimeJet`, `poincareJet`, `exists_flow_time_taylor`, `exists_lieDeriv_taylor`,
  `isBigO_poincareMap_sub_sectionSeries`, `isBigO_periodMap_sub_jet`, **`poincareMap_jet`**,
  **`exists_poincareMap_jet`**, `returnTimeJet_one`, `poincareJet_one`.

Corrections.
None: an extension (the open item of `theorem/Periodic/AndronovWittCritical.lean`).

Family and connection conclusions.
None: static evidence on autonomous ODEs (the Taylor expansion of a Poincaré map).
-/

noncomputable section
namespace powerlib.Periodic.PoincareMapJet

open Set Matrix Function Filter Topology Asymptotics
open scoped Matrix.Norms.Operator Nat
open FlowDerivative FlipOrbit PoincareSection ImplicitJet

/-! ## Taylor's theorem in time for a curve whose derivatives are given -/

section Time

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `r ↦ ∑_{m ≤ N+1} (r^m/m!) c_m` is `∑_{m ≤ N} (r^m/m!) c_{m+1}`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_sum_pow_smul (N : ℕ) (c : ℕ → F) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ∑ m ∈ Finset.range (N + 2), (r ^ m / m !) • c m)
      (∑ m ∈ Finset.range (N + 1), (r ^ m / m !) • c (m + 1)) r := by
  have e : (fun r : ℝ => ∑ m ∈ Finset.range (N + 2), (r ^ m / m !) • c m) =
      fun r : ℝ => ∑ m ∈ Finset.range (N + 1), (r ^ (m + 1) / (m + 1) !) • c (m + 1) + c 0 := by
    funext r
    rw [Finset.sum_range_succ']
    simp
  rw [e]
  have hs : HasDerivAt
      (fun r : ℝ => ∑ m ∈ Finset.range (N + 1), (r ^ (m + 1) / (m + 1) !) • c (m + 1))
      (∑ m ∈ Finset.range (N + 1), (r ^ m / m !) • c (m + 1)) r := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h := ((hasDerivAt_pow (m + 1) r).div_const ((m + 1) ! : ℝ)).smul_const (c (m + 1))
    convert h using 2
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
  exact hs.add_const (c 0)

/-- **Taylor's theorem in time.** If `g₀, g₁, …, g_{N+1}` are curves with `g_m' = g_{m+1}` on
the segment between `a` and `a + s` (`m ≤ N`) and `‖g_{N+1}‖ ≤ B` there, then
`‖g₀(a + s) − ∑_{m ≤ N} (s^m/m!) g_m(a)‖ ≤ B |s|^{N+1}` (induction on `N`, the mean value
inequality on the segment). For a solution of `ẋ = f(x)`, `g_m = F_m ∘ x` with the iterated Lie
derivatives `F_m` of the field (`lieDeriv`). -/
@[tmio T, powerlib_foundation] theorem norm_sub_sum_taylor_le (N : ℕ) :
    ∀ {g : ℕ → ℝ → F} {a s B : ℝ},
      (∀ m, m ≤ N → ∀ t ∈ uIcc a (a + s), HasDerivAt (g m) (g (m + 1) t) t) →
      (∀ t ∈ uIcc a (a + s), ‖g (N + 1) t‖ ≤ B) →
      ‖g 0 (a + s) - ∑ m ∈ Finset.range (N + 1), (s ^ m / m !) • g m a‖ ≤ B * |s| ^ (N + 1) := by
  induction N with
  | zero =>
    intro g a s B hg hB
    have h := (convex_uIcc a (a + s)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hg 0 le_rfl t ht).hasDerivWithinAt) hB left_mem_uIcc right_mem_uIcc
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, pow_one]
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at h
  | succ N ih =>
    intro g a s B hg hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a left_mem_uIcc)
    have hsub : ∀ r ∈ uIcc 0 s, uIcc a (a + r) ⊆ uIcc a (a + s) := fun r hr =>
      uIcc_subset_uIcc left_mem_uIcc (by
        rw [mem_uIcc] at hr ⊢
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
    set R : ℝ → F := fun r => g 0 (a + r) - ∑ m ∈ Finset.range (N + 2), (r ^ m / m !) • g m a
      with hRdef
    set R' : ℝ → F := fun r => g 1 (a + r) -
      ∑ m ∈ Finset.range (N + 1), (r ^ m / m !) • g (m + 1) a with hR'def
    have hderiv : ∀ r ∈ uIcc 0 s, HasDerivWithinAt R (R' r) (uIcc 0 s) r := by
      intro r hr
      have hr' : a + r ∈ uIcc a (a + s) := hsub r hr right_mem_uIcc
      have h1 : HasDerivAt (fun r => g 0 (a + r)) (g 1 (a + r)) r :=
        HasDerivAt.comp_const_add a r (hg 0 (Nat.zero_le _) (a + r) hr')
      exact (h1.sub (hasDerivAt_sum_pow_smul N (fun m => g m a) r)).hasDerivWithinAt
    have hbound : ∀ r ∈ uIcc 0 s, ‖R' r‖ ≤ B * |s| ^ (N + 1) := fun r hr => by
      have h := ih (g := fun m => g (m + 1)) (a := a) (s := r) (B := B)
        (fun m hm t ht => hg (m + 1) (by omega) t (hsub r hr ht))
        (fun t ht => hB t (hsub r hr ht))
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) hB0)
      simpa using abs_sub_left_of_mem_uIcc hr
    have hmv := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      left_mem_uIcc right_mem_uIcc
    have hR0 : R 0 = 0 := by
      simp only [hRdef, add_zero]
      rw [Finset.sum_range_succ']
      simp
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc _ = ‖R s‖ := rfl
      _ ≤ B * |s| ^ (N + 1) * |s| := hmv
      _ = B * |s| ^ (N + 1 + 1) := by ring

end Time

/-! ## The iterated Lie derivatives of the field -/

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated Lie derivatives `F₀ = id`, `F_{m+1}(y) = DF_m(y) f(y)`: along a solution of
`ẋ = f(x)`, `d^m x/dt^m = F_m(x)` (`hasDerivAt_lieDeriv`); `F₁ = f`, `F₂ = Df f`,
`F₃ = D²f(f, f) + Df Df f`. -/
def lieDeriv (f : E → E) : ℕ → E → E
  | 0 => id
  | m + 1 => fun y => fderiv ℝ (lieDeriv f m) y (f y)

/-- For `f` of class `C^{N+1}`, `F_m` is of class `C^{N+2−m}` (`m ≤ N + 1`). -/
@[tmio T, powerlib_foundation] theorem contDiff_lieDeriv {f : E → E} {N : ℕ}
    (hf : ContDiff ℝ (N + 1) f) :
    ∀ m, m ≤ N + 1 → ContDiff ℝ (N + 1 + 1 - m : ℕ) (lieDeriv f m)
  | 0, _ => contDiff_id
  | m + 1, hm => by
    have h := contDiff_lieDeriv hf m (by omega)
    have h1 : ContDiff ℝ (N + 1 + 1 - (m + 1) : ℕ) (fderiv ℝ (lieDeriv f m)) :=
      h.fderiv_right (by exact_mod_cast (by omega : N + 1 + 1 - (m + 1) + 1 ≤ N + 1 + 1 - m))
    exact h1.clm_apply (hf.of_le (by exact_mod_cast (by omega : N + 1 + 1 - (m + 1) ≤ N + 1)))

/-- Along a solution, `d/dt F_m(x(t)) = F_{m+1}(x(t))`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_lieDeriv {f : E → E} {m : ℕ} {x : ℝ → E}
    {t : ℝ} (hx : HasDerivAt x (f (x t)) t) (hd : DifferentiableAt ℝ (lieDeriv f m) (x t)) :
    HasDerivAt (fun r => lieDeriv f m (x r)) (lieDeriv f (m + 1) (x t)) t :=
  hd.hasFDerivAt.comp_hasDerivAt t hx

/-- The first Lie derivative is the field: `F₁ = f`. -/
@[tmio T, powerlib_foundation] theorem lieDeriv_one (f : E → E) : lieDeriv f 1 = f :=
  funext fun y => by simp [lieDeriv]

end Lie

/-! ## The joint expansion in the state and the time -/

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `(m + k)`-linear map `((u₁, s₁), …) ↦ s₁ ⋯ s_m D(u_{m+1}, …, u_{m+k})` on `E × ℝ`,
whose diagonal is `s^m D(u, …, u)` (`pairTerm_diag`). -/
def pairTerm (m k : ℕ) (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (m + k) => E × ℝ) E :=
  ((((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.snd ℝ E ℝ)).smulRight
      (D.compContinuousLinearMap (fun _ => ContinuousLinearMap.fst ℝ E ℝ))).uncurrySum).domDomCongr
    finSumFinEquiv

@[tmio T, powerlib_foundation] theorem pairTerm_apply (m k : ℕ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E) (y : Fin (m + k) → E × ℝ) :
    pairTerm m k D y =
      (∏ i : Fin m, (y (Fin.castAdd k i)).2) • D (fun i => (y (Fin.natAdd m i)).1) := by
  simp [pairTerm]

@[tmio T, powerlib_foundation] theorem pairTerm_diag (m k : ℕ)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E) (y : E × ℝ) :
    pairTerm m k D (fun _ => y) = y.2 ^ m • D (fun _ => y.1) := by
  simp [pairTerm_apply, Finset.prod_const]

/-- **The section series.** The series on `E × ℝ` whose partial sum of order `N` is
`H(u, s) = ∑_{m + k ≤ N} s^m/(m! k!) D^kF_m(p)(u, …, u)`: the Taylor polynomial in the time
shift `s` of `x(T + s)` (with `d^m x/dt^m = F_m(x)`) composed with the Taylor polynomials of the
Lie derivatives `F_m` at `p` in the state displacement `u = x(T) − p`. -/
def sectionSeries (f : E → E) (p : E) : FormalMultilinearSeries ℝ (E × ℝ) E := fun d =>
  ∑ m ∈ Finset.range (d + 1), if hm : m ≤ d then
    (((m ! : ℝ)⁻¹ * ((d - m) ! : ℝ)⁻¹) • (pairTerm m (d - m)
      (iteratedFDeriv ℝ (d - m) (lieDeriv f m) p)).domDomCongr (finCongr (Nat.add_sub_of_le hm)))
  else 0

@[tmio T, powerlib_foundation] theorem sectionSeries_diag (f : E → E) (p : E) (d : ℕ)
    (y : E × ℝ) :
    sectionSeries f p d (fun _ => y) = ∑ m ∈ Finset.range (d + 1),
      (((m ! : ℝ)⁻¹ * ((d - m) ! : ℝ)⁻¹) * y.2 ^ m) •
        iteratedFDeriv ℝ (d - m) (lieDeriv f m) p (fun _ => y.1) := by
  simp only [sectionSeries, _root_.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [dite_eq_left (by simp only [Finset.mem_range] at hm; omega), _root_.smul_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [pairTerm_diag, smul_smul]

/-- The partial sum of order `N` of the section series is the double sum
`∑_{m ≤ N} (s^m/m!) ∑_{k ≤ N − m} D^kF_m(p)(u, …, u)/k!` (Mathlib `Finset.sum_range_diag_flip`). -/
@[tmio T, powerlib_foundation] theorem sectionSeries_partialSum (f : E → E) (p : E) (N : ℕ)
    (u : E) (s : ℝ) :
    (sectionSeries f p).partialSum (N + 1) (u, s) = ∑ m ∈ Finset.range (N + 1),
      (s ^ m / m !) • ∑ k ∈ Finset.range (N + 1 - m),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => u) := by
  rw [FormalMultilinearSeries.partialSum]
  simp only [sectionSeries_diag]
  rw [Finset.sum_range_diag_flip (N + 1) (fun m k => (((m ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹) * s ^ m) •
    iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => u))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  ring

@[tmio T, powerlib_foundation] theorem sectionSeries_zero (f : E → E) (p : E)
    (m : Fin 0 → E × ℝ) : sectionSeries f p 0 m = p := by
  rw [show m = fun _ => 0 from Subsingleton.elim _ _, sectionSeries_diag]
  simp [lieDeriv]

@[tmio T, powerlib_foundation] theorem sectionSeries_one (f : E → E) (p : E) (u : E) (s : ℝ) :
    sectionSeries f p 1 (fun _ => (u, s)) = u + s • f p := by
  rw [sectionSeries_diag, Finset.sum_range_succ, Finset.sum_range_one]
  simp [lieDeriv, iteratedFDeriv_one_apply]

end Joint

/-! ## The Poincaré map of a periodic orbit -/

section Orbit

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K : NNReal} {N : ℕ}

/-- **The coefficients of the return time.** `returnTimeJet f x_* T j` is the `j`-linear form
`τ_j` of `τ(p + e) = T + ∑_j τ_j(e, …, e) + …`, `p = x_*(0)`, `v = f(p)`: the recursion
`ImplicitJet.secJet` for the section series of `f` at `p` (`sectionSeries`), the jet
`P_j = P_j(T)` of the flow along `x_*` (`PeriodMapJet.flowJet` of `A = Df(x_*)` and
`Q_k = D^kf(x_*)/k!`) and the section functional `ξ ↦ v ⬝ ξ`. -/
def returnTimeJet (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ) :
    FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ :=
  returnJet (sectionSeries f (xs 0))
    (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
    (dotCLM (f (xs 0))) (f (xs 0))

/-- **The coefficients of the Poincaré map.** `poincareJet f x_* T j` is the `j`-linear map
`Π_j` of `Π(p + e) = p + ∑_j Π_j(e, …, e) + …`: the composite coefficient of order `j` of the
section series along `(P(T), τ)` (`ImplicitJet.crossJet`). -/
def poincareJet (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ) :
    FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ) :=
  crossJet (sectionSeries f (xs 0))
    (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
    (dotCLM (f (xs 0))) (f (xs 0))

/-- **The flow near the orbit, expanded in time.** For `f` of class `C^{N+1}` and globally
Lipschitz and a `T`-periodic solution `x_*`, there are `B` and `δ > 0` with
`‖x(T + s; ξ) − ∑_{m ≤ N} (s^m/m!) F_m(x(T; ξ))‖ ≤ B |s|^{N+1}` for `‖ξ − x_*(0)‖ < δ`,
`|s| < δ` (`norm_sub_sum_taylor_le` along the solution, `F_{N+1}` bounded near `x_*(0)` and the
joint continuity of the flow, `PoincareSection.hasStrictFDerivAt_flow_prod`). -/
@[tmio T, powerlib_foundation] theorem exists_flow_time_taylor (hf : ContDiff ℝ (N + 1) f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : xs T = xs 0) :
    ∃ B δ, 0 ≤ B ∧ 0 < δ ∧ ∀ ξ s, ‖ξ - xs 0‖ < δ → |s| < δ →
      ‖flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 ξ (T + s) -
        ∑ m ∈ Finset.range (N + 1), (s ^ m / m !) • lieDeriv f m
          (flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 ξ T)‖ ≤
        B * |s| ^ (N + 1) := by
  set hGc : Continuous (uncurry fun _ : ℝ => f) := hfK.continuous.comp continuous_snd
  set Fl := flow (G := fun _ => f) hGc (fun _ => hfK) 0 with hFl
  set p := xs 0 with hp
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have hFlp : Fl p T = p := by
    have h := flow_eq hGc (fun _ => hfK) (β := xs) rfl (fun r _ => (hxs r).hasDerivWithinAt) T
      ⟨hT.le, le_rfl⟩
    rw [hFl, ← h, hper]
  have hcont : ContinuousAt (fun q : (Fin n → ℝ) × ℝ => Fl q.1 q.2) (p, T) :=
    (hasStrictFDerivAt_flow_prod hf1 hfK hxs hT).continuousAt
  set F := lieDeriv f (N + 1) with hF
  have hFc : Continuous F := (contDiff_lieDeriv hf (N + 1) le_rfl).continuous
  obtain ⟨ε, hε, hεF⟩ := Metric.continuousAt_iff.1 hFc.continuousAt 1 one_pos
  obtain ⟨δ₁, hδ₁, hδ₁Fl⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨‖F p‖ + 1, min δ₁ (T / 2), by positivity, lt_min hδ₁ (by positivity),
    fun ξ s hξ hs => ?_⟩
  have hsδ₁ : |s| < δ₁ := hs.trans_le (min_le_left _ _)
  have hsT : |s| < T / 2 := hs.trans_le (min_le_right _ _)
  have hξδ₁ : ‖ξ - p‖ < δ₁ := hξ.trans_le (min_le_left _ _)
  have hmem : ∀ t ∈ uIcc T (T + s), |t - T| ≤ |s| := fun t ht => by
    simpa using abs_sub_left_of_mem_uIcc ht
  have hpos : ∀ t ∈ uIcc T (T + s), 0 < t := fun t ht => by
    have := hmem t ht
    have := abs_lt.1 (this.trans_lt hsT)
    linarith [(abs_le.1 (hmem t ht)).1]
  have hnear : ∀ t ∈ uIcc T (T + s), ‖Fl ξ t - p‖ < ε := fun t ht => by
    have hd : dist (ξ, t) (p, T) < δ₁ := by
      rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
      exact max_lt hξδ₁ ((hmem t ht).trans_lt hsδ₁)
    have := hδ₁Fl hd
    rwa [hFlp, dist_eq_norm] at this
  have hsol := flow_solution hGc (fun _ => hfK) 0 ξ
  have h := norm_sub_sum_taylor_le (F := Fin n → ℝ) N (g := fun m t => lieDeriv f m (Fl ξ t))
    (a := T) (s := s) (B := ‖F p‖ + 1)
    (fun m hm t ht => by
      have ht0 := hpos t ht
      have hx : HasDerivAt (Fl ξ) (f (Fl ξ t)) t :=
        (hsol t (le_of_lt ht0)).hasDerivAt (Ici_mem_nhds ht0)
      exact hasDerivAt_lieDeriv hx ((contDiff_lieDeriv hf m (by omega)).differentiable
        (by exact_mod_cast (by omega : N + 1 + 1 - m ≠ 0)) _))
    (fun t ht => by
      have h1 := hεF (show dist (Fl ξ t) p < ε by rw [dist_eq_norm]; exact hnear t ht)
      rw [dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' (F (Fl ξ t)) (F p)
      show ‖F (Fl ξ t)‖ ≤ ‖F p‖ + 1
      have : ‖F (Fl ξ t)‖ ≤ ‖F p‖ + ‖F (Fl ξ t) - F p‖ := by
        have := norm_sub_norm_le (F (Fl ξ t)) (F p); linarith
      linarith)
  exact h

/-- **The Lie derivatives expanded at a point.** For `f` of class `C^{N+1}` there are constants
`C_m ≥ 0` with `‖F_m(p + u) − ∑_{k ≤ N − m} D^kF_m(p)(u, …, u)/k!‖ ≤ C_m ‖u‖^{N+1−m}` for
`‖u‖ ≤ 1` and `m ≤ N` (`PeriodMapTaylor.norm_taylor_le`; `F_m` is of class `C^{N+2−m}`). -/
@[tmio T, powerlib_foundation] theorem exists_lieDeriv_taylor (hf : ContDiff ℝ (N + 1) f)
    (p : Fin n → ℝ) :
    ∃ C : ℕ → ℝ, ∀ m, m ≤ N → 0 ≤ C m ∧ ∀ u : Fin n → ℝ, ‖u‖ ≤ 1 →
      ‖lieDeriv f m (p + u) - ∑ k ∈ Finset.range (N + 1 - m),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => u)‖ ≤
          C m * ‖u‖ ^ (N + 1 - m) := by
  have H : ∀ m, m ≤ N → ∃ C, 0 ≤ C ∧ ∀ u : Fin n → ℝ, ‖u‖ ≤ 1 →
      ‖lieDeriv f m (p + u) - ∑ k ∈ Finset.range (N + 1 - m),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => u)‖ ≤
          C * ‖u‖ ^ (N + 1 - m) := by
    intro m hm
    have hcd := contDiff_lieDeriv hf m (by omega)
    have hk : N + 1 - m = N - m + 1 := by omega
    have hle : ((N - m + 1 : ℕ) : WithTop ℕ∞) ≤ ((N + 1 + 1 - m : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : N - m + 1 ≤ N + 1 + 1 - m)
    obtain ⟨B, hB⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv hle).continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p (Metric.mem_closedBall_self zero_le_one))
    refine ⟨B / (N - m + 1)!, by positivity, fun u hu => ?_⟩
    have h := PeriodMapTaylor.norm_taylor_le (N := N - m) (f := lieDeriv f m) (x := p) (ρ := 1)
      (B := B) (fun y _ => (hcd.of_le hle).contDiffAt) hB hu
    rw [hk]
    exact h
  choose! C hC using H
  exact ⟨C, hC⟩

/-- **The Poincaré map against the section series.** With `σ(e) = τ(p + e) − T = O(‖e‖)` and
`u(e) = P(p + e) − p = O(‖e‖)` (`P` the period map),
`Π(p + e) = H(u(e), σ(e)) + O(‖e‖^{N+1})` for the partial sum `H` of order `N` of the section
series: the time expansion of the flow (`exists_flow_time_taylor`) read at the time
`τ(p + e) = T + σ(e)`, and the expansions of the Lie derivatives at `p`
(`exists_lieDeriv_taylor`) at `x(T; p + e) = p + u(e)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_poincareMap_sub_sectionSeries
    (hf : ContDiff ℝ (N + 1) f) (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : xs T = xs 0)
    {τ : (Fin n → ℝ) → ℝ} (hσ : (fun e => τ (xs 0 + e) - T) =O[𝓝 0] fun e => ‖e‖)
    (hu : (fun e => periodMap (G := fun _ => f) (hfK.continuous.comp continuous_snd)
      (fun _ => hfK) T (xs 0 + e) - xs 0) =O[𝓝 0] fun e => ‖e‖) :
    (fun e => poincareMap hfK τ (xs 0 + e) - (sectionSeries f (xs 0)).partialSum (N + 1)
      (periodMap (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) T
        (xs 0 + e) - xs 0, τ (xs 0 + e) - T)) =O[𝓝 0] fun e => ‖e‖ ^ (N + 1) := by
  set p := xs 0 with hp
  obtain ⟨B, δ, hB0, hδ, hTay⟩ := exists_flow_time_taylor hf hfK hxs hT hper
  obtain ⟨C, hC⟩ := exists_lieDeriv_taylor hf p
  obtain ⟨cσ, hcσ, hbσ⟩ := hσ.exists_pos
  obtain ⟨cu, hcu, hbu⟩ := hu.exists_pos
  have hσ0 := hσ.trans_tendsto tendsto_norm_zero
  have hu0 := hu.trans_tendsto tendsto_norm_zero
  refine IsBigO.of_bound (B * cσ ^ (N + 1) +
    ∑ m ∈ Finset.range (N + 1), cσ ^ m / m ! * (C m * cu ^ (N + 1 - m))) ?_
  filter_upwards [hbσ.bound, hbu.bound, Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ,
    hσ0 (Metric.ball_mem_nhds 0 hδ), hu0 (Metric.closedBall_mem_nhds 0 one_pos)] with
    e h1 h2 h3 h4 h5
  simp only [mem_preimage, mem_ball_zero_iff, mem_closedBall_zero_iff, Real.norm_eq_abs] at h3 h4 h5
  rw [norm_norm, Real.norm_eq_abs] at h1
  rw [norm_norm] at h2
  rw [norm_pow, norm_norm]
  set σe := τ (p + e) - T with hσe
  set ue := periodMap (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) T
    (p + e) - p with hue
  have hPi : poincareMap hfK τ (p + e) = flow (G := fun _ => f)
      (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 (p + e) (T + σe) := by
    rw [hσe, add_sub_cancel]; rfl
  have hPT : flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 (p + e)
      T = p + ue := by rw [hue, add_sub_cancel]; rfl
  have hA := hTay (p + e) σe (by rwa [add_sub_cancel_left]) h4
  rw [hPT] at hA
  rw [hPi, sectionSeries_partialSum]
  have hsplit : flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0
      (p + e) (T + σe) - ∑ m ∈ Finset.range (N + 1), (σe ^ m / m !) •
        ∑ k ∈ Finset.range (N + 1 - m),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => ue) =
      (flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 (p + e)
        (T + σe) - ∑ m ∈ Finset.range (N + 1), (σe ^ m / m !) • lieDeriv f m (p + ue)) +
      ∑ m ∈ Finset.range (N + 1), (σe ^ m / m !) • (lieDeriv f m (p + ue) -
        ∑ k ∈ Finset.range (N + 1 - m),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => ue)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  have hσb : |σe| ≤ cσ * ‖e‖ := h1
  have hub : ‖ue‖ ≤ cu * ‖e‖ := h2
  have hterm : ∀ m ∈ Finset.range (N + 1), ‖(σe ^ m / m !) • (lieDeriv f m (p + ue) -
      ∑ k ∈ Finset.range (N + 1 - m),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => ue))‖ ≤
      cσ ^ m / m ! * (C m * cu ^ (N + 1 - m)) * ‖e‖ ^ (N + 1) := by
    intro m hm
    have hmN : m ≤ N := by simp only [Finset.mem_range] at hm; omega
    obtain ⟨hC0, hCb⟩ := hC m hmN
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    calc |σe| ^ m / m ! * ‖lieDeriv f m (p + ue) - ∑ k ∈ Finset.range (N + 1 - m),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => ue)‖
        ≤ (cσ * ‖e‖) ^ m / m ! * (C m * (cu * ‖e‖) ^ (N + 1 - m)) := by
          gcongr
          exact (hCb ue h5).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hub _) hC0)
      _ = cσ ^ m / m ! * (C m * cu ^ (N + 1 - m)) * (‖e‖ ^ m * ‖e‖ ^ (N + 1 - m)) := by
          rw [mul_pow, mul_pow]; ring
      _ = cσ ^ m / m ! * (C m * cu ^ (N + 1 - m)) * ‖e‖ ^ (N + 1) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  calc _ ≤ B * |σe| ^ (N + 1) + ∑ m ∈ Finset.range (N + 1), ‖(σe ^ m / m !) •
        (lieDeriv f m (p + ue) - ∑ k ∈ Finset.range (N + 1 - m),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k (lieDeriv f m) p (fun _ => ue))‖ :=
        (norm_add_le _ _).trans (add_le_add hA (norm_sum_le _ _))
    _ ≤ B * (cσ * ‖e‖) ^ (N + 1) + ∑ m ∈ Finset.range (N + 1),
        cσ ^ m / m ! * (C m * cu ^ (N + 1 - m)) * ‖e‖ ^ (N + 1) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hσb _) hB0) (Finset.sum_le_sum hterm)
    _ = _ := by rw [mul_pow, ← Finset.sum_mul]; ring

/-- **The jet of the period map**, for an autonomous field of class `C^{N+1}`:
`P(p + e) − p − ∑_{1 ≤ j ≤ N} P_j(T)(e, …, e) = O(‖e‖^{N+1})`
(`PeriodMapJet.periodMap_jet_of_contDiff`, the bound of `D^{N+1}f` on a compact tube about the
orbit, and `PeriodMapJet.sum_flowJet_eq`). -/
@[tmio T, powerlib_foundation] theorem isBigO_periodMap_sub_jet (hf : ContDiff ℝ (N + 1) f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 ≤ T) (hper : xs T = xs 0) (hN : 1 ≤ N) :
    (fun e => periodMap (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) T
      (xs 0 + e) - xs 0 - ∑ j ∈ Finset.Icc 1 N, PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T j (fun _ => e)) =O[𝓝 0]
      fun e => ‖e‖ ^ (N + 1) := by
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  have hcpt : IsCompact ((fun q : ℝ × (Fin n → ℝ) => xs q.1 + q.2) ''
      (Icc 0 T ×ˢ Metric.closedBall 0 1)) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).image
      ((hxc.comp continuous_fst).add continuous_snd)
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := N + 1) (by exact_mod_cast le_rfl)).continuousOn
  obtain ⟨C, -, hC⟩ := PeriodMapJet.periodMap_jet_of_contDiff (G := fun _ => f)
    (hfK.continuous.comp continuous_snd) (fun _ => hfK) hN (fun _ => hf)
    ((hf.continuous_fderiv (by exact_mod_cast (Nat.succ_ne_zero N))).comp continuous_snd) hxs hT
    hper (fun k _ hk => (hf.continuous_iteratedFDeriv
      (by exact_mod_cast (by omega : k ≤ N + 1))).comp hxc) (ρ := 1) (B := B)
    (fun r hr y hy => hB y ⟨(r, y - xs r), ⟨hr, by
      rw [Metric.mem_closedBall, dist_zero_right]; rwa [Metric.mem_closedBall, dist_eq_norm] at hy⟩,
      by simp⟩)
  have hrad : 0 < min 1 (1 / Real.exp (K * T)) := by positivity
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℝ) hrad] with e he
  rw [mem_closedBall_zero_iff] at he
  have h := hC e he
  rw [norm_pow, norm_norm, PeriodMapJet.sum_flowJet_eq hN T e, ← sub_sub]
  exact h

/-- **The Taylor expansion of the return time and of the Poincaré map to order `N`.** Let `x_*`
be a `T`-periodic solution of `ẋ = f(x)`, `f` of class `C^{N+1}` (`N ≥ 1`) and globally
`K`-Lipschitz, `p = x_*(0)`, `v = f(p) ≠ 0`, and let `τ` be a return time with `τ(p) = T`,
differentiable at `p`, whose Poincaré map `Π(ξ) = x(τ(ξ); ξ)` lies on the section
`v ⬝ (Π(ξ) − p) = 0` near `p` (for instance `PoincareSection.exists_poincareMap`). Then
`τ(p + e) = T + ∑_{1 ≤ j ≤ N} τ_j(e, …, e) + O(‖e‖^{N+1})` and
`Π(p + e) = p + ∑_{1 ≤ j ≤ N} Π_j(e, …, e) + O(‖e‖^{N+1})`, with `τ_j = returnTimeJet f x_* T j`
and `Π_j = poincareJet f x_* T j` built from the flow jets `P_j(T)` of
`theorem/Periodic/PeriodMapJet.lean`, `v` and the Lie derivatives `F_m` of `f` at `p`
(`ImplicitJet.implicit_jet` with the section series; no Taylor hypothesis on `Π`). -/
@[tmio T, powerlib_foundation] theorem poincareMap_jet (hf : ContDiff ℝ (N + 1) f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) (hN : 1 ≤ N)
    {τ : (Fin n → ℝ) → ℝ} (hτp : τ (xs 0) = T) (hτ : DifferentiableAt ℝ τ (xs 0))
    (hsec : ∀ᶠ ξ in 𝓝 (xs 0), f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) :
    (fun e => τ (xs 0 + e) - T - ∑ j ∈ Finset.Icc 1 N, returnTimeJet f xs T j (fun _ => e))
        =O[𝓝 0] (fun e => ‖e‖ ^ (N + 1)) ∧
      (fun e => poincareMap hfK τ (xs 0 + e) - xs 0 -
        ∑ j ∈ Finset.Icc 1 N, poincareJet f xs T j (fun _ => e)) =O[𝓝 0]
          (fun e => ‖e‖ ^ (N + 1)) := by
  have hfix : xs T = xs 0 := by simpa using hper 0
  set p := xs 0 with hp
  set v := f p with hv
  set U := PeriodMapJet.flowJet (variationalMatrix f xs)
    (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T with hU
  have htend : Tendsto (fun e : Fin n → ℝ => p + e) (𝓝 0) (𝓝 p) :=
    (continuous_const.add continuous_id).tendsto' 0 p (by simp [hp])
  -- the crossing time is of order one
  have hσ : (fun e => τ (p + e) - T) =O[𝓝 0] fun e => ‖e‖ := by
    have h1 := hτ.hasFDerivAt.isBigO_sub.comp_tendsto htend
    have h2 : (fun e => τ (p + e) - T) =O[𝓝 0] fun e => e :=
      h1.congr (fun e => by simp [Function.comp, hτp]) (fun e => by simp [Function.comp])
    exact h2.norm_right
  -- the period map has the jet `U`
  have hu := isBigO_periodMap_sub_jet hf hfK hxs hT.le hfix hN
  have hu1 : (fun e => periodMap (G := fun _ => f) (hfK.continuous.comp continuous_snd)
      (fun _ => hfK) T (p + e) - p) =O[𝓝 0] fun e => ‖e‖ := by
    have hpow : (fun e : Fin n → ℝ => ‖e‖ ^ (N + 1)) =O[𝓝 0] fun e => ‖e‖ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℝ) one_pos] with e he
      rw [mem_closedBall_zero_iff] at he
      rw [norm_pow, norm_norm, one_mul]
      exact (pow_le_pow_of_le_one (norm_nonneg e) he (by omega : 1 ≤ N + 1)).trans_eq (pow_one _)
    have hUb : (fun e => ∑ j ∈ Finset.Icc 1 N, U j (fun _ => e)) =O[𝓝 0] fun e => ‖e‖ := by
      refine IsBigO.of_bound (∑ j ∈ Finset.Icc 1 N, ‖U j‖) ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin n → ℝ) one_pos] with e he
      rw [mem_closedBall_zero_iff] at he
      rw [norm_norm]
      exact norm_sum_diag_le U N he
    exact ((hu.trans hpow).add hUb).congr (fun e => sub_add_cancel _ _) fun _ => rfl
  have hP := isBigO_poincareMap_sub_sectionSeries hf hfK hxs hT hfix hσ hu1
  have hvv : dotCLM v v ≠ 0 := by
    rw [dotCLM_apply]
    exact fun h => hne (dotProduct_self_eq_zero.1 h)
  have hh1 : ∀ s : ℝ, sectionSeries f p 1 (fun _ => ((0 : Fin n → ℝ), s)) = s • v := fun s => by
    rw [sectionSeries_one, zero_add]
  have hsec' : ∀ᶠ e in 𝓝 0, dotCLM v (poincareMap hfK τ (p + e) -
      sectionSeries f p 0 (fun _ => 0)) = 0 := by
    filter_upwards [htend.eventually hsec] with e he
    rw [sectionSeries_zero, dotCLM_apply]
    exact he
  obtain ⟨h1, h2⟩ := implicit_jet (sectionSeries f p) U (dotCLM v) v hvv hh1 hN hP hu hσ hsec'
  refine ⟨h1, ?_⟩
  simp only [sectionSeries_zero] at h2
  exact h2

/-- **The Poincaré map of a periodic orbit with its expansion to order `N`.** For `f` of class
`C^{N+1}` (`N ≥ 1`), globally `K`-Lipschitz, and a nonconstant `T`-periodic orbit `x_*`
(`p = x_*(0)`, `f(p) ≠ 0`), the return time `τ` of `PoincareSection.exists_poincareMap` (the
section `f(p) ⬝ (Π(ξ) − p) = 0` with `|τ(ξ) − T| < s ≤ T/2` near `p`, `Π(p) = p`, the strict
derivative `sectionMatrix M f(p)`) has, with its Poincaré map, the expansions of order `N` with
explicit remainder bounds: for `‖e‖ ≤ ρ`,
`|τ(p + e) − T − ∑_{1 ≤ j ≤ N} τ_j(e, …, e)| ≤ C ‖e‖^{N+1}` and
`‖Π(p + e) − p − ∑_{1 ≤ j ≤ N} Π_j(e, …, e)‖ ≤ C ‖e‖^{N+1}` (`poincareMap_jet`). This is the
Taylor hypothesis of the critical-case reductions, derived from the field. -/
@[tmio T, powerlib_foundation] theorem exists_poincareMap_jet (hf : ContDiff ℝ (N + 1) f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) (hN : 1 ≤ N) :
    ∃ τ : (Fin n → ℝ) → ℝ, τ (xs 0) = T ∧
      (∃ r s : ℝ, 0 < r ∧ 0 < s ∧ s ≤ T / 2 ∧ ∀ ξ, ‖ξ - xs 0‖ < r →
        |τ ξ - T| < s ∧ f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0) ∧
      poincareMap hfK τ (xs 0) = xs 0 ∧
      HasStrictFDerivAt (poincareMap hfK τ)
        (Matrix.toLin' (sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0)))).toContinuousLinearMap (xs 0) ∧
      ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ e : Fin n → ℝ, ‖e‖ ≤ ρ →
        |τ (xs 0 + e) - T - ∑ j ∈ Finset.Icc 1 N, returnTimeJet f xs T j (fun _ => e)| ≤
          C * ‖e‖ ^ (N + 1) ∧
        ‖poincareMap hfK τ (xs 0 + e) - xs 0 -
          ∑ j ∈ Finset.Icc 1 N, poincareJet f xs T j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))
  obtain ⟨τ, hτp, hτD, ⟨r, s, hr, hs, hsT, hsec, -⟩, hPp, hPD, -⟩ :=
    exists_poincareMap hf1 hfK hxs hT hper hne
  have hsec' : ∀ᶠ ξ in 𝓝 (xs 0), f (xs 0) ⬝ᵥ (poincareMap hfK τ ξ - xs 0) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (xs 0) hr] with ξ hξ
    exact (hsec ξ (by rwa [Metric.mem_ball, dist_eq_norm] at hξ)).2
  obtain ⟨h1, h2⟩ := poincareMap_jet hf hfK hxs hT hper hne hN hτp
    hτD.hasFDerivAt.differentiableAt hsec'
  obtain ⟨c₁, hc₁, hb₁⟩ := h1.exists_pos
  obtain ⟨c₂, hc₂, hb₂⟩ := h2.exists_pos
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (hb₁.bound.and hb₂.bound)
  refine ⟨τ, hτp, ⟨r, s, hr, hs, hsT, hsec⟩, hPp, hPD, max c₁ c₂, ε / 2,
    le_max_of_le_left hc₁.le, by positivity, fun e he => ?_⟩
  have h := hεb (show dist e 0 < ε by rw [dist_zero_right]; linarith)
  rw [norm_pow, norm_norm, Real.norm_eq_abs] at h
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-! ## The coefficients of order one -/

/-- **The first coefficient of the return time**:
`τ₁(e) = −(v ⬝ M e)/(v ⬝ v)`, `M = Φ(T, 0)` the monodromy, `v = f(x_*(0))` (the derivative of
the return time of `PoincareSection.exists_returnTime`). -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_one (f : (Fin n → ℝ) → Fin n → ℝ)
    (xs : ℝ → Fin n → ℝ) (T : ℝ) (e : Fin n → ℝ) :
    returnTimeJet f xs T 1 (fun _ => e) =
      -(f (xs 0) ⬝ᵥ (monodromy (variationalMatrix f xs) T 0 *ᵥ e)) /
        (f (xs 0) ⬝ᵥ f (xs 0)) := by
  rw [returnTimeJet, returnJet_succ, _root_.smul_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    FormalMultilinearSeries.comp_coeff_one, pairSeries_apply, sectionSeries_one, dotCLM_apply,
    dotCLM_apply, PeriodMapJet.flowJet_one, monodromy, zero_add T]
  simp only [secJet, FormalMultilinearSeries.zero_apply, _root_.zero_apply, zero_smul, add_zero,
    smul_eq_mul]
  ring

/-- **The first coefficient of the Poincaré map is its Jacobian**:
`Π₁(e) = M e − ((v ⬝ M e)/(v ⬝ v)) v = sectionMatrix M v e`. -/
@[tmio T, powerlib_foundation] theorem poincareJet_one (f : (Fin n → ℝ) → Fin n → ℝ)
    (xs : ℝ → Fin n → ℝ) (T : ℝ) (e : Fin n → ℝ) :
    poincareJet f xs T 1 (fun _ => e) =
      sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0)) *ᵥ e := by
  have h := crossJet_succ (sectionSeries f (xs 0))
    (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
    (dotCLM (f (xs 0))) (f (xs 0)) (fun s => by rw [sectionSeries_one, zero_add]) 0 (fun _ => e)
  rw [poincareJet, h, sectionMatrix_mulVec, ← returnTimeJet, returnTimeJet_one,
    FormalMultilinearSeries.comp_coeff_one, pairSeries_apply, sectionSeries_one,
    PeriodMapJet.flowJet_one]
  simp only [secJet, FormalMultilinearSeries.zero_apply, _root_.zero_apply, zero_smul, add_zero]
  rw [monodromy, zero_add T, neg_div, neg_smul, sub_eq_add_neg]

end Orbit

end powerlib.Periodic.PoincareMapJet
