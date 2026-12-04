import theorem.Periodic.PoincareMapJet

/-! # The Poincaré map and the return time to third order in closed form

The recursion of `theorem/Periodic/PoincareMapJet.lean` at the orders two and three. With
`p = x_*(0)`, `v = f(p)`, `M` the monodromy, `A₀ = Df(p)`, `D₂ = D²f(p)`, the flow jets
`P₂ = P₂(T)`, `P₃ = P₃(T)` (`PeriodMapJet.flowJet`, the second and third variations of
`theorem/Periodic/JetVariation.lean`) and `τ₁(e) = −(v ⬝ M e)/(v ⬝ v)`
(`PoincareMapJet.returnTimeJet_one`):

* `W₂(a, b) = P₂(a, b) + τ₁(a) A₀ M b + (τ₁(a) τ₁(b)/2) A₀ v` (`quadPart`),
  `τ₂(a, b) = −(v ⬝ W₂(a, b))/(v ⬝ v)` and `Π₂(a, b) = W₂(a, b) + τ₂(a, b) v`
  (`returnTimeJet_two`, `poincareJet_two`);
* on the diagonal, with `u₁ = M e`, `u₂ = P₂(e, e)`, `u₃ = P₃(e, e, e)`, `τ₁ = τ₁(e)`,
  `τ₂ = τ₂(e, e)`: `W₃(e) = u₃ + τ₁ A₀ u₂ + τ₂ A₀ u₁ + τ₁ τ₂ A₀ v + (τ₁/2) D₂(u₁, u₁)
  + (τ₁²/2) (D₂(u₁, v) + A₀² u₁) + (τ₁³/6) (D₂(v, v) + A₀² v)` (`cubicPart`),
  `τ₃(e) = −(v ⬝ W₃(e))/(v ⬝ v)` and `Π₃(e) = W₃(e) + τ₃(e) v` (`returnTimeJet_three`,
  `poincareJet_three`).

The terms with `τ` come from the time shift along the solution: `ẋ = f`, `ẍ = Df f`,
`x⃛ = D²f(f, f) + Df Df f` (`F₂ = Df f`, `DF₂ u = D²f(u, f) + Df Df u`, `F₃ = DF₂ f`); the
projection `Π_j = W_j + τ_j v` keeps the map on the section. The compositions of `2` and `3` are
enumerated (`univ_composition_two`, `univ_composition_three`).

Scope.
* As in `theorem/Periodic/PoincareMapJet.lean`; these are identities of the coefficients (no
  analysis): those of order two hold for every field (Mathlib `fderiv`), those of order three need
  `f` of class `C²` (the derivative of `F₂ = Df f`).
* `Π₂`, `τ₂` on every pair (the flip coefficient reads `Π₂(vm, k) + Π₂(k, vm)`), `Π₃`, `τ₃` on the
  diagonal (what the reductions read); every order on the diagonal is
  `theorem/Periodic/PoincareMapJetRecursion.lean`, the orders four and five written out
  `theorem/Periodic/PoincareMapJetFourth.lean`, `theorem/Periodic/PoincareMapJetFifth.lean`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (the Taylor
coefficients of a Poincaré map); the open item of `theorem/Periodic/AndronovWittCritical.lean`
(Scope: the second and third derivatives of the implicit return time).

Results.
* `iteratedFDeriv_id_eq_zero`, `lieDeriv_one_eq`, `lieDeriv_two_eq`, `fderiv_lieDeriv_two`,
  `sectionSeries_two_apply`, `sectionSeries_three_diag` — the section series at the orders two
  and three.
* `comp12`, `comp21`, `univ_composition_two`, `univ_composition_three`.
* `quadPart`, `cubicPart`, `pairSeries_one`, `comp_two`, **`returnTimeJet_two`**,
  **`poincareJet_two`**, `comp_three`, **`returnTimeJet_three`**, **`poincareJet_three`**.

Corrections.
None: an extension (closed forms of the coefficients of `PoincareMapJet`).

Family and connection conclusions.
None: static evidence on autonomous ODEs (the Taylor coefficients of a Poincaré map).
-/

noncomputable section
namespace powerlib.Periodic.PoincareMapJetClosedForm

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator Nat
open FlowDerivative FlipOrbit PoincareSection ImplicitJet PoincareMapJet

/-! ## The section series at the orders two and three -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity has no derivatives of order `≥ 2`. -/
@[tmio T, powerlib_foundation] theorem iteratedFDeriv_id_eq_zero {k : ℕ} (hk : 2 ≤ k) (p : E) :
    iteratedFDeriv ℝ k (id : E → E) p = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  ext m
  rw [iteratedFDeriv_succ_apply_right]
  have h : (fun y : E => fderiv ℝ (id : E → E) y) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun y => fderiv_id
  rw [h, iteratedFDeriv_succ_const]
  rfl

@[tmio T, powerlib_foundation] theorem lieDeriv_one_eq (f : E → E) : lieDeriv f 1 = f :=
  funext (lieDeriv_one f)

/-- `F₂(y) = Df(y) f(y)`. -/
@[tmio T, powerlib_foundation] theorem lieDeriv_two_eq (f : E → E) :
    lieDeriv f 2 = fun y => fderiv ℝ f y (f y) := by
  funext y
  show fderiv ℝ (lieDeriv f 1) y (f y) = _
  rw [lieDeriv_one_eq]

/-- `DF₂(p) u = D²f(p)(u, f(p)) + Df(p) Df(p) u` for `f` of class `C²`. -/
@[tmio T, powerlib_foundation] theorem fderiv_lieDeriv_two {f : E → E} (hf : ContDiff ℝ 2 f)
    (p u : E) : fderiv ℝ (lieDeriv f 2) p u =
      fderiv ℝ (fderiv ℝ f) p u (f p) + fderiv ℝ f p (fderiv ℝ f p u) := by
  rw [lieDeriv_two_eq, fderiv_clm_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p)
    ((hf.differentiable (by norm_num)) p)]
  simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

/-- **The second-order term of the section series**, off the diagonal:
`h₂((u₀, s₀), (u₁, s₁)) = s₀ Df(p) u₁ + (s₀ s₁/2) Df(p) f(p)`. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_two_apply (f : E → E) (p : E)
    (y₀ y₁ : E × ℝ) :
    sectionSeries f p 2 ![y₀, y₁] =
      y₀.2 • fderiv ℝ f p y₁.1 + (y₀.2 * y₁.2 / 2) • fderiv ℝ f p (f p) := by
  simp only [sectionSeries, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [dite_eq_left (by norm_num), dite_eq_left (by norm_num), dite_eq_left (by norm_num)]
  dsimp only [Nat.reduceSub]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousMultilinearMap.domDomCongr_apply,
    pairTerm_apply]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero le_rfl p, lieDeriv_one_eq]
  simp only [_root_.zero_apply, smul_zero, zero_add, Finset.univ_eq_empty, Finset.prod_empty,
    iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply, Fin.prod_univ_two, Finset.univ_unique,
    Finset.prod_singleton, finCongr_apply]
  rw [show lieDeriv f 2 p = fderiv ℝ f p (f p) by rw [lieDeriv_two_eq]]
  have e0 : Fin.cast (by norm_num : 1 + (2 - 1) = 2) (Fin.castAdd 1 (default : Fin 1)) = 0 := rfl
  have e1 : Fin.cast (by norm_num : 1 + (2 - 1) = 2) (Fin.natAdd 1 (0 : Fin 1)) = 1 := rfl
  have e2 : Fin.cast (by norm_num : 2 + (2 - 2) = 2) (Fin.castAdd 0 (0 : Fin 2)) = 0 := rfl
  have e3 : Fin.cast (by norm_num : 2 + (2 - 2) = 2) (Fin.castAdd 0 (1 : Fin 2)) = 1 := rfl
  simp only [e0, e1, e2, e3, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  norm_num
  congr 1
  ring

/-- **The third-order term of the section series on the diagonal**, for `f` of class `C²`:
`h₃(y, y, y) = (s/2) D²f(p)(u, u) + (s²/2) (D²f(p)(u, f(p)) + Df(p)² u) +
(s³/6) (D²f(p)(f(p), f(p)) + Df(p)² f(p))` for `y = (u, s)`. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_three_diag {f : E → E}
    (hf : ContDiff ℝ 2 f) (p : E) (y : E × ℝ) :
    sectionSeries f p 3 (fun _ => y) =
      (y.2 / 2) • fderiv ℝ (fderiv ℝ f) p y.1 y.1 +
      (y.2 ^ 2 / 2) • (fderiv ℝ (fderiv ℝ f) p y.1 (f p) + fderiv ℝ f p (fderiv ℝ f p y.1)) +
      (y.2 ^ 3 / 6) • (fderiv ℝ (fderiv ℝ f) p (f p) (f p) +
        fderiv ℝ f p (fderiv ℝ f p (f p))) := by
  rw [sectionSeries_diag]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  dsimp only [Nat.reduceSub]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero (by norm_num) p, lieDeriv_one_eq]
  have h3 : lieDeriv f 3 p = fderiv ℝ (lieDeriv f 2) p (f p) := rfl
  simp only [_root_.zero_apply, smul_zero, zero_add, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply, h3, fderiv_lieDeriv_two hf]
  norm_num
  module

end Series

/-! ## The compositions of `2` and `3` -/

/-- The composition `3 = 1 + 2`. -/
def comp12 : Composition 3 := ⟨[1, 2], by simp, by simp⟩

/-- The composition `3 = 2 + 1`. -/
def comp21 : Composition 3 := ⟨[2, 1], by simp, by simp⟩

@[tmio T, powerlib_foundation] theorem univ_composition_two :
    (Finset.univ : Finset (Composition 2)) =
      {Composition.single 2 (by norm_num), Composition.ones 2} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [composition_card]
  decide

@[tmio T, powerlib_foundation] theorem univ_composition_three :
    (Finset.univ : Finset (Composition 3)) =
      {Composition.single 3 (by norm_num), comp12, comp21, Composition.ones 3} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [composition_card]
  decide

/-! ## The coefficients of orders two and three -/

section Orbit

variable {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ)

/-- **The quadratic part before the projection.** With `p = x_*(0)`, `v = f(p)`, `M` the
monodromy, `P₂ = P₂(T)` the second flow jet (`PeriodMapJet.flowJet`) and `τ₁` the first
coefficient of the return time (`PoincareMapJet.returnTimeJet_one`):
`W₂(a, b) = P₂(a, b) + τ₁(a) Df(p) M b + (τ₁(a) τ₁(b)/2) Df(p) v`. -/
def quadPart (a b : Fin n → ℝ) : Fin n → ℝ :=
  PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T 2
      ![a, b] +
    returnTimeJet f xs T 1 (fun _ => a) •
      fderiv ℝ f (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ b) +
    (returnTimeJet f xs T 1 (fun _ => a) * returnTimeJet f xs T 1 (fun _ => b) / 2) •
      fderiv ℝ f (xs 0) (f (xs 0))

/-- **The cubic part before the projection, on the diagonal.** With `u₁ = M e`,
`u₂ = P₂(T)(e, e)`, `u₃ = P₃(T)(e, e, e)`, `τ₁ = τ₁(e)`, `τ₂ = τ₂(e, e)`, `A₀ = Df(p)` and
`D₂ = D²f(p)`: `W₃(e) = u₃ + τ₁ A₀ u₂ + τ₂ A₀ u₁ + τ₁ τ₂ A₀ v + (τ₁/2) D₂(u₁, u₁) +
(τ₁²/2) (D₂(u₁, v) + A₀² u₁) + (τ₁³/6) (D₂(v, v) + A₀² v)`. -/
def cubicPart (e : Fin n → ℝ) : Fin n → ℝ :=
  PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T 3
      (fun _ => e) +
    returnTimeJet f xs T 1 (fun _ => e) • fderiv ℝ f (xs 0)
      (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0
        T 2 (fun _ => e)) +
    returnTimeJet f xs T 2 (fun _ => e) •
      fderiv ℝ f (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 2 (fun _ => e)) •
      fderiv ℝ f (xs 0) (f (xs 0)) +
    (returnTimeJet f xs T 1 (fun _ => e) / 2) • fderiv ℝ (fderiv ℝ f) (xs 0)
      (monodromy (variationalMatrix f xs) T 0 *ᵥ e) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 2) •
      (fderiv ℝ (fderiv ℝ f) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) (f (xs 0)) +
        fderiv ℝ f (xs 0) (fderiv ℝ f (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e))) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 3 / 6) •
      (fderiv ℝ (fderiv ℝ f) (xs 0) (f (xs 0)) (f (xs 0)) +
        fderiv ℝ f (xs 0) (fderiv ℝ f (xs 0) (f (xs 0))))

/-- The truncation `(P(T), τ₁, 0, …)` at the order one: `(M e, τ₁(e))`. -/
@[tmio T, powerlib_foundation] theorem pairSeries_one (k : ℕ) (hk : 1 ≤ k) (e : Fin n → ℝ) :
    pairSeries (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
      (secJet (sectionSeries f (xs 0)) (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T) (dotCLM (f (xs 0))) (f (xs 0)) k) 1
        (fun _ => e) =
      (monodromy (variationalMatrix f xs) T 0 *ᵥ e, returnTimeJet f xs T 1 (fun _ => e)) := by
  rw [pairSeries_apply, PeriodMapJet.flowJet_one, secJet_of_le _ _ _ _ hk, monodromy, zero_add T]
  rfl

/-- **The composite coefficient of order two**: `W₂`. -/
@[tmio T, powerlib_foundation] theorem comp_two (a b : Fin n → ℝ) :
    (sectionSeries f (xs 0)).comp (pairSeries (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
      (secJet (sectionSeries f (xs 0)) (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T) (dotCLM (f (xs 0))) (f (xs 0)) 1)) 2
        ![a, b] = quadPart f xs T a b := by
  set U := PeriodMapJet.flowJet (variationalMatrix f xs)
    (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T with hU
  set S := secJet (sectionSeries f (xs 0)) U (dotCLM (f (xs 0))) (f (xs 0)) 1 with hS
  have hones : (sectionSeries f (xs 0)).compAlongComposition (pairSeries U S)
      (Composition.ones 2) ![a, b] =
      sectionSeries f (xs 0) 2 ![pairSeries U S 1 (fun _ => a), pairSeries U S 1 (fun _ => b)] := by
    rw [FormalMultilinearSeries.compAlongComposition_apply,
      FormalMultilinearSeries.applyComposition_ones]
    refine (sectionSeries f (xs 0)).congr (Composition.ones_length 2) fun i hi1 hi2 => ?_
    have hi : i < 2 := hi2
    interval_cases i <;> rfl
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply]
  rw [univ_composition_two, Finset.sum_insert (by decide), Finset.sum_singleton,
    compAlongComposition_single, hones, pairSeries_apply, sectionSeries_one, hS, hU,
    secJet_of_lt _ _ _ _ (by norm_num : 1 < 2), _root_.zero_apply, zero_smul, add_zero,
    pairSeries_one f xs T 1 le_rfl, pairSeries_one f xs T 1 le_rfl, sectionSeries_two_apply,
    quadPart]
  abel

/-- **The second coefficient of the return time**: `τ₂(a, b) = −(v ⬝ W₂(a, b))/(v ⬝ v)`. -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_two (a b : Fin n → ℝ) :
    returnTimeJet f xs T 2 ![a, b] =
      -(f (xs 0) ⬝ᵥ quadPart f xs T a b) / (f (xs 0) ⬝ᵥ f (xs 0)) := by
  rw [returnTimeJet, returnJet_succ, _root_.smul_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, comp_two,
    dotCLM_apply, dotCLM_apply, smul_eq_mul]
  ring

/-- **The second coefficient of the Poincaré map**: `Π₂(a, b) = W₂(a, b) + τ₂(a, b) v`, the
projection of `W₂(a, b)` along `v` onto `v^⊥`. -/
@[tmio T, powerlib_foundation] theorem poincareJet_two (a b : Fin n → ℝ) :
    poincareJet f xs T 2 ![a, b] = quadPart f xs T a b -
      ((f (xs 0) ⬝ᵥ quadPart f xs T a b) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0) := by
  have h := crossJet_succ (sectionSeries f (xs 0))
    (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
    (dotCLM (f (xs 0))) (f (xs 0)) (fun s => by rw [sectionSeries_one, zero_add]) 1 ![a, b]
  rw [poincareJet, h, comp_two, ← returnTimeJet, returnTimeJet_two, neg_div, neg_smul,
    sub_eq_add_neg]

/-- **The composite coefficient of order three on the diagonal**: `W₃` (for `f` of class `C²`;
the compositions `3`, `1 + 2`, `2 + 1`, `1 + 1 + 1`). -/
@[tmio T, powerlib_foundation] theorem comp_three {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) (xs : ℝ → Fin n → ℝ) (T : ℝ) (e : Fin n → ℝ) :
    (sectionSeries f (xs 0)).comp (pairSeries (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
      (secJet (sectionSeries f (xs 0)) (PeriodMapJet.flowJet (variationalMatrix f xs)
        (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T) (dotCLM (f (xs 0))) (f (xs 0)) 2)) 3
        (fun _ => e) = cubicPart f xs T e := by
  set U := PeriodMapJet.flowJet (variationalMatrix f xs)
    (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T with hU
  set S := secJet (sectionSeries f (xs 0)) U (dotCLM (f (xs 0))) (f (xs 0)) 2 with hS
  set h := sectionSeries f (xs 0) with hh
  have hones : h.compAlongComposition (pairSeries U S) (Composition.ones 3) (fun _ => e) =
      h 3 (fun _ => pairSeries U S 1 (fun _ => e)) := by
    rw [FormalMultilinearSeries.compAlongComposition_apply,
      FormalMultilinearSeries.applyComposition_ones]
    exact h.congr (Composition.ones_length 3) fun i _ _ => rfl
  have h12 : h.compAlongComposition (pairSeries U S) comp12 (fun _ => e) =
      h 2 ![pairSeries U S 1 (fun _ => e), pairSeries U S 2 (fun _ => e)] := by
    rw [FormalMultilinearSeries.compAlongComposition_apply]
    refine h.congr rfl fun i hi1 hi2 => ?_
    have hi : i < 2 := hi2
    interval_cases i <;> rfl
  have h21 : h.compAlongComposition (pairSeries U S) comp21 (fun _ => e) =
      h 2 ![pairSeries U S 2 (fun _ => e), pairSeries U S 1 (fun _ => e)] := by
    rw [FormalMultilinearSeries.compAlongComposition_apply]
    refine h.congr rfl fun i hi1 hi2 => ?_
    have hi : i < 2 := hi2
    interval_cases i <;> rfl
  have hp2 : pairSeries U S 2 (fun _ => e) =
      (U 2 (fun _ => e), returnTimeJet f xs T 2 (fun _ => e)) := by
    rw [pairSeries_apply, hS, secJet_of_le _ _ _ _ le_rfl]
    rfl
  simp only [FormalMultilinearSeries.comp, _root_.sum_apply]
  rw [univ_composition_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, compAlongComposition_single, hones, h12,
    h21, hp2, pairSeries_apply, hh, sectionSeries_one, hS, hU,
    secJet_of_lt _ _ _ _ (by norm_num : 2 < 3), _root_.zero_apply, zero_smul, add_zero,
    pairSeries_one f xs T 2 (by norm_num), sectionSeries_two_apply, sectionSeries_two_apply,
    sectionSeries_three_diag hf, cubicPart]
  simp only
  module

/-- **The third coefficient of the return time on the diagonal**:
`τ₃(e) = −(v ⬝ W₃(e))/(v ⬝ v)` (`f` of class `C²`). -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_three {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) (xs : ℝ → Fin n → ℝ) (T : ℝ) (e : Fin n → ℝ) :
    returnTimeJet f xs T 3 (fun _ => e) =
      -(f (xs 0) ⬝ᵥ cubicPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0)) := by
  rw [returnTimeJet, returnJet_succ, _root_.smul_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, comp_three hf,
    dotCLM_apply, dotCLM_apply, smul_eq_mul]
  ring

/-- **The third coefficient of the Poincaré map on the diagonal**: `Π₃(e) = W₃(e) + τ₃(e) v`
(`f` of class `C²`). -/
@[tmio T, powerlib_foundation] theorem poincareJet_three {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContDiff ℝ 2 f) (xs : ℝ → Fin n → ℝ) (T : ℝ) (e : Fin n → ℝ) :
    poincareJet f xs T 3 (fun _ => e) = cubicPart f xs T e -
      ((f (xs 0) ⬝ᵥ cubicPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0) := by
  have h := crossJet_succ (sectionSeries f (xs 0))
    (PeriodMapJet.flowJet (variationalMatrix f xs) (PeriodMapJet.taylorSeries (fun _ => f) xs) 0 T)
    (dotCLM (f (xs 0))) (f (xs 0)) (fun s => by rw [sectionSeries_one, zero_add]) 2 (fun _ => e)
  rw [poincareJet, h, comp_three hf, ← returnTimeJet, returnTimeJet_three hf, neg_div, neg_smul,
    sub_eq_add_neg]

end Orbit

end powerlib.Periodic.PoincareMapJetClosedForm
