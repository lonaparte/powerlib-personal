import theorem.Periodic.PoincareMapJetRecursion

/-! # The Poincaré map and the return time at the fourth order in closed form

The recursion of `theorem/Periodic/PoincareMapJetRecursion.lean` at the order four, on the
diagonal. Over the eight compositions of `4` (`univ_composition_four`, `sum_composition_four`) and
with the section series of order three off the diagonal and of order four on it
(`sectionSeries_three_apply`, `sectionSeries_four_diag`), the coefficient of order four of the
time-shifted flow along jets `u_j` of the state and `t_j` of the time is, for every field
(`sectionCoeff_four`; `A = Df(p)`, `D₂ = D²f(p)`, `D₃ = D³f(p)`, `F_m` the Lie derivatives),

`W₄(u, t) = u₄ + t₄ f(p) + t₁ A u₃ + t₂ A u₂ + t₃ A u₁ + (t₁ t₃ + t₂²/2) A f(p)
+ (t₁/2) (D₂(u₁, u₂) + D₂(u₂, u₁)) + (t₂/2) D₂(u₁, u₁) + (t₁²/2) DF₂ u₂ + t₁ t₂ DF₂ u₁
+ (t₁² t₂/2) F₃ + (t₁/6) D₃(u₁, u₁, u₁) + (t₁²/4) D²F₂(u₁, u₁) + (t₁³/6) DF₃ u₁ + (t₁⁴/24) F₄`.

Along the orbit (`u_j = P_j(T)(e, …, e)`, `u₁ = M e`, `t_j = τ_j(e)` for `j ≤ 3`, `t₄ = 0`) this
is the quartic part `W₄(e)` (`quarticPart`, `jetRemainder_four`), and
`τ₄(e) = −(v ⬝ W₄(e))/(v ⬝ v)`, `Π₄(e) = W₄(e) + τ₄(e) v` (`returnTimeJet_four`,
`poincareJet_four`; `PoincareMapJetRecursion.returnTimeJet_diag`, `poincareJet_diag` at `N = 4`).
`u₄` is the fourth variation (`JetVariationHigher.flowJet_four`). In the derivatives of the field:
`F₂ = A f`, `DF₂ u = D₂(u, f) + A A u` (`PoincareMapJetClosedForm.lieDeriv_two_eq`,
`fderiv_lieDeriv_two`, `C²`), `F₃ = D₂(f, f) + A A f` (`lieDeriv_three_eq`, `C²`), and for `C³`
`D²F₂(u, w) = D₃(u, w, f) + D₂(w, A u) + D₂(u, A w) + A D₂(u, w)`,
`DF₃ u = D₃(u, f, f) + D₂(A u, f) + D₂(f, A u) + D₂(u, A f) + A D₂(u, f) + A A A u`,
`F₄ = DF₃ f` (`fderiv_fderiv_lieDeriv_two`, `fderiv_lieDeriv_three`, `lieDeriv_four_eq`).

Scope.
* As in `theorem/Periodic/PoincareMapJetRecursion.lean`: identities of the coefficients for
  every field (no smoothness), on the diagonal; the expressions of the Lie derivatives through
  the derivatives of `f` need `f` of class `C²` or `C³`; the expansion of order four itself
  (`PoincareMapJetRecursion.exists_poincareMap_jet_recursion` at `N = 4`) needs `C⁵`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 (the Taylor
coefficients of a Poincaré map); the recursion of `theorem/Periodic/PoincareMapJetRecursion.lean`;
`composition_card` (Mathlib, the `2³` compositions of `4`).

Results.
* `univ_composition_four`, `sum_composition_four` — the compositions of `4`.
* `sectionSeries_three_apply`, `sectionSeries_four_diag`, `sectionCoeff_four` — the coefficient
  `W₄` along given jets.
* `lieDeriv_three_eq`, `fderiv_fderiv_lieDeriv_two`, `fderiv_lieDeriv_three`, `lieDeriv_four_eq`
  — the Lie derivatives in the derivatives of the field.
* `quarticPart`, `jetRemainder_four`, **`returnTimeJet_four`**, **`poincareJet_four`**.

Corrections.
None: an extension (closed forms of the coefficients of `PoincareMapJet` at the order four).

Family and connection conclusions.
None: static evidence on autonomous ODEs (the Taylor coefficients of a Poincaré map).
-/

noncomputable section
namespace powerlib.Periodic.PoincareMapJetFourth

open Set Matrix Function Filter Topology
open scoped Nat
open FlowDerivative FlipOrbit PoincareSection ImplicitJet PoincareMapJet PoincareMapJetClosedForm
  PoincareMapJetRecursion

/-! ## The compositions of `4` -/

section Compositions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The eight compositions of `4`. -/
@[tmio T, powerlib_foundation] theorem univ_composition_four :
    (Finset.univ : Finset (Composition 4)) =
      {Composition.single 4 (by norm_num), ⟨[1, 3], by simp, by simp⟩, ⟨[3, 1], by simp, by simp⟩,
        ⟨[2, 2], by simp, by simp⟩, ⟨[1, 1, 2], by simp, by simp⟩, ⟨[1, 2, 1], by simp, by simp⟩,
        ⟨[2, 1, 1], by simp, by simp⟩, Composition.ones 4} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [composition_card]
  decide

/-- **A sum over the compositions of `4`**, block by block:
`∑_c q_{|c|}(y_{c₁}, …) = q₁(y₄) + q₂(y₁, y₃) + q₂(y₃, y₁) + q₂(y₂, y₂) + q₃(y₁, y₁, y₂) +
q₃(y₁, y₂, y₁) + q₃(y₂, y₁, y₁) + q₄(y₁, y₁, y₁, y₁)`. -/
@[tmio T, powerlib_foundation] theorem sum_composition_four (q : FormalMultilinearSeries ℝ E F)
    (y : ℕ → E) :
    ∑ c : Composition 4, q c.length (fun i => y (c.blocksFun i)) =
      q 1 (fun _ => y 4) + q 2 ![y 1, y 3] + q 2 ![y 3, y 1] + q 2 ![y 2, y 2] +
        q 3 ![y 1, y 1, y 2] + q 3 ![y 1, y 2, y 1] + q 3 ![y 2, y 1, y 1] +
          q 4 (fun _ => y 1) := by
  rw [univ_composition_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : q (Composition.single 4 (by norm_num)).length
      (fun i => y ((Composition.single 4 (by norm_num)).blocksFun i)) = q 1 (fun _ => y 4) :=
    q.congr rfl fun i _ hi => by interval_cases i; rfl
  have h2 : ∀ a b : ℕ, ∀ (h1 : [a, b].sum = 4) (h0 : ∀ {i}, i ∈ [a, b] → 0 < i),
      q (⟨[a, b], h0, h1⟩ : Composition 4).length
        (fun i => y ((⟨[a, b], h0, h1⟩ : Composition 4).blocksFun i)) = q 2 ![y a, y b] :=
    fun a b _ _ => q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  have h3 : ∀ a b c : ℕ, ∀ (h1 : [a, b, c].sum = 4) (h0 : ∀ {i}, i ∈ [a, b, c] → 0 < i),
      q (⟨[a, b, c], h0, h1⟩ : Composition 4).length
        (fun i => y ((⟨[a, b, c], h0, h1⟩ : Composition 4).blocksFun i)) =
          q 3 ![y a, y b, y c] :=
    fun a b c _ _ => q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  have h4 : q (Composition.ones 4).length (fun i => y ((Composition.ones 4).blocksFun i)) =
      q 4 (fun _ => y 1) :=
    q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  rw [h1, h2, h2, h2, h3, h3, h3, h4]
  · abel
  all_goals decide

end Compositions

/-! ## The section series of orders three and four -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The section series of order three off the diagonal**, for every field:
`h₃((u₀, s₀), (u₁, s₁), (u₂, s₂)) = (s₀/2) D²f(p)(u₁, u₂) + (s₀ s₁/2) DF₂(p) u₂ +
(s₀ s₁ s₂/6) F₃(p)` (`F₂ = Df f`, `F₃ = DF₂ f`, the Lie derivatives). -/
@[tmio T, powerlib_foundation] theorem sectionSeries_three_apply (f : E → E) (p : E)
    (y₀ y₁ y₂ : E × ℝ) :
    sectionSeries f p 3 ![y₀, y₁, y₂] =
      (y₀.2 / 2) • fderiv ℝ (fderiv ℝ f) p y₁.1 y₂.1 +
      (y₀.2 * y₁.2 / 2) • fderiv ℝ (lieDeriv f 2) p y₂.1 +
      (y₀.2 * y₁.2 * y₂.2 / 6) • lieDeriv f 3 p := by
  rw [sectionSeries_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [dite_eq_left (by norm_num), dite_eq_left (by norm_num), dite_eq_left (by norm_num),
    dite_eq_left (by norm_num)]
  dsimp only [Nat.reduceSub]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero (by norm_num) p, lieDeriv_one_eq]
  simp [iteratedFDeriv_two_apply, iteratedFDeriv_one_apply, Fin.prod_univ_succ]
  rw [show ((3 ! : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]
  module

/-- **The section series of order four on the diagonal**, for every field:
`h₄(y, y, y, y) = (s/6) D³f(p)(u, u, u) + (s²/4) D²F₂(p)(u, u) + (s³/6) DF₃(p) u + (s⁴/24) F₄(p)`
for `y = (u, s)`. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_four_diag (f : E → E) (p : E) (y : E × ℝ) :
    sectionSeries f p 4 (fun _ => y) =
      (y.2 / 6) • iteratedFDeriv ℝ 3 f p (fun _ => y.1) +
      (y.2 ^ 2 / 4) • fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p y.1 y.1 +
      (y.2 ^ 3 / 6) • fderiv ℝ (lieDeriv f 3) p y.1 +
      (y.2 ^ 4 / 24) • lieDeriv f 4 p := by
  rw [sectionSeries_diag]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  dsimp only [Nat.reduceSub]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero (by norm_num) p, lieDeriv_one_eq]
  simp only [_root_.zero_apply, smul_zero, zero_add, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
  rw [show ((3 ! : ℕ) : ℝ) = 6 by norm_num [Nat.factorial],
    show ((4 ! : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
  norm_num
  module

/-- **The coefficient of order four along given jets**, for every field:
`W₄(u, t) = u₄ + t₄ f(p) + t₁ Df(p) u₃ + t₂ Df(p) u₂ + t₃ Df(p) u₁ + (t₁ t₃ + t₂²/2) Df(p) f(p)
+ (t₁/2) (D²f(p)(u₁, u₂) + D²f(p)(u₂, u₁)) + (t₂/2) D²f(p)(u₁, u₁) + (t₁²/2) DF₂(p) u₂
+ t₁ t₂ DF₂(p) u₁ + (t₁² t₂/2) F₃(p) + (t₁/6) D³f(p)(u₁, u₁, u₁) + (t₁²/4) D²F₂(p)(u₁, u₁)
+ (t₁³/6) DF₃(p) u₁ + (t₁⁴/24) F₄(p)` (`sum_composition_four`). -/
@[tmio T, powerlib_foundation] theorem sectionCoeff_four (f : E → E) (p : E) (u : ℕ → E)
    (t : ℕ → ℝ) :
    sectionCoeff f p 4 u t =
      u 4 + t 4 • f p + t 1 • fderiv ℝ f p (u 3) + t 2 • fderiv ℝ f p (u 2) +
      t 3 • fderiv ℝ f p (u 1) + (t 1 * t 3 + t 2 ^ 2 / 2) • fderiv ℝ f p (f p) +
      (t 1 / 2) • (fderiv ℝ (fderiv ℝ f) p (u 1) (u 2) + fderiv ℝ (fderiv ℝ f) p (u 2) (u 1)) +
      (t 2 / 2) • fderiv ℝ (fderiv ℝ f) p (u 1) (u 1) +
      (t 1 ^ 2 / 2) • fderiv ℝ (lieDeriv f 2) p (u 2) +
      (t 1 * t 2) • fderiv ℝ (lieDeriv f 2) p (u 1) +
      (t 1 ^ 2 * t 2 / 2) • lieDeriv f 3 p +
      (t 1 / 6) • iteratedFDeriv ℝ 3 f p (fun _ => u 1) +
      (t 1 ^ 2 / 4) • fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p (u 1) (u 1) +
      (t 1 ^ 3 / 6) • fderiv ℝ (lieDeriv f 3) p (u 1) +
      (t 1 ^ 4 / 24) • lieDeriv f 4 p := by
  rw [sectionCoeff_eq_sum, sum_composition_four (sectionSeries f p) (fun i => (u i, t i)),
    sectionSeries_one, sectionSeries_two_apply, sectionSeries_two_apply, sectionSeries_two_apply,
    sectionSeries_three_apply, sectionSeries_three_apply, sectionSeries_three_apply,
    sectionSeries_four_diag]
  simp only
  module

end Series

/-! ## The Lie derivatives of orders three and four in the derivatives of the field -/

section Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a family of linear maps applied to a fixed vector. -/
@[tmio T, powerlib_foundation] private theorem fderiv_apply_const {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → E →L[ℝ] F} {p : E}
    (hG : DifferentiableAt ℝ G p) (u w : E) :
    fderiv ℝ G p u w = fderiv ℝ (fun y => G y w) p u := by
  rw [fderiv_clm_apply hG (differentiableAt_const w)]
  simp

/-- `F₃(p) = D²f(p)(f(p), f(p)) + Df(p) Df(p) f(p)` for `f` of class `C²`. -/
@[tmio T, powerlib_foundation] theorem lieDeriv_three_eq {f : E → E} (hf : ContDiff ℝ 2 f)
    (p : E) :
    lieDeriv f 3 p = fderiv ℝ (fderiv ℝ f) p (f p) (f p) + fderiv ℝ f p (fderiv ℝ f p (f p)) :=
  fderiv_lieDeriv_two hf p (f p)

/-- `D²F₂(p)(u, w) = D³f(p)(u, w, f(p)) + D²f(p)(w, Df(p) u) + D²f(p)(u, Df(p) w)
+ Df(p) D²f(p)(u, w)` for `f` of class `C³`. -/
@[tmio T, powerlib_foundation] theorem fderiv_fderiv_lieDeriv_two {f : E → E}
    (hf : ContDiff ℝ 3 f) (p u w : E) :
    fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p u w (f p) + fderiv ℝ (fderiv ℝ f) p w (fderiv ℝ f p u) +
      fderiv ℝ (fderiv ℝ f) p u (fderiv ℝ f p w) + fderiv ℝ f p (fderiv ℝ (fderiv ℝ f) p u w) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hA : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hAd : Differentiable ℝ (fderiv ℝ f) := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hGd : Differentiable ℝ (fderiv ℝ (lieDeriv f 2)) :=
    (((contDiff_lieDeriv (N := 2) hf 2 (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiable (by norm_num))
  rw [fderiv_apply_const (hGd p)]
  have hfun : (fun y => fderiv ℝ (lieDeriv f 2) y w) =
      fun y => fderiv ℝ (fderiv ℝ f) y w (f y) + fderiv ℝ f y (fderiv ℝ f y w) :=
    funext fun y => fderiv_lieDeriv_two hf2 y w
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ f) y w) p :=
    (hBd p).clm_apply (differentiableAt_const w)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) p :=
    (hAd p).clm_apply (differentiableAt_const w)
  rw [hfun, fderiv_fun_add (h1.clm_apply (hfd p)) ((hAd p).clm_apply h2), _root_.add_apply,
    fderiv_clm_apply h1 (hfd p), fderiv_clm_apply (hAd p) h2]
  simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  have k1 : fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y w) p u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p u w := (fderiv_apply_const (hBd p) u w).symm
  have k2 : fderiv ℝ (fun y => fderiv ℝ f y w) p u = fderiv ℝ (fderiv ℝ f) p u w :=
    (fderiv_apply_const (hAd p) u w).symm
  rw [k1, k2]
  abel

/-- `DF₃(p) u = D³f(p)(u, f, f) + D²f(p)(Df u, f) + D²f(p)(f, Df u) + D²f(p)(u, Df f)
+ Df D²f(p)(u, f) + Df Df Df u` (`f = f(p)`, `Df = Df(p)`) for `f` of class `C³`. -/
@[tmio T, powerlib_foundation] theorem fderiv_lieDeriv_three {f : E → E} (hf : ContDiff ℝ 3 f)
    (p u : E) :
    fderiv ℝ (lieDeriv f 3) p u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p u (f p) (f p) +
      fderiv ℝ (fderiv ℝ f) p (fderiv ℝ f p u) (f p) +
      fderiv ℝ (fderiv ℝ f) p (f p) (fderiv ℝ f p u) +
      fderiv ℝ (fderiv ℝ f) p u (fderiv ℝ f p (f p)) +
      fderiv ℝ f p (fderiv ℝ (fderiv ℝ f) p u (f p)) +
      fderiv ℝ f p (fderiv ℝ f p (fderiv ℝ f p u)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hA : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hAd : Differentiable ℝ (fderiv ℝ f) := hA.differentiable (by norm_num)
  have hBd : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : lieDeriv f 3 =
      fun y => fderiv ℝ (fderiv ℝ f) y (f y) (f y) + fderiv ℝ f y (fderiv ℝ f y (f y)) :=
    funext (lieDeriv_three_eq hf2)
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ f) y (f y)) p :=
    (hBd p).clm_apply (hfd p)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (f y)) p := (hAd p).clm_apply (hfd p)
  rw [hfun, fderiv_fun_add (h1.clm_apply (hfd p)) ((hAd p).clm_apply h2), _root_.add_apply,
    fderiv_clm_apply h1 (hfd p), fderiv_clm_apply (hAd p) h2, fderiv_clm_apply (hBd p) (hfd p),
    fderiv_clm_apply (hAd p) (hfd p)]
  simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_add]
  abel

/-- `F₄(p) = D³f(p)(f, f, f) + D²f(p)(Df f, f) + 2 D²f(p)(f, Df f) + Df D²f(p)(f, f) + Df Df Df f`
(`f = f(p)`, `Df = Df(p)`; written with both placements of `Df f`) for `f` of class `C³`. -/
@[tmio T, powerlib_foundation] theorem lieDeriv_four_eq {f : E → E} (hf : ContDiff ℝ 3 f)
    (p : E) :
    lieDeriv f 4 p =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p (f p) (f p) (f p) +
      fderiv ℝ (fderiv ℝ f) p (fderiv ℝ f p (f p)) (f p) +
      fderiv ℝ (fderiv ℝ f) p (f p) (fderiv ℝ f p (f p)) +
      fderiv ℝ (fderiv ℝ f) p (f p) (fderiv ℝ f p (f p)) +
      fderiv ℝ f p (fderiv ℝ (fderiv ℝ f) p (f p) (f p)) +
      fderiv ℝ f p (fderiv ℝ f p (fderiv ℝ f p (f p))) :=
  fderiv_lieDeriv_three hf p (f p)

end Lie

/-! ## The coefficients of order four of the Poincaré map -/

section Orbit

variable {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ)

/-- **The quartic part before the projection, on the diagonal.** With `p = x_*(0)`, `v = f(p)`,
`u₁ = M e`, `u_j = P_j(T)(e, …, e)` (`flowDiag`), `τ_j = τ_j(e, …, e)` (`returnTimeJet`),
`A₀ = Df(p)`, `D₂ = D²f(p)`, `D₃ = D³f(p)` and the Lie derivatives `F₂ = Df f`, `F₃`, `F₄` with
their derivatives at `p`: `W₄(e) = u₄ + τ₁ A₀ u₃ + τ₂ A₀ u₂ + τ₃ A₀ u₁ + (τ₁ τ₃ + τ₂²/2) A₀ v
+ (τ₁/2) (D₂(u₁, u₂) + D₂(u₂, u₁)) + (τ₂/2) D₂(u₁, u₁) + (τ₁²/2) DF₂ u₂ + τ₁ τ₂ DF₂ u₁
+ (τ₁² τ₂/2) F₃ + (τ₁/6) D₃(u₁, u₁, u₁) + (τ₁²/4) D²F₂(u₁, u₁) + (τ₁³/6) DF₃ u₁ + (τ₁⁴/24) F₄`. -/
def quarticPart (e : Fin n → ℝ) : Fin n → ℝ :=
  flowDiag f xs T e 4 +
    returnTimeJet f xs T 1 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 3) +
    returnTimeJet f xs T 2 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 2) +
    returnTimeJet f xs T 3 (fun _ => e) •
      fderiv ℝ f (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 3 (fun _ => e) +
      returnTimeJet f xs T 2 (fun _ => e) ^ 2 / 2) • fderiv ℝ f (xs 0) (f (xs 0)) +
    (returnTimeJet f xs T 1 (fun _ => e) / 2) •
      (fderiv ℝ (fderiv ℝ f) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e)
          (flowDiag f xs T e 2) +
        fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 2)
          (monodromy (variationalMatrix f xs) T 0 *ᵥ e)) +
    (returnTimeJet f xs T 2 (fun _ => e) / 2) •
      fderiv ℝ (fderiv ℝ f) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e)
        (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 2) •
      fderiv ℝ (lieDeriv f 2) (xs 0) (flowDiag f xs T e 2) +
    (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 2 (fun _ => e)) •
      fderiv ℝ (lieDeriv f 2) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 2 * returnTimeJet f xs T 2 (fun _ => e) / 2) •
      lieDeriv f 3 (xs 0) +
    (returnTimeJet f xs T 1 (fun _ => e) / 6) •
      iteratedFDeriv ℝ 3 f (xs 0) (fun _ => monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 4) •
      fderiv ℝ (fderiv ℝ (lieDeriv f 2)) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e)
        (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 3 / 6) •
      fderiv ℝ (lieDeriv f 3) (xs 0) (monodromy (variationalMatrix f xs) T 0 *ᵥ e) +
    (returnTimeJet f xs T 1 (fun _ => e) ^ 4 / 24) • lieDeriv f 4 (xs 0)

/-- The remainder of order four is the quartic part (`PoincareMapJetRecursion.jetRemainder`,
`sectionCoeff_four` with `τ₄` dropped). -/
@[tmio T, powerlib_foundation] theorem jetRemainder_four (e : Fin n → ℝ) :
    jetRemainder f xs T 4 e = quarticPart f xs T e := by
  rw [jetRemainder, sectionCoeff_four, flowDiag_one, update_self, zero_smul, add_zero,
    update_of_ne (by norm_num : (1 : ℕ) ≠ 4), update_of_ne (by norm_num : (2 : ℕ) ≠ 4),
    update_of_ne (by norm_num : (3 : ℕ) ≠ 4), quarticPart]

/-- **The fourth coefficient of the return time on the diagonal**:
`τ₄(e) = −(v ⬝ W₄(e))/(v ⬝ v)` (`PoincareMapJetRecursion.returnTimeJet_diag` at `N = 4`). -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_four (e : Fin n → ℝ) :
    returnTimeJet f xs T 4 (fun _ => e) =
      -(f (xs 0) ⬝ᵥ quarticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0)) := by
  rw [returnTimeJet_diag f xs T (by norm_num), jetRemainder_four]

/-- **The fourth coefficient of the Poincaré map on the diagonal**: `Π₄(e) = W₄(e) + τ₄(e) v`
(`PoincareMapJetRecursion.poincareJet_diag` at `N = 4`). -/
@[tmio T, powerlib_foundation] theorem poincareJet_four (e : Fin n → ℝ) :
    poincareJet f xs T 4 (fun _ => e) = quarticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quarticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0) := by
  rw [poincareJet_diag f xs T (by norm_num), jetRemainder_four, returnTimeJet_four, neg_div,
    neg_smul, sub_eq_add_neg]

end Orbit

end powerlib.Periodic.PoincareMapJetFourth
