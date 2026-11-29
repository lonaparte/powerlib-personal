import theorem.Periodic.PoincareMapJetFourth

/-! # The Poincaré map and the return time at the fifth order in closed form

The recursion of `theorem/Periodic/PoincareMapJetRecursion.lean` at the order five, on the
diagonal: the order the degenerate flip of `theorem/Periodic/AndronovWittDegenerateField.lean`
reads (`Π₂, …, Π₅`). Over the sixteen compositions of `5` (`univ_composition_five`,
`sum_composition_five`) and with the section series of order four off the diagonal and of order
five on it (`sectionSeries_four_apply`, `sectionSeries_five_diag`), the coefficient of order five
of the time-shifted flow along jets `u_j`, `t_j` is, for every field (`sectionCoeff_five`; all
derivatives at `p`, `A = Df(p)`, `D_k = D^kf(p)`, `F_m` the Lie derivatives),

`W₅(u, t) = u₅ + t₅ f + t₁ A u₄ + t₂ A u₃ + t₃ A u₂ + t₄ A u₁ + (t₁ t₄ + t₂ t₃) A f
+ (t₁/2) (D₂(u₁, u₃) + D₂(u₃, u₁) + D₂(u₂, u₂)) + (t₂/2) (D₂(u₁, u₂) + D₂(u₂, u₁))
+ (t₃/2) D₂(u₁, u₁) + (t₁²/2) DF₂ u₃ + t₁ t₂ DF₂ u₂ + (t₁ t₃ + t₂²/2) DF₂ u₁
+ (t₁² t₃/2 + t₁ t₂²/2) F₃ + (t₁/6) (D₃(u₁, u₁, u₂) + D₃(u₁, u₂, u₁) + D₃(u₂, u₁, u₁))
+ (t₂/6) D₃(u₁, u₁, u₁) + (t₁²/4) (D²F₂(u₁, u₂) + D²F₂(u₂, u₁)) + (t₁ t₂/2) D²F₂(u₁, u₁)
+ (t₁³/6) DF₃ u₂ + (t₁² t₂/2) DF₃ u₁ + (t₁³ t₂/6) F₄ + (t₁/24) D₄(u₁⁴) + (t₁²/12) D³F₂(u₁³)
+ (t₁³/12) D²F₃(u₁, u₁) + (t₁⁴/24) DF₄ u₁ + (t₁⁵/120) F₅`.

Along the orbit (`u_j = P_j(T)(e, …, e)`, `t_j = τ_j(e)` for `j ≤ 4`, `t₅ = 0`) this is the
quintic part `W₅(e)` (`quinticPart`, `jetRemainder_five`), and `τ₅(e) = −(v ⬝ W₅(e))/(v ⬝ v)`,
`Π₅(e) = W₅(e) + τ₅(e) v` (`returnTimeJet_five`, `poincareJet_five`). `u₅` is the fifth variation
(`JetVariationHigher.flowJet_five`). With `theorem/Periodic/PoincareMapJetClosedForm.lean` and
`theorem/Periodic/PoincareMapJetFourth.lean`, every coefficient `Π₂, …, Π₅` that the degenerate
flip reads is in closed form; `theorem/Periodic/DegenerateFlipClosedForm.lean` states the verdict
with them.

Scope.
* As in `theorem/Periodic/PoincareMapJetRecursion.lean`: identities of the coefficients for
  every field (no smoothness), on the diagonal; the Lie derivatives `F_m` and their derivatives
  are left as such (their expressions in `f` up to `F₄`:
  `theorem/Periodic/PoincareMapJetFourth.lean`); the expansion of order five needs `C⁶`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4 and §9.5 (the Taylor
coefficients of a Poincaré map; the degenerate flip); the recursion of
`theorem/Periodic/PoincareMapJetRecursion.lean`; `composition_card` (Mathlib, the `2⁴`
compositions of `5`).

Results.
* `univ_composition_five`, `sum_composition_five` — the compositions of `5`.
* `sectionSeries_four_apply`, `sectionSeries_five_diag`, `sectionCoeff_five` — the coefficient
  `W₅` along given jets.
* `quinticPart`, `jetRemainder_five`, **`returnTimeJet_five`**, **`poincareJet_five`**.

Corrections.
None: an extension (closed forms of the coefficients of `PoincareMapJet` at the order five).

Family and connection conclusions.
None: static evidence on autonomous ODEs (the Taylor coefficients of a Poincaré map).
-/

noncomputable section
namespace powerlib.Periodic.PoincareMapJetFifth

open Set Matrix Function Filter Topology
open scoped Nat
open FlowDerivative FlipOrbit PoincareSection ImplicitJet PoincareMapJet PoincareMapJetClosedForm
  PoincareMapJetRecursion

/-! ## The compositions of `5` -/

section Compositions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The sixteen compositions of `5`. -/
@[tmio T, powerlib_foundation] theorem univ_composition_five :
    (Finset.univ : Finset (Composition 5)) =
      {Composition.single 5 (by norm_num), ⟨[1, 4], by simp, by simp⟩, ⟨[4, 1], by simp, by simp⟩,
        ⟨[2, 3], by simp, by simp⟩, ⟨[3, 2], by simp, by simp⟩, ⟨[1, 1, 3], by simp, by simp⟩,
        ⟨[1, 3, 1], by simp, by simp⟩, ⟨[3, 1, 1], by simp, by simp⟩,
        ⟨[1, 2, 2], by simp, by simp⟩, ⟨[2, 1, 2], by simp, by simp⟩,
        ⟨[2, 2, 1], by simp, by simp⟩, ⟨[1, 1, 1, 2], by simp, by simp⟩,
        ⟨[1, 1, 2, 1], by simp, by simp⟩, ⟨[1, 2, 1, 1], by simp, by simp⟩,
        ⟨[2, 1, 1, 1], by simp, by simp⟩, Composition.ones 5} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [composition_card]
  decide

/-- **A sum over the compositions of `5`**, block by block (`univ_composition_five`). -/
@[tmio T, powerlib_foundation] theorem sum_composition_five (q : FormalMultilinearSeries ℝ E F)
    (y : ℕ → E) :
    ∑ c : Composition 5, q c.length (fun i => y (c.blocksFun i)) =
      q 1 (fun _ => y 5) + q 2 ![y 1, y 4] + q 2 ![y 4, y 1] + q 2 ![y 2, y 3] +
        q 2 ![y 3, y 2] + q 3 ![y 1, y 1, y 3] + q 3 ![y 1, y 3, y 1] + q 3 ![y 3, y 1, y 1] +
        q 3 ![y 1, y 2, y 2] + q 3 ![y 2, y 1, y 2] + q 3 ![y 2, y 2, y 1] +
        q 4 ![y 1, y 1, y 1, y 2] + q 4 ![y 1, y 1, y 2, y 1] + q 4 ![y 1, y 2, y 1, y 1] +
        q 4 ![y 2, y 1, y 1, y 1] + q 5 (fun _ => y 1) := by
  rw [univ_composition_five]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have h1 : q (Composition.single 5 (by norm_num)).length
      (fun i => y ((Composition.single 5 (by norm_num)).blocksFun i)) = q 1 (fun _ => y 5) :=
    q.congr rfl fun i _ hi => by interval_cases i; rfl
  have h2 : ∀ a b : ℕ, ∀ (h1 : [a, b].sum = 5) (h0 : ∀ {i}, i ∈ [a, b] → 0 < i),
      q (⟨[a, b], h0, h1⟩ : Composition 5).length
        (fun i => y ((⟨[a, b], h0, h1⟩ : Composition 5).blocksFun i)) = q 2 ![y a, y b] :=
    fun a b _ _ => q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  have h3 : ∀ a b c : ℕ, ∀ (h1 : [a, b, c].sum = 5) (h0 : ∀ {i}, i ∈ [a, b, c] → 0 < i),
      q (⟨[a, b, c], h0, h1⟩ : Composition 5).length
        (fun i => y ((⟨[a, b, c], h0, h1⟩ : Composition 5).blocksFun i)) =
          q 3 ![y a, y b, y c] :=
    fun a b c _ _ => q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  have h4 : ∀ a b c d : ℕ, ∀ (h1 : [a, b, c, d].sum = 5)
      (h0 : ∀ {i}, i ∈ [a, b, c, d] → 0 < i),
      q (⟨[a, b, c, d], h0, h1⟩ : Composition 5).length
        (fun i => y ((⟨[a, b, c, d], h0, h1⟩ : Composition 5).blocksFun i)) =
          q 4 ![y a, y b, y c, y d] :=
    fun a b c d _ _ => q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  have h5 : q (Composition.ones 5).length (fun i => y ((Composition.ones 5).blocksFun i)) =
      q 5 (fun _ => y 1) :=
    q.congr rfl fun i _ hi => by interval_cases i <;> rfl
  rw [h1, h2, h2, h2, h2, h3, h3, h3, h3, h3, h3, h4, h4, h4, h4, h5]
  · abel
  all_goals decide

end Compositions

/-! ## The section series of orders four and five -/

section Series

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The section series of order four off the diagonal**, for every field:
`h₄((u₀, s₀), …, (u₃, s₃)) = (s₀/6) D³f(p)(u₁, u₂, u₃) + (s₀ s₁/4) D²F₂(p)(u₂, u₃)
+ (s₀ s₁ s₂/6) DF₃(p) u₃ + (s₀ s₁ s₂ s₃/24) F₄(p)`. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_four_apply (f : E → E) (p : E)
    (y₀ y₁ y₂ y₃ : E × ℝ) :
    sectionSeries f p 4 ![y₀, y₁, y₂, y₃] =
      (y₀.2 / 6) • iteratedFDeriv ℝ 3 f p ![y₁.1, y₂.1, y₃.1] +
      (y₀.2 * y₁.2 / 4) • fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p y₂.1 y₃.1 +
      (y₀.2 * y₁.2 * y₂.2 / 6) • fderiv ℝ (lieDeriv f 3) p y₃.1 +
      (y₀.2 * y₁.2 * y₂.2 * y₃.2 / 24) • lieDeriv f 4 p := by
  rw [sectionSeries_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [dite_eq_left (by norm_num), dite_eq_left (by norm_num), dite_eq_left (by norm_num),
    dite_eq_left (by norm_num), dite_eq_left (by norm_num)]
  dsimp only [Nat.reduceSub]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero (by norm_num) p, lieDeriv_one_eq]
  have h3 : (fun j : Fin 3 => (![y₀, y₁, y₂, y₃] ⟨1 + j, by have := j.2; omega⟩).1) =
      ![y₁.1, y₂.1, y₃.1] := by
    funext j
    fin_cases j <;> rfl
  rw [h3]
  simp [iteratedFDeriv_two_apply, iteratedFDeriv_one_apply, Fin.prod_univ_succ]
  rw [show ((3 ! : ℕ) : ℝ) = 6 by norm_num [Nat.factorial],
    show ((4 ! : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
  module

/-- **The section series of order five on the diagonal**, for every field:
`h₅(y, …, y) = (s/24) D⁴f(p)(u⁴) + (s²/12) D³F₂(p)(u³) + (s³/12) D²F₃(p)(u, u)
+ (s⁴/24) DF₄(p) u + (s⁵/120) F₅(p)` for `y = (u, s)`. -/
@[tmio T, powerlib_foundation] theorem sectionSeries_five_diag (f : E → E) (p : E) (y : E × ℝ) :
    sectionSeries f p 5 (fun _ => y) =
      (y.2 / 24) • iteratedFDeriv ℝ 4 f p (fun _ => y.1) +
      (y.2 ^ 2 / 12) • iteratedFDeriv ℝ 3 (lieDeriv f 2) p (fun _ => y.1) +
      (y.2 ^ 3 / 12) • fderiv ℝ (fderiv ℝ (lieDeriv f 3)) p y.1 y.1 +
      (y.2 ^ 4 / 24) • fderiv ℝ (lieDeriv f 4) p y.1 +
      (y.2 ^ 5 / 120) • lieDeriv f 5 p := by
  rw [sectionSeries_diag]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  dsimp only [Nat.reduceSub]
  rw [show lieDeriv f 0 = id from rfl, iteratedFDeriv_id_eq_zero (by norm_num) p, lieDeriv_one_eq]
  simp only [_root_.zero_apply, smul_zero, zero_add, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply]
  rw [show ((3 ! : ℕ) : ℝ) = 6 by norm_num [Nat.factorial],
    show ((4 ! : ℕ) : ℝ) = 24 by norm_num [Nat.factorial],
    show ((5 ! : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
  norm_num
  module

/-- **The coefficient of order five along given jets**, for every field (`sum_composition_five`):
`W₅(u, t) = u₅ + t₅ f(p) + t₁ Df u₄ + t₂ Df u₃ + t₃ Df u₂ + t₄ Df u₁ + (t₁ t₄ + t₂ t₃) Df f
+ (t₁/2) (D²f(u₁, u₃) + D²f(u₃, u₁) + D²f(u₂, u₂)) + (t₂/2) (D²f(u₁, u₂) + D²f(u₂, u₁))
+ (t₃/2) D²f(u₁, u₁) + (t₁²/2) DF₂ u₃ + t₁ t₂ DF₂ u₂ + (t₁ t₃ + t₂²/2) DF₂ u₁
+ (t₁² t₃/2 + t₁ t₂²/2) F₃ + (t₁/6) (D³f(u₁, u₁, u₂) + D³f(u₁, u₂, u₁) + D³f(u₂, u₁, u₁))
+ (t₂/6) D³f(u₁³) + (t₁²/4) (D²F₂(u₁, u₂) + D²F₂(u₂, u₁)) + (t₁ t₂/2) D²F₂(u₁, u₁)
+ (t₁³/6) DF₃ u₂ + (t₁² t₂/2) DF₃ u₁ + (t₁³ t₂/6) F₄ + (t₁/24) D⁴f(u₁⁴) + (t₁²/12) D³F₂(u₁³)
+ (t₁³/12) D²F₃(u₁, u₁) + (t₁⁴/24) DF₄ u₁ + (t₁⁵/120) F₅`, all at `p`. -/
@[tmio T, powerlib_foundation] theorem sectionCoeff_five (f : E → E) (p : E) (u : ℕ → E)
    (t : ℕ → ℝ) :
    sectionCoeff f p 5 u t =
      u 5 + t 5 • f p + t 1 • fderiv ℝ f p (u 4) + t 2 • fderiv ℝ f p (u 3) +
      t 3 • fderiv ℝ f p (u 2) + t 4 • fderiv ℝ f p (u 1) +
      (t 1 * t 4 + t 2 * t 3) • fderiv ℝ f p (f p) +
      (t 1 / 2) • (fderiv ℝ (fderiv ℝ f) p (u 1) (u 3) + fderiv ℝ (fderiv ℝ f) p (u 3) (u 1) +
        fderiv ℝ (fderiv ℝ f) p (u 2) (u 2)) +
      (t 2 / 2) • (fderiv ℝ (fderiv ℝ f) p (u 1) (u 2) + fderiv ℝ (fderiv ℝ f) p (u 2) (u 1)) +
      (t 3 / 2) • fderiv ℝ (fderiv ℝ f) p (u 1) (u 1) +
      (t 1 ^ 2 / 2) • fderiv ℝ (lieDeriv f 2) p (u 3) +
      (t 1 * t 2) • fderiv ℝ (lieDeriv f 2) p (u 2) +
      (t 1 * t 3 + t 2 ^ 2 / 2) • fderiv ℝ (lieDeriv f 2) p (u 1) +
      (t 1 ^ 2 * t 3 / 2 + t 1 * t 2 ^ 2 / 2) • lieDeriv f 3 p +
      (t 1 / 6) • (iteratedFDeriv ℝ 3 f p ![u 1, u 1, u 2] +
        iteratedFDeriv ℝ 3 f p ![u 1, u 2, u 1] + iteratedFDeriv ℝ 3 f p ![u 2, u 1, u 1]) +
      (t 2 / 6) • iteratedFDeriv ℝ 3 f p ![u 1, u 1, u 1] +
      (t 1 ^ 2 / 4) • (fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p (u 1) (u 2) +
        fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p (u 2) (u 1)) +
      (t 1 * t 2 / 2) • fderiv ℝ (fderiv ℝ (lieDeriv f 2)) p (u 1) (u 1) +
      (t 1 ^ 3 / 6) • fderiv ℝ (lieDeriv f 3) p (u 2) +
      (t 1 ^ 2 * t 2 / 2) • fderiv ℝ (lieDeriv f 3) p (u 1) +
      (t 1 ^ 3 * t 2 / 6) • lieDeriv f 4 p +
      (t 1 / 24) • iteratedFDeriv ℝ 4 f p (fun _ => u 1) +
      (t 1 ^ 2 / 12) • iteratedFDeriv ℝ 3 (lieDeriv f 2) p (fun _ => u 1) +
      (t 1 ^ 3 / 12) • fderiv ℝ (fderiv ℝ (lieDeriv f 3)) p (u 1) (u 1) +
      (t 1 ^ 4 / 24) • fderiv ℝ (lieDeriv f 4) p (u 1) +
      (t 1 ^ 5 / 120) • lieDeriv f 5 p := by
  rw [sectionCoeff_eq_sum, sum_composition_five (sectionSeries f p) (fun i => (u i, t i)),
    sectionSeries_one]
  simp only [PoincareMapJetClosedForm.sectionSeries_two_apply,
    PoincareMapJetFourth.sectionSeries_three_apply, sectionSeries_four_apply,
    sectionSeries_five_diag]
  module

end Series

/-! ## The coefficients of order five of the Poincaré map -/

section Orbit

variable {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ)

/-- **The quintic part before the projection, on the diagonal.** With `p = x_*(0)`, `v = f(p)`,
`u_j = P_j(T)(e, …, e)` (`flowDiag`, `u₁ = M e`), `τ_j = τ_j(e, …, e)` (`returnTimeJet`),
`A₀ = Df(p)`, `D₂ = D²f(p)`, `D₃`, `D₄` and the Lie derivatives `F₂ = Df f`, …, `F₅` with their
derivatives at `p`: `W₅(e) = u₅ + τ₁ A₀ u₄ + τ₂ A₀ u₃ + τ₃ A₀ u₂ + τ₄ A₀ u₁ + (τ₁ τ₄ + τ₂ τ₃) A₀ v
+ …`, the terms of `sectionCoeff_five` with `t₅ = 0`. -/
def quinticPart (e : Fin n → ℝ) : Fin n → ℝ :=
  flowDiag f xs T e 5 +
  returnTimeJet f xs T 1 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 4) +
  returnTimeJet f xs T 2 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 3) +
  returnTimeJet f xs T 3 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 2) +
  returnTimeJet f xs T 4 (fun _ => e) • fderiv ℝ f (xs 0) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 4 (fun _ => e) +
    returnTimeJet f xs T 2 (fun _ => e) * returnTimeJet f xs T 3 (fun _ => e)) •
      fderiv ℝ f (xs 0) (f (xs 0)) +
  (returnTimeJet f xs T 1 (fun _ => e) / 2) •
    (fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 3) +
      fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 3) (flowDiag f xs T e 1) +
      fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 2) (flowDiag f xs T e 2)) +
  (returnTimeJet f xs T 2 (fun _ => e) / 2) •
    (fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 2) +
      fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 2) (flowDiag f xs T e 1)) +
  (returnTimeJet f xs T 3 (fun _ => e) / 2) •
    fderiv ℝ (fderiv ℝ f) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 2) •
    fderiv ℝ (lieDeriv f 2) (xs 0) (flowDiag f xs T e 3) +
  (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 2 (fun _ => e)) •
    fderiv ℝ (lieDeriv f 2) (xs 0) (flowDiag f xs T e 2) +
  (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 3 (fun _ => e) +
    returnTimeJet f xs T 2 (fun _ => e) ^ 2 / 2) •
      fderiv ℝ (lieDeriv f 2) (xs 0) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 2 * returnTimeJet f xs T 3 (fun _ => e) / 2 +
    returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 2 (fun _ => e) ^ 2 / 2) •
      lieDeriv f 3 (xs 0) +
  (returnTimeJet f xs T 1 (fun _ => e) / 6) •
    (iteratedFDeriv ℝ 3 f (xs 0) ![flowDiag f xs T e 1, flowDiag f xs T e 1,
        flowDiag f xs T e 2] +
      iteratedFDeriv ℝ 3 f (xs 0) ![flowDiag f xs T e 1, flowDiag f xs T e 2,
        flowDiag f xs T e 1] +
      iteratedFDeriv ℝ 3 f (xs 0) ![flowDiag f xs T e 2, flowDiag f xs T e 1,
        flowDiag f xs T e 1]) +
  (returnTimeJet f xs T 2 (fun _ => e) / 6) •
    iteratedFDeriv ℝ 3 f (xs 0) ![flowDiag f xs T e 1, flowDiag f xs T e 1,
      flowDiag f xs T e 1] +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 4) •
    (fderiv ℝ (fderiv ℝ (lieDeriv f 2)) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 2) +
      fderiv ℝ (fderiv ℝ (lieDeriv f 2)) (xs 0) (flowDiag f xs T e 2)
        (flowDiag f xs T e 1)) +
  (returnTimeJet f xs T 1 (fun _ => e) * returnTimeJet f xs T 2 (fun _ => e) / 2) •
    fderiv ℝ (fderiv ℝ (lieDeriv f 2)) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 3 / 6) •
    fderiv ℝ (lieDeriv f 3) (xs 0) (flowDiag f xs T e 2) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 2 * returnTimeJet f xs T 2 (fun _ => e) / 2) •
    fderiv ℝ (lieDeriv f 3) (xs 0) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 3 * returnTimeJet f xs T 2 (fun _ => e) / 6) •
    lieDeriv f 4 (xs 0) +
  (returnTimeJet f xs T 1 (fun _ => e) / 24) •
    iteratedFDeriv ℝ 4 f (xs 0) (fun _ => flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 2 / 12) •
    iteratedFDeriv ℝ 3 (lieDeriv f 2) (xs 0) (fun _ => flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 3 / 12) •
    fderiv ℝ (fderiv ℝ (lieDeriv f 3)) (xs 0) (flowDiag f xs T e 1) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 4 / 24) •
    fderiv ℝ (lieDeriv f 4) (xs 0) (flowDiag f xs T e 1) +
  (returnTimeJet f xs T 1 (fun _ => e) ^ 5 / 120) • lieDeriv f 5 (xs 0)

/-- The remainder of order five is the quintic part (`PoincareMapJetRecursion.jetRemainder`,
`sectionCoeff_five` with `τ₅` dropped). -/
@[tmio T, powerlib_foundation] theorem jetRemainder_five (e : Fin n → ℝ) :
    jetRemainder f xs T 5 e = quinticPart f xs T e := by
  rw [jetRemainder, sectionCoeff_five, update_self, zero_smul, add_zero,
    update_of_ne (by norm_num : (1 : ℕ) ≠ 5), update_of_ne (by norm_num : (2 : ℕ) ≠ 5),
    update_of_ne (by norm_num : (3 : ℕ) ≠ 5), update_of_ne (by norm_num : (4 : ℕ) ≠ 5),
    quinticPart]

/-- **The fifth coefficient of the return time on the diagonal**:
`τ₅(e) = −(v ⬝ W₅(e))/(v ⬝ v)` (`PoincareMapJetRecursion.returnTimeJet_diag` at `N = 5`). -/
@[tmio T, powerlib_foundation] theorem returnTimeJet_five (e : Fin n → ℝ) :
    returnTimeJet f xs T 5 (fun _ => e) =
      -(f (xs 0) ⬝ᵥ quinticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0)) := by
  rw [returnTimeJet_diag f xs T (by norm_num), jetRemainder_five]

/-- **The fifth coefficient of the Poincaré map on the diagonal**: `Π₅(e) = W₅(e) + τ₅(e) v`
(`PoincareMapJetRecursion.poincareJet_diag` at `N = 5`). -/
@[tmio T, powerlib_foundation] theorem poincareJet_five (e : Fin n → ℝ) :
    poincareJet f xs T 5 (fun _ => e) = quinticPart f xs T e -
      ((f (xs 0) ⬝ᵥ quinticPart f xs T e) / (f (xs 0) ⬝ᵥ f (xs 0))) • f (xs 0) := by
  rw [poincareJet_diag f xs T (by norm_num), jetRemainder_five, returnTimeJet_five, neg_div,
    neg_smul, sub_eq_add_neg]

end Orbit

end powerlib.Periodic.PoincareMapJetFifth
