import theorem.Attributes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Jet expressions along an invariant graph

Expressions in the derivatives of a graph `φ` (`d i = φ⁽ⁱ⁾`), their values at an image point
`R r`, and the partial derivatives of two chart functions along the graph, with the total
derivative `D` (chain and Leibniz rules), the order in `φ`, the order in the chart, and a weight
(the order of vanishing at `r = 0`). The weighted bound is pointwise, so the inhomogeneous term
of the `ℓ`-th derivative of an invariance relation is a fixed expression of order `ℓ − 1`: it is
`C¹` as soon as `φ` is `Cˡ`, with no loss of one derivative per level.

* **Expressions** (`JExpr`): integer constants, the variable `r`, `phi i` (`d i r`), `phiR i`
  (`d i (R r)`), `pa w`, `pb w` (the partial derivatives of two chart functions along a word
  `w` of `∂ᵣ` (`true`) and `∂ᵤ` (`false`), evaluated along the graph), sums and products.
* **Evaluation and total derivative** (`eval`, `D`): `D (phiR i) = phiR (i+1) · R'` (with a
  given expression `R'` of `R'`), `D (pa w) = pa (true :: w) + pa (false :: w) · phi 1`.
* **Calculus** (`hasDerivAt_eval`, `continuousOn_eval`): `eval e` has derivative
  `eval (D e)` when `d i` is differentiable for `i ≤ order e` and the chart partials of length
  `≤ depth e` satisfy the chain rule; `order_D`, `depth_D`: `D` raises both by at most one.
* **Weights** (`wt`, `wt_D`, `bound_eval`): `r` has weight `1`, `phi i`, `phiR i` weight
  `N + 1 − i`, the pure `∂ᵣ`-partials `pb w` weight `N + 1 − |w|`; `D` lowers the weight by at
  most one, and `|eval e r| ≤ M r^(wt e)` from bounds of the atoms.

Scope.
* Real variable, two chart functions; the expressions are formal (no simplification).
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (higher regularity of the `1:4` fast curve), the jet prolongation of
an invariance relation (Hirsch, Pugh and Shub, *Invariant Manifolds*, Lecture Notes in Math. 583
(1977), the `Cʳ` section theorem); Faà di Bruno's formula in prolonged form.

Results.
* `JExpr`, `eval`, `D`, `order`, `depth`, `wb`, `wt`, `npow`, `zeroTop` — the expression layer
  (definitions).
* `eval_npow`, `order_npow`, `depth_npow` — powers.
* `order_D`, `depth_D`, `wt_D`, `wt_D_npow` — the total derivative raises order and depth by at
  most one and lowers the weight by at most one; `wt_zeroTop`, `order_zeroTop`, `depth_zeroTop`.
* `hasDerivAt_eval`, `continuousOn_eval` — calculus of evaluated expressions.
* `bound_eval` — the weighted bound.

Corrections.
None: new module.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Set

namespace powerlib.Map.ParabolicJet

/-- Formal expressions in `r`, the derivatives `d i` of a graph at `r` and at `R r`, and the
partial derivatives (along words of `∂ᵣ` = `true`, `∂ᵤ` = `false`) of two chart functions along
the graph. -/
inductive JExpr where
  | const (c : ℤ)
  | var
  | phi (i : ℕ)
  | phiR (i : ℕ)
  | pa (w : List Bool)
  | pb (w : List Bool)
  | add (e f : JExpr)
  | mul (e f : JExpr)

namespace JExpr

/-- The value of an expression at `r`. -/
def eval (d : ℕ → ℝ → ℝ) (R : ℝ → ℝ) (A B : List Bool → ℝ → ℝ) : JExpr → ℝ → ℝ
  | const c, _ => c
  | var, r => r
  | phi i, r => d i r
  | phiR i, r => d i (R r)
  | pa w, r => A w r
  | pb w, r => B w r
  | add e f, r => eval d R A B e r + eval d R A B f r
  | mul e f, r => eval d R A B e r * eval d R A B f r

/-- The total derivative, with `Rp` the expression of `R'`. -/
def D (Rp : JExpr) : JExpr → JExpr
  | const _ => const 0
  | var => const 1
  | phi i => phi (i + 1)
  | phiR i => mul (phiR (i + 1)) Rp
  | pa w => add (pa (true :: w)) (mul (pa (false :: w)) (phi 1))
  | pb w => add (pb (true :: w)) (mul (pb (false :: w)) (phi 1))
  | add e f => add (D Rp e) (D Rp f)
  | mul e f => add (mul (D Rp e) f) (mul e (D Rp f))

/-- The highest derivative of the graph that occurs. -/
def order : JExpr → ℕ
  | const _ => 0
  | var => 0
  | phi i => i
  | phiR i => i
  | pa _ => 0
  | pb _ => 0
  | add e f => max (order e) (order f)
  | mul e f => max (order e) (order f)

/-- The longest partial derivative of the chart that occurs. -/
def depth : JExpr → ℕ
  | const _ => 0
  | var => 0
  | phi _ => 0
  | phiR _ => 0
  | pa w => w.length
  | pb w => w.length
  | add e f => max (depth e) (depth f)
  | mul e f => max (depth e) (depth f)

/-- The weight of a partial of the second chart function: `N + 1 − |w|` for pure
`∂ᵣ`-words, `0` otherwise. -/
def wb (N : ℕ) (w : List Bool) : ℕ := if w.all id then N + 1 - w.length else 0

/-- The weight (order of vanishing at `r = 0`) relative to the normalization order `N`. -/
def wt (N : ℕ) : JExpr → ℕ
  | const c => if c = 0 then N + 3 else 0
  | var => 1
  | phi i => N + 1 - i
  | phiR i => N + 1 - i
  | pa _ => 0
  | pb w => wb N w
  | add e f => min (wt N e) (wt N f)
  | mul e f => wt N e + wt N f

/-- Powers. -/
def npow (e : JExpr) : ℕ → JExpr
  | 0 => const 1
  | n + 1 => mul (npow e n) e

/-- Replace `phi j` and `phiR j` by `0` (used where their coefficients cancel). -/
def zeroTop (j : ℕ) : JExpr → JExpr
  | const c => const c
  | var => var
  | phi i => if i = j then const 0 else phi i
  | phiR i => if i = j then const 0 else phiR i
  | pa w => pa w
  | pb w => pb w
  | add e f => add (zeroTop j e) (zeroTop j f)
  | mul e f => mul (zeroTop j e) (zeroTop j f)

variable {d : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {A B : List Bool → ℝ → ℝ}

/-- Evaluation of a power. -/
@[tmio T, powerlib_foundation] theorem eval_npow (e : JExpr) (n : ℕ) (r : ℝ) :
    eval d R A B (npow e n) r = eval d R A B e r ^ n := by
  induction n with
  | zero => simp [npow, eval]
  | succ n ih => simp only [npow, eval, ih, pow_succ]

/-- The order of a power. -/
@[tmio T, powerlib_foundation] theorem order_npow (e : JExpr) (n : ℕ) :
    order (npow e n) ≤ order e := by
  induction n with
  | zero => simp [npow, order]
  | succ n ih => simp only [npow, order]; omega

/-- The depth of a power. -/
@[tmio T, powerlib_foundation] theorem depth_npow (e : JExpr) (n : ℕ) :
    depth (npow e n) ≤ depth e := by
  induction n with
  | zero => simp [npow, depth]
  | succ n ih => simp only [npow, depth]; omega

/-- The total derivative raises the order by at most one. -/
@[tmio T, powerlib_foundation] theorem order_D {Rp : JExpr} (hRp : order Rp ≤ 1) (e : JExpr) :
    order (D Rp e) ≤ order e + 1 := by
  induction e with
  | const c => simp [D, order]
  | var => simp [D, order]
  | phi i => simp [D, order]
  | phiR i => simp only [D, order]; omega
  | pa w => simp [D, order]
  | pb w => simp [D, order]
  | add e f he hf => simp only [D, order]; omega
  | mul e f he hf => simp only [D, order]; omega

/-- The total derivative raises the depth by at most one. -/
@[tmio T, powerlib_foundation] theorem depth_D {Rp : JExpr} (hRp : depth Rp ≤ 1) (e : JExpr) :
    depth (D Rp e) ≤ depth e + 1 := by
  induction e with
  | const c => simp [D, depth]
  | var => simp [D, depth]
  | phi i => simp [D, depth]
  | phiR i => simp only [D, depth]; omega
  | pa w => simp only [D, depth, List.length_cons]; omega
  | pb w => simp only [D, depth, List.length_cons]; omega
  | add e f he hf => simp only [D, depth]; omega
  | mul e f he hf => simp only [D, depth]; omega

/-- The total derivative lowers the weight by at most one. -/
@[tmio T, powerlib_foundation] theorem wt_D (N : ℕ) (Rp : JExpr) (e : JExpr) :
    wt N e ≤ wt N (D Rp e) + 1 := by
  induction e with
  | const c => simp only [D, wt]; split_ifs <;> omega
  | var => simp [D, wt]
  | phi i => simp only [D, wt]; omega
  | phiR i => simp only [D, wt]; omega
  | pa w => simp [D, wt]
  | pb w =>
    simp only [D, wt, wb, List.all_cons, id_eq, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, List.length_cons, ↓reduceIte]
    split_ifs <;> omega
  | add e f he hf => simp only [D, wt]; omega
  | mul e f he hf => simp only [D, wt]; omega

/-- If `D e` has weight `≥ 1`, so has `D (eⁿ)`. -/
@[tmio T, powerlib_foundation] theorem wt_D_npow (N : ℕ) {Rp e : JExpr}
    (he : 1 ≤ wt N (D Rp e)) (n : ℕ) : 1 ≤ wt N (D Rp (npow e n)) := by
  induction n with
  | zero => simp [npow, D, wt]
  | succ n ih => simp only [npow, D, wt]; omega

/-- Removing the top atoms does not lower the weight. -/
@[tmio T, powerlib_foundation] theorem wt_zeroTop (N j : ℕ) (e : JExpr) :
    wt N e ≤ wt N (zeroTop j e) := by
  induction e with
  | phi i =>
    simp only [zeroTop]
    split_ifs
    · simp only [wt, ↓reduceIte]; omega
    · exact le_rfl
  | phiR i =>
    simp only [zeroTop]
    split_ifs
    · simp only [wt, ↓reduceIte]; omega
    · exact le_rfl
  | add e f he hf => simp only [zeroTop, wt]; omega
  | mul e f he hf => simp only [zeroTop, wt]; omega
  | const c => simp [zeroTop]
  | var => simp [zeroTop]
  | pa w => simp [zeroTop]
  | pb w => simp [zeroTop]

/-- Removing the atoms of order `j` from an expression of order `≤ j` leaves order `≤ j − 1`. -/
@[tmio T, powerlib_foundation] theorem order_zeroTop {j : ℕ} (e : JExpr) (he : order e ≤ j) :
    order (zeroTop j e) ≤ j - 1 := by
  induction e with
  | phi i =>
    simp only [zeroTop]
    split_ifs
    · simp only [order]; omega
    · simp only [order] at he ⊢; omega
  | phiR i =>
    simp only [zeroTop]
    split_ifs
    · simp only [order]; omega
    · simp only [order] at he ⊢; omega
  | add e f he' hf' =>
    simp only [order] at he ⊢
    simp only [zeroTop, order]
    exact max_le (he' (le_trans (le_max_left _ _) he)) (hf' (le_trans (le_max_right _ _) he))
  | mul e f he' hf' =>
    simp only [order] at he ⊢
    simp only [zeroTop, order]
    exact max_le (he' (le_trans (le_max_left _ _) he)) (hf' (le_trans (le_max_right _ _) he))
  | const c => simp [zeroTop, order]
  | var => simp [zeroTop, order]
  | pa w => simp [zeroTop, order]
  | pb w => simp [zeroTop, order]

/-- Removing the top atoms does not raise the depth. -/
@[tmio T, powerlib_foundation] theorem depth_zeroTop (j : ℕ) (e : JExpr) :
    depth (zeroTop j e) ≤ depth e := by
  induction e with
  | phi i => simp only [zeroTop]; split_ifs <;> simp [depth]
  | phiR i => simp only [zeroTop]; split_ifs <;> simp [depth]
  | add e f he hf => simp only [zeroTop, depth]; omega
  | mul e f he hf => simp only [zeroTop, depth]; omega
  | const c => simp [zeroTop]
  | var => simp [zeroTop]
  | pa w => simp [zeroTop]
  | pb w => simp [zeroTop]

/-- **Derivative of an evaluated expression.** -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_eval {Rp : JExpr} {r : ℝ} (e : JExpr)
    (hd : ∀ i ≤ order e, HasDerivAt (d i) (d (i + 1) r) r)
    (hdR : ∀ i ≤ order e, HasDerivAt (d i) (d (i + 1) (R r)) (R r))
    (hR : HasDerivAt R (eval d R A B Rp r) r)
    (hA : ∀ w : List Bool, w.length ≤ depth e →
      HasDerivAt (A w) (A (true :: w) r + A (false :: w) r * d 1 r) r)
    (hB : ∀ w : List Bool, w.length ≤ depth e →
      HasDerivAt (B w) (B (true :: w) r + B (false :: w) r * d 1 r) r) :
    HasDerivAt (eval d R A B e) (eval d R A B (D Rp e) r) r := by
  induction e with
  | const c =>
    show HasDerivAt (fun _ => (c : ℝ)) ((0 : ℤ) : ℝ) r
    exact (hasDerivAt_const r (c : ℝ)).congr_deriv (by simp)
  | var =>
    show HasDerivAt (fun x => x) ((1 : ℤ) : ℝ) r
    exact (hasDerivAt_id' r).congr_deriv (by simp)
  | phi i =>
    show HasDerivAt (d i) (d (i + 1) r) r
    exact hd i le_rfl
  | phiR i =>
    show HasDerivAt (fun x => d i (R x)) (d (i + 1) (R r) * eval d R A B Rp r) r
    exact (hdR i le_rfl).comp r hR
  | pa w =>
    show HasDerivAt (A w) (A (true :: w) r + A (false :: w) r * d 1 r) r
    exact hA w le_rfl
  | pb w =>
    show HasDerivAt (B w) (B (true :: w) r + B (false :: w) r * d 1 r) r
    exact hB w le_rfl
  | add e f he hf =>
    have h1 := he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun i hi => hdR i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))
    have h2 := hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun i hi => hdR i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _)))
    show HasDerivAt (fun x => eval d R A B e x + eval d R A B f x)
      (eval d R A B (D Rp e) r + eval d R A B (D Rp f) r) r
    exact HasDerivAt.fun_add h1 h2
  | mul e f he hf =>
    have h1 := he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun i hi => hdR i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))
    have h2 := hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun i hi => hdR i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _)))
    show HasDerivAt (fun x => eval d R A B e x * eval d R A B f x)
      (eval d R A B (D Rp e) r * eval d R A B f r + eval d R A B e r * eval d R A B (D Rp f) r) r
    exact HasDerivAt.fun_mul h1 h2

/-- **Continuity of an evaluated expression.** -/
@[tmio T, powerlib_foundation] theorem continuousOn_eval {s : Set ℝ} (e : JExpr)
    (hd : ∀ i ≤ order e, ContinuousOn (d i) s ∧ ContinuousOn (fun r => d i (R r)) s)
    (hA : ∀ w : List Bool, w.length ≤ depth e → ContinuousOn (A w) s)
    (hB : ∀ w : List Bool, w.length ≤ depth e → ContinuousOn (B w) s) :
    ContinuousOn (eval d R A B e) s := by
  induction e with
  | const c =>
    show ContinuousOn (fun _ => (c : ℝ)) s
    exact continuousOn_const
  | var =>
    show ContinuousOn (fun x => x) s
    exact continuousOn_id
  | phi i =>
    show ContinuousOn (d i) s
    exact (hd i le_rfl).1
  | phiR i =>
    show ContinuousOn (fun x => d i (R x)) s
    exact (hd i le_rfl).2
  | pa w =>
    show ContinuousOn (A w) s
    exact hA w le_rfl
  | pb w =>
    show ContinuousOn (B w) s
    exact hB w le_rfl
  | add e f he hf =>
    show ContinuousOn (fun x => eval d R A B e x + eval d R A B f x) s
    exact (he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))).add
      (hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _))))
  | mul e f he hf =>
    show ContinuousOn (fun x => eval d R A B e x * eval d R A B f x) s
    exact (he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))).mul
      (hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _))))

/-- **Weighted bound.** On a set `s ⊆ (0, 1]`, bounds of the atoms by powers of `r` given by
their weights bound `eval e` by `M r^(wt e)`. -/
@[tmio T, powerlib_foundation] theorem bound_eval {s : Set ℝ} (N : ℕ)
    (hs : ∀ r ∈ s, 0 < r ∧ r ≤ 1) (e : JExpr)
    (hd : ∀ i ≤ order e, ∃ M, 0 ≤ M ∧ ∀ r ∈ s,
      |d i r| ≤ M * r ^ (N + 1 - i) ∧ |d i (R r)| ≤ M * r ^ (N + 1 - i))
    (hA : ∀ w : List Bool, w.length ≤ depth e → ∃ M, 0 ≤ M ∧ ∀ r ∈ s, |A w r| ≤ M)
    (hB : ∀ w : List Bool, w.length ≤ depth e →
      ∃ M, 0 ≤ M ∧ ∀ r ∈ s, |B w r| ≤ M * r ^ wb N w) :
    ∃ M, 0 ≤ M ∧ ∀ r ∈ s, |eval d R A B e r| ≤ M * r ^ wt N e := by
  induction e with
  | const c =>
    refine ⟨|(c : ℝ)|, abs_nonneg _, fun r hr => ?_⟩
    simp only [eval, wt]
    split_ifs with hc
    · simp [hc]
    · simp
  | var =>
    exact ⟨1, zero_le_one, fun r hr => by
      simp only [eval, wt, pow_one, one_mul, abs_of_pos (hs r hr).1, le_refl]⟩
  | phi i =>
    obtain ⟨M, hM, h⟩ := hd i le_rfl
    exact ⟨M, hM, fun r hr => (h r hr).1⟩
  | phiR i =>
    obtain ⟨M, hM, h⟩ := hd i le_rfl
    exact ⟨M, hM, fun r hr => (h r hr).2⟩
  | pa w =>
    obtain ⟨M, hM, h⟩ := hA w le_rfl
    exact ⟨M, hM, fun r hr => by simp only [eval, wt, pow_zero, mul_one]; exact h r hr⟩
  | pb w =>
    obtain ⟨M, hM, h⟩ := hB w le_rfl
    exact ⟨M, hM, fun r hr => h r hr⟩
  | add e f he hf =>
    obtain ⟨M₁, hM₁, h₁⟩ := he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))
    obtain ⟨M₂, hM₂, h₂⟩ := hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _)))
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun r hr => ?_⟩
    obtain ⟨hr0, hr1⟩ := hs r hr
    have p1 : r ^ wt N e ≤ r ^ min (wt N e) (wt N f) :=
      pow_le_pow_of_le_one hr0.le hr1 (min_le_left _ _)
    have p2 : r ^ wt N f ≤ r ^ min (wt N e) (wt N f) :=
      pow_le_pow_of_le_one hr0.le hr1 (min_le_right _ _)
    simp only [eval, wt]
    calc |eval d R A B e r + eval d R A B f r|
        ≤ |eval d R A B e r| + |eval d R A B f r| := abs_add_le _ _
      _ ≤ M₁ * r ^ wt N e + M₂ * r ^ wt N f := add_le_add (h₁ r hr) (h₂ r hr)
      _ ≤ M₁ * r ^ min (wt N e) (wt N f) + M₂ * r ^ min (wt N e) (wt N f) :=
          add_le_add (mul_le_mul_of_nonneg_left p1 hM₁) (mul_le_mul_of_nonneg_left p2 hM₂)
      _ = (M₁ + M₂) * r ^ min (wt N e) (wt N f) := by ring
  | mul e f he hf =>
    obtain ⟨M₁, hM₁, h₁⟩ := he (fun i hi => hd i (le_trans hi (le_max_left _ _)))
      (fun w hw => hA w (le_trans hw (le_max_left _ _)))
      (fun w hw => hB w (le_trans hw (le_max_left _ _)))
    obtain ⟨M₂, hM₂, h₂⟩ := hf (fun i hi => hd i (le_trans hi (le_max_right _ _)))
      (fun w hw => hA w (le_trans hw (le_max_right _ _)))
      (fun w hw => hB w (le_trans hw (le_max_right _ _)))
    refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun r hr => ?_⟩
    simp only [eval, wt, abs_mul]
    calc |eval d R A B e r| * |eval d R A B f r|
        ≤ (M₁ * r ^ wt N e) * (M₂ * r ^ wt N f) :=
          mul_le_mul (h₁ r hr) (h₂ r hr) (abs_nonneg _)
            (mul_nonneg hM₁ (pow_nonneg (hs r hr).1.le _))
      _ = M₁ * M₂ * r ^ (wt N e + wt N f) := by rw [pow_add]; ring

end JExpr

end powerlib.Map.ParabolicJet
