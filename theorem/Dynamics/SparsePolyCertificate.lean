import theorem.Attributes
import dependencies.Mathlib

/-! # Kernel-checked identities and signs of sparse multivariate integer polynomials (foundation)

A sparse polynomial with integer coefficients is a list of terms `(c, [k₀, k₁, …])`, read in `ℝ`
as `Σ c x₀^k₀ x₁^k₁ ⋯` (`SparsePolyCertificate.eval`). Sums (`merge` of sorted term lists),
products (`mul`), linear combinations of products (`lincomb`), the Horner substitution of the
first variable by a polynomial in the others (`horner`, `substStep`), the sign change of the first
variable (`flip0`) and splittings by the exponent of one variable (`lowPart`, `highPart`) are
executable functions whose soundness for `eval` is proved once. A polynomial identity or a
change of variables is then decided by the kernel (`decide +kernel` on a Boolean comparison
`polyBeq`/`optBeq` with the expected term list) instead of `ring`, whose normalisation does not
reach the sizes (thousands of terms, degree `≈ 60`, coefficients of `≈ 100` digits) of Bernstein
certificates on triangles; and a polynomial with nonnegative coefficients is nonnegative on the
nonnegative orthant (`eval_nonneg`, `eval_pos`).

Scope.
* Generic: integer polynomials in finitely many real variables (missing variables or exponents
  count as `1`), exact identities and the sign of polynomials with nonnegative coefficients on the
  closed (open) nonnegative orthant. The executable functions are written with the list recursors
  and Boolean tests (`beqExp`, `ltExp`, `isZero`, `intBeq`) so that kernel evaluation builds no
  decidability proofs; the order `ltExp` fixes only the canonical form of results, never their
  value. Long coefficients are written in base-`10⁶⁰` digits (`bigPos`, `bigNeg`).

Source: the reflection pattern of `theorem/Dynamics/PolyCertificate.lean` (one real variable,
rational-function atoms) and `theorem/Linear/VerifiedSynthesis.lean` (an executable check whose
soundness is proved once); Horner's rule; Bernstein coefficients on a triangle as the coefficients
after the barycentric substitution (R. T. Farouki, *The Bernstein polynomial basis: a centennial
retrospective*, CAGD 29 (2012) §2).

Results.
* Values and arithmetic: `evalMon`, `eval`, `merge`, `addExp`, `mulT`, `mul`, `lincomb`;
  `evalMon_addExp`, `eval_merge`, `eval_mulT`, `eval_mul`, `eval_lincomb` and
  **`lincomb_eq_zero`** (a zero `lincomb` gives a vanishing sum of products at every point).
* Boolean comparisons: `beqExp_eq`, `isZero_eq`, `intBeq_eq`, `polyBeq_eq`, `optBeq_eq`.
* Substitution: `takeK`, `dropK`, `horner`, `scaleTop`, `substStep`, `flip0`; `eval_take_drop`,
  `eval_horner`, `eval_scaleTop`, **`eval_substStep`** (`x₀ = L/c`: the result is `cⁿ` times the
  polynomial), `eval_flip0`, `eval_substStep_flip`.
* Splitting and variables: `lowPred`, `lowPart`, `highPart`, `zeroTail`; `eval_low_high`,
  `evalMon_take`, `eval_take`.
* Signs: `allNonneg`, `anyPos`; `evalMon_nonneg`, `evalMon_pos`, **`eval_nonneg`**,
  **`eval_pos`**, `eval_nonneg3`, `eval_pos3`.

Corrections.
None: new generic infrastructure (multivariate, sparse; the one-variable version is
`theorem/Dynamics/PolyCertificate.lean`).

Family and connection conclusions.
None: exact polynomial algebra; no family membership is stated.
-/

noncomputable section

namespace powerlib.Dynamics.SparsePolyCertificate

/-- A sparse polynomial with integer coefficients: the term `(c, [k₀, k₁, …])` is
`c · x₀ ^ k₀ · x₁ ^ k₁ ⋯`. -/
abbrev Poly := List (ℤ × List ℕ)

/-- A natural number from base-`10⁶⁰` digits, most significant first (long literals). -/
def bigNat (l : List ℕ) : ℕ := l.foldl (fun a d => a * 10 ^ 60 + d) 0

/-- A long positive integer literal, in base-`10⁶⁰` digits. -/
def bigPos (l : List ℕ) : ℤ := Int.ofNat (bigNat l)

/-- A long negative integer literal, in base-`10⁶⁰` digits. -/
def bigNeg (l : List ℕ) : ℤ := -Int.ofNat (bigNat l)

/-- The monomial `x₀ ^ k₀ · x₁ ^ k₁ ⋯` (missing variables or exponents count as `1`). -/
def evalMon : List ℝ → List ℕ → ℝ
  | x :: xs, k :: ks => x ^ k * evalMon xs ks
  | _, _ => 1

/-- The value of a sparse polynomial at the point `xs`. -/
def eval (xs : List ℝ) : Poly → ℝ
  | [] => 0
  | t :: p => (t.1 : ℝ) * evalMon xs t.2 + eval xs p

/-- Boolean equality of exponent lists. -/
def beqExp : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => Nat.beq a b && beqExp as bs
  | [], [] => true
  | _, _ => false

/-- Lexicographic order of exponent lists (it only fixes the canonical form). -/
def ltExp : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => bif Nat.beq a b then ltExp as bs else Nat.blt a b
  | _, _ => false

/-- `c = 0` as a Boolean. -/
def isZero : ℤ → Bool
  | .ofNat n => Nat.beq n 0
  | .negSucc _ => false

/-- Sum of two polynomials: merge of sorted term lists, like terms combined, zeros dropped. -/
def merge (p : Poly) : Poly → Poly :=
  List.rec (motive := fun _ => Poly → Poly) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => Poly) (a :: p)
      (fun b r ih₂ => bif beqExp a.2 b.2 then
          (bif isZero (a.1 + b.1) then ih r else (a.1 + b.1, a.2) :: ih r)
        else bif ltExp a.2 b.2 then a :: ih (b :: r) else b :: ih₂) q) p

/-- Exponents of a product of monomials. -/
def addExp (m : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun n => n)
    (fun a as ih n =>
      List.rec (motive := fun _ => List ℕ) (a :: as) (fun b r _ => (a + b) :: ih r) n)
    m

/-- A term times a polynomial. -/
def mulT (t : ℤ × List ℕ) (p : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun u _ ih => (t.1 * u.1, addExp t.2 u.2) :: ih) p

/-- Product of polynomials (cheap when the first factor is short). -/
def mul (p q : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun t _ ih => merge (mulT t q) ih) p

/-- `Σ aᵢ bᵢ` over a list of pairs. -/
def lincomb : List (Poly × Poly) → Poly
  | [] => []
  | ab :: l => merge (mul ab.1 ab.2) (lincomb l)

/-- Leading exponent of a monomial (`0` for the empty list). -/
def hd (m : List ℕ) : ℕ := m.headD 0

/-- The terms of the leading block with first exponent `k`, first exponent removed. -/
def takeK (k : ℕ) (p : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) []
    (fun t _ ih => bif Nat.beq (hd t.2) k then (t.1, t.2.tail) :: ih else []) p

/-- The terms after the leading block with first exponent `k`. -/
def dropK (k : ℕ) (p : Poly) : Poly :=
  List.rec (motive := fun _ => Poly) [] (fun t r ih => bif Nat.beq (hd t.2) k then ih else t :: r) p

/-- Horner substitution of the first variable by the polynomial `L` (in the remaining
variables), for a term list sorted by the first exponent: `Σ_j G_j x₀ʲ ↦ Σ_j G_j Lʲ`
(`none` if the fuel runs out, e.g. for an unsorted list). -/
def horner (L : Poly) : ℕ → ℕ → Poly → Option Poly
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, k, t :: p =>
    match dropK k (t :: p) with
    | [] => some (takeK k (t :: p))
    | u :: q => (horner L f (k + 1) (u :: q)).map fun h => merge (takeK k (t :: p)) (mul L h)

/-- `c ^ (n − k₀)` times each term (`none` unless every first exponent is `≤ n`). -/
def scaleTop (c : ℤ) (n : ℕ) (p : Poly) : Option Poly :=
  bif p.all (fun t => Nat.ble (hd t.2) n) then
    some (p.map fun t => (t.1 * c ^ (n - hd t.2), t.2))
  else none

/-- One substitution step: `x₀ = L / c` in a polynomial of degree `≤ n` in `x₀`, times `cⁿ`. -/
def substStep (c : ℤ) (n : ℕ) (L p : Poly) : Option Poly :=
  match scaleTop c n p with
  | none => none
  | some q => horner L 1000 0 q

/-- The sign change `x₀ ↦ −x₀`. -/
def flip0 (p : Poly) : Poly := p.map fun t => (bif Nat.beq (hd t.2 % 2) 0 then t.1 else -t.1, t.2)

/-- The exponent of the variable `i` is `< b`. -/
def lowPred (i b : ℕ) (t : ℤ × List ℕ) : Bool := Nat.blt (t.2.getD i 0) b

/-- The terms whose exponent of the variable `i` is `< b`. -/
def lowPart (i b : ℕ) (p : Poly) : Poly := p.filter (lowPred i b)

/-- The terms whose exponent of the variable `i` is `≥ b`. -/
def highPart (i b : ℕ) (p : Poly) : Poly := p.filter fun t => !lowPred i b t

/-- Boolean equality of integers. -/
def intBeq : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Boolean equality of term lists. -/
def polyBeq : Poly → Poly → Bool
  | a :: p, b :: q => intBeq a.1 b.1 && beqExp a.2 b.2 && polyBeq p q
  | [], [] => true
  | _, _ => false

/-- `o = some q` as a Boolean. -/
def optBeq : Option Poly → Poly → Bool
  | some p, q => polyBeq p q
  | none, _ => false

/-- All coefficients are nonnegative. -/
def allNonneg (p : Poly) : Bool := p.all fun t => decide (0 ≤ t.1)

/-- Some coefficient is positive. -/
def anyPos (p : Poly) : Bool := p.any fun t => decide (0 < t.1)

/-- Every exponent beyond the first `n` variables is zero. -/
def zeroTail (n : ℕ) (p : Poly) : Bool := p.all fun t => (t.2.drop n).all (· == 0)

@[tmio T, powerlib_foundation] theorem beqExp_eq {m n : List ℕ} (h : beqExp m n = true) :
    m = n := by
  induction m generalizing n with
  | nil => cases n with
    | nil => rfl
    | cons b bs => simp [beqExp] at h
  | cons a as ih => cases n with
    | nil => simp [beqExp] at h
    | cons b bs =>
      simp only [beqExp, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

@[tmio T, powerlib_foundation] theorem isZero_eq {c : ℤ} (h : isZero c = true) : c = 0 := by
  cases c with
  | ofNat n => simp only [isZero] at h; rw [Nat.eq_of_beq_eq_true h]; rfl
  | negSucc n => simp [isZero] at h

@[tmio T, powerlib_foundation] theorem intBeq_eq {a b : ℤ} (h : intBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [intBeq]

@[tmio T, powerlib_foundation] theorem polyBeq_eq {p q : Poly} (h : polyBeq p q = true) :
    p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons b q => simp [polyBeq] at h
  | cons a p ih => cases q with
    | nil => simp [polyBeq] at h
    | cons b q =>
      simp only [polyBeq, Bool.and_eq_true] at h
      rw [Prod.ext (intBeq_eq h.1.1) (beqExp_eq h.1.2), ih h.2]

@[tmio T, powerlib_foundation] theorem optBeq_eq {o : Option Poly} {q : Poly}
    (h : optBeq o q = true) :
    o = some q := by
  cases o with
  | none => simp [optBeq] at h
  | some p => rw [polyBeq_eq h]

@[tmio T, powerlib_foundation] theorem evalMon_addExp (xs : List ℝ) (m n : List ℕ) :
    evalMon xs (addExp m n) = evalMon xs m * evalMon xs n := by
  induction m generalizing xs n with
  | nil =>
    show evalMon xs n = evalMon xs [] * evalMon xs n
    cases xs <;> simp [evalMon]
  | cons a as ih =>
    cases n with
    | nil =>
      show evalMon xs (a :: as) = evalMon xs (a :: as) * evalMon xs []
      cases xs <;> simp [evalMon]
    | cons b bs =>
      cases xs with
      | nil => simp [evalMon]
      | cons x xs =>
        show evalMon (x :: xs) ((a + b) :: addExp as bs) = _
        simp only [evalMon, ih, pow_add]; ring

@[tmio T, powerlib_foundation] theorem merge_nil (q : Poly) : merge [] q = q := rfl

@[tmio T, powerlib_foundation] theorem merge_cons_nil (a : ℤ × List ℕ) (p : Poly) :
    merge (a :: p) [] = a :: p := rfl

@[tmio T, powerlib_foundation] theorem merge_cons_cons (a b : ℤ × List ℕ) (p q : Poly) :
    merge (a :: p) (b :: q) = bif beqExp a.2 b.2 then
      (bif isZero (a.1 + b.1) then merge p q else (a.1 + b.1, a.2) :: merge p q)
      else bif ltExp a.2 b.2 then a :: merge p (b :: q) else b :: merge (a :: p) q := rfl

@[tmio T, powerlib_foundation] theorem eval_merge (xs : List ℝ) (p q : Poly) :
    eval xs (merge p q) = eval xs p + eval xs q := by
  induction p generalizing q with
  | nil => simp [merge_nil, eval]
  | cons a p ih =>
    induction q with
    | nil => simp [merge_cons_nil, eval]
    | cons b q ihq =>
      rw [merge_cons_cons]
      cases h1 : beqExp a.2 b.2
      · cases h2 : ltExp a.2 b.2
        · rw [Bool.cond_false, Bool.cond_false]
          simp only [eval] at ihq ⊢
          rw [ihq]; ring
        · rw [Bool.cond_false, Bool.cond_true]
          simp only [eval]
          rw [ih]; simp only [eval]; ring
      · have he := beqExp_eq h1
        rw [Bool.cond_true]
        cases h2 : isZero (a.1 + b.1)
        · rw [Bool.cond_false]
          simp only [eval]
          rw [ih, he]; push_cast; ring
        · have hz : ((a.1 : ℝ) + b.1) = 0 := by exact_mod_cast isZero_eq h2
          rw [Bool.cond_true, ih]
          simp only [eval]
          rw [he]
          linear_combination -(evalMon xs b.2) * hz

@[tmio T, powerlib_foundation] theorem eval_mulT (xs : List ℝ) (t : ℤ × List ℕ) (p : Poly) :
    eval xs (mulT t p) = ((t.1 : ℝ) * evalMon xs t.2) * eval xs p := by
  induction p with
  | nil => show eval xs [] = _; simp [eval]
  | cons u p ih =>
    show eval xs ((t.1 * u.1, addExp t.2 u.2) :: mulT t p) = _
    simp only [eval, ih, evalMon_addExp]; push_cast; ring

@[tmio T, powerlib_foundation] theorem eval_mul (xs : List ℝ) (p q : Poly) :
    eval xs (mul p q) = eval xs p * eval xs q := by
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
    show eval xs (merge (mulT t q) (mul p q)) = _
    rw [eval_merge, eval_mulT, ih]; simp only [eval]; ring

@[tmio T, powerlib_foundation] theorem eval_lincomb (xs : List ℝ) (l : List (Poly × Poly)) :
    eval xs (lincomb l) = (l.map fun ab => eval xs ab.1 * eval xs ab.2).sum := by
  induction l with
  | nil => simp [lincomb, eval]
  | cons ab l ih => simp only [lincomb, eval_merge, eval_mul, ih, List.map_cons, List.sum_cons]

/-- **Reflective identity check**: `polyBeq (lincomb l) [] = true` gives `Σ aᵢ bᵢ = 0` at every
point. -/
@[tmio T, powerlib_foundation] theorem lincomb_eq_zero (xs : List ℝ) (l : List (Poly × Poly))
    (h : polyBeq (lincomb l) [] = true) :
    (l.map fun ab => eval xs ab.1 * eval xs ab.2).sum = 0 := by
  rw [← eval_lincomb, polyBeq_eq h, eval]

@[tmio T, powerlib_foundation] theorem evalMon_cons_hd (v : ℝ) (ys : List ℝ) (m : List ℕ) :
    evalMon (v :: ys) m = v ^ hd m * evalMon ys m.tail := by
  cases m with
  | nil => simp [evalMon, hd]
  | cons k ks => simp [evalMon, hd]

@[tmio T, powerlib_foundation] theorem eval_take_drop (v : ℝ) (ys : List ℝ) (k : ℕ) (p : Poly) :
    eval (v :: ys) p = v ^ k * eval ys (takeK k p) + eval (v :: ys) (dropK k p) := by
  induction p with
  | nil => simp [takeK, dropK, eval]
  | cons t p ih =>
    show _ = v ^ k * eval ys (bif Nat.beq (hd t.2) k then (t.1, t.2.tail) :: takeK k p else []) +
      eval (v :: ys) (bif Nat.beq (hd t.2) k then dropK k p else t :: p)
    cases h : Nat.beq (hd t.2) k
    · simp only [Bool.cond_false, eval, ih]; ring
    · have hk := Nat.eq_of_beq_eq_true h
      simp only [Bool.cond_true, eval, ih, evalMon_cons_hd, hk]; ring

@[tmio T, powerlib_foundation] theorem eval_horner (L : Poly) (v : ℝ) (ys : List ℝ)
    (hL : eval ys L = v) :
    ∀ (f k : ℕ) (p H : Poly), horner L f k p = some H →
      eval ys H * v ^ k = eval (v :: ys) p := by
  intro f
  induction f with
  | zero => intro k p H h; simp [horner] at h
  | succ f ih =>
    intro k p H h
    cases p with
    | nil => simp only [horner, Option.some.injEq] at h; subst h; simp [eval]
    | cons t p =>
      have hs := eval_take_drop v ys k (t :: p)
      simp only [horner] at h
      split at h
      · rename_i hd0
        simp only [Option.some.injEq] at h
        subst h
        rw [hs, hd0]; simp [eval]; ring
      · rename_i u q hd0
        obtain ⟨h', hh, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ih (k + 1) (u :: q) h' hh
        rw [hs, hd0, ← this, eval_merge, eval_mul, hL, pow_succ]; ring

@[tmio T, powerlib_foundation] theorem eval_scaleTop (c : ℤ) (n : ℕ) (v : ℝ) (ys : List ℝ)
    (p q : Poly)
    (h : scaleTop c n p = some q) :
    eval ((c : ℝ) * v :: ys) q = (c : ℝ) ^ n * eval (v :: ys) p := by
  unfold scaleTop at h
  cases hall : p.all (fun t => Nat.ble (hd t.2) n)
  · rw [hall] at h; simp at h
  · rw [hall] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [List.all_eq_true, Nat.ble_eq] at hall
    induction p with
    | nil => simp [eval]
    | cons t p ih =>
      have ht := hall t (by simp)
      simp only [List.map_cons, eval, evalMon_cons_hd]
      rw [ih (fun u hu => hall u (by simp [hu]))]
      have : (c : ℝ) ^ n = (c : ℝ) ^ (n - hd t.2) * (c : ℝ) ^ hd t.2 := by
        rw [← pow_add, Nat.sub_add_cancel ht]
      rw [this]; push_cast; ring

/-- **One substitution step**: if `substStep c n L p = some H` and `L = c x₀` at the point,
then `H = cⁿ p` there. -/
@[tmio T, powerlib_foundation] theorem eval_substStep (c : ℤ) (n : ℕ) (L p H : Poly) (v : ℝ)
    (ys : List ℝ)
    (h : substStep c n L p = some H) (hL : eval ys L = (c : ℝ) * v) :
    eval ys H = (c : ℝ) ^ n * eval (v :: ys) p := by
  unfold substStep at h
  split at h
  · simp at h
  · rename_i q hq
    have := eval_horner L ((c : ℝ) * v) ys hL 1000 0 q H h
    rw [pow_zero, mul_one] at this
    rw [this, eval_scaleTop c n v ys p q hq]

@[tmio T, powerlib_foundation] theorem eval_flip0 (v : ℝ) (ys : List ℝ) (p : Poly) :
    eval (v :: ys) (flip0 p) = eval (-v :: ys) p := by
  induction p with
  | nil => simp [flip0, eval]
  | cons t p ih =>
    simp only [flip0, List.map_cons, eval, evalMon_cons_hd] at ih ⊢
    rw [ih]
    cases h : Nat.beq (hd t.2 % 2) 0
    · have h' : hd t.2 % 2 = 1 := by have := Nat.ne_of_beq_eq_false h; omega
      rw [Odd.neg_pow (Nat.odd_iff.2 h')]; simp only [Bool.cond_false]; push_cast; ring
    · rw [Even.neg_pow (Nat.even_iff.2 (Nat.eq_of_beq_eq_true h))]; simp

/-- **A substitution step followed by the sign change of the next variable**: if
`(substStep c n L p).map flip0 = some H` and `L = c x₀` at `(w, ys)`, then `H(−w, ys) = cⁿ p`. -/
@[tmio T, powerlib_foundation] theorem eval_substStep_flip (c : ℤ) (n : ℕ) (L p H : Poly)
    (v w : ℝ) (ys : List ℝ) (h : (substStep c n L p).map flip0 = some H)
    (hL : eval (w :: ys) L = (c : ℝ) * v) :
    eval (-w :: ys) H = (c : ℝ) ^ n * eval (v :: w :: ys) p := by
  obtain ⟨H₂, hH₂, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [eval_flip0, neg_neg, eval_substStep c n L p H₂ v (w :: ys) hH₂ hL]

/-- Splitting by the exponent of one variable: the low and the high part add up. -/
@[tmio T, powerlib_foundation] theorem eval_low_high (xs : List ℝ) (i b : ℕ) (p : Poly) :
    eval xs p = eval xs (lowPart i b p) + eval xs (highPart i b p) := by
  unfold lowPart highPart
  generalize lowPred i b = f
  induction p with
  | nil => simp [eval]
  | cons t p ih => cases h : f t <;> simp [h, eval, ih] <;> ring

@[tmio T, powerlib_foundation] theorem evalMon_nonneg (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x)
    (m : List ℕ) :
    0 ≤ evalMon xs m := by
  induction xs generalizing m with
  | nil => cases m <;> simp [evalMon]
  | cons x xs ih =>
    cases m with
    | nil => simp [evalMon]
    | cons k ks =>
      simp only [evalMon]
      exact mul_nonneg (pow_nonneg (hx x (by simp)) k)
        (ih (fun y hy => hx y (by simp [hy])) ks)

@[tmio T, powerlib_foundation] theorem evalMon_pos (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x)
    (m : List ℕ) : 0 < evalMon xs m := by
  induction xs generalizing m with
  | nil => cases m <;> simp [evalMon]
  | cons x xs ih =>
    cases m with
    | nil => simp [evalMon]
    | cons k ks =>
      simp only [evalMon]
      exact mul_pos (pow_pos (hx x (by simp)) k) (ih (fun y hy => hx y (by simp [hy])) ks)

/-- A polynomial with nonnegative coefficients is nonnegative at a nonnegative point. -/
@[tmio T, powerlib_foundation] theorem eval_nonneg (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) (p : Poly)
    (h : allNonneg p = true) :
    0 ≤ eval xs p := by
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    simp only [allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [eval]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h.1) (evalMon_nonneg xs hx t.2)) (ih h.2)

/-- A polynomial with nonnegative coefficients, one of them positive, is positive at a positive
point. -/
@[tmio T, powerlib_foundation] theorem eval_pos (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) (p : Poly)
    (h : allNonneg p = true)
    (h' : anyPos p = true) : 0 < eval xs p := by
  induction p with
  | nil => simp [anyPos] at h'
  | cons t p ih =>
    simp only [allNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [anyPos, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h'
    simp only [eval]
    have h0 := eval_nonneg xs (fun x hx' => (hx x hx').le) p h.2
    rcases h' with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast h1) (evalMon_pos xs hx t.2)) h0
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by exact_mod_cast h.1) (evalMon_nonneg xs (fun x hx' => (hx x hx').le) t.2))
        (ih h.2 h1)

/-- `eval_nonneg` at a point of three nonnegative coordinates. -/
@[tmio T, powerlib_foundation] theorem eval_nonneg3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (p : Poly) (h : allNonneg p = true) : 0 ≤ eval [a, b, c] p := by
  refine eval_nonneg [a, b, c] (fun x hx => ?_) p h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- `eval_pos` at a point of three positive coordinates. -/
@[tmio T, powerlib_foundation] theorem eval_pos3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (p : Poly) (h : allNonneg p = true) (h' : anyPos p = true) :
    0 < eval [a, b, c] p := by
  refine eval_pos [a, b, c] (fun x hx => ?_) p h h'
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

@[tmio T, powerlib_foundation] theorem evalMon_take (n : ℕ) (xs : List ℝ) (m : List ℕ)
    (h : (m.drop n).all (· == 0) = true) :
    evalMon xs m = evalMon (xs.take n) m := by
  induction n generalizing xs m with
  | zero =>
    simp only [List.drop_zero, List.take_zero] at h ⊢
    induction m generalizing xs with
    | nil => cases xs <;> simp [evalMon]
    | cons k ks ihm =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      cases xs with
      | nil => simp [evalMon]
      | cons x xs =>
        simp only [evalMon, h.1, pow_zero, one_mul]; rw [ihm xs h.2]; cases ks <;> simp [evalMon]
  | succ n ih =>
    cases m with
    | nil => cases xs <;> simp [evalMon]
    | cons k ks =>
      cases xs with
      | nil => simp [evalMon]
      | cons x xs =>
        simp only [List.drop_succ_cons] at h
        simp only [List.take_succ_cons, evalMon, ih xs ks h]

/-- The value depends only on the first `n` coordinates when no exponent beyond them is
nonzero. -/
@[tmio T, powerlib_foundation] theorem eval_take (n : ℕ) (xs : List ℝ) (p : Poly)
    (h : zeroTail n p = true) :
    eval xs p = eval (xs.take n) p := by
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    simp only [zeroTail, List.all_cons, Bool.and_eq_true] at h
    simp only [eval, ih h.2, evalMon_take n xs t.2 h.1]

end powerlib.Dynamics.SparsePolyCertificate
